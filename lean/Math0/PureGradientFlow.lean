import Mathlib.Order.Fin.Basic
/-- Returning to the starting point forces a nonincreasing energy to be constant. -/
theorem Math0.PureGradientFlow.pureGradientFlow_noPeriodicOrbit {X E : Type*} [PartialOrder E] {k : ℕ}
    (x : Fin (k + 1) → X) (F : X → E) (hclosed : x (Fin.last k) = x 0)
    (hstep : ∀ i : Fin k, F (x i.succ) ≤ F (x i.castSucc)) (i : Fin (k + 1)) :
    F (x i) = F (x 0) := by
  have h : Antitone (fun j => F (x j)) := Fin.antitone_iff_succ_le.mpr hstep
  have hend : F (x (Fin.last k)) ≤ F (x i) := h (Fin.le_last i)
  rw [hclosed] at hend
  exact le_antisymm (h (Fin.zero_le i)) hend
