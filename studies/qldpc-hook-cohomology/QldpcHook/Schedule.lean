import QldpcHook.Base.Holonomy

/-!
# Existence of schedules
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

theorem Depth.mono {E : Type} {τ : E → Nat} {D D' : Nat} (h : Depth τ D) (hD : D ≤ D') : Depth τ D' :=
  fun e => Nat.lt_of_lt_of_le (h e) hD

/-- A collision-free commuting schedule of depth `D`, of any kind. -/
def Schedulable {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q] (T : Tanner E C Q) (D : Nat) :
    Prop := ∃ σ : E → Nat, T.Proper σ ∧ Depth σ D ∧ T.Commutes σ

theorem Schedulable.mono {E C Q : Type} [DecidableEq E] [DecidableEq C] [DecidableEq Q] {T : Tanner E C Q}
    {D D' : Nat} (h : Schedulable T D) (hD : D ≤ D') : Schedulable T D' := by
  obtain ⟨σ, h1, h2, h3⟩ := h
  exact ⟨σ, h1, Depth.mono h2 hD, h3⟩

end QldpcHook
