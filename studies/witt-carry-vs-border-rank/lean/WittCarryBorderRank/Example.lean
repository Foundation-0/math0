import WittCarryBorderRank.Basic

/-!
# A nonzero carry with trivial class

For `p = 2`, `Δ = 2` and the tuple `x₁ = x₂ = e₁ ⊗ e₁ ⊗ e₁` (shape `1 × 1 × 1`), the carry is
`κ = 1 ≠ 0`, yet `κ ∈ T(U)`: the carry tensor itself can be nonzero while its class vanishes.
-/

namespace WittCarryBorderRank

theorem carry_nonzero_example :
    IsCarry 2 2 1 1 1 (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => 1) ∧
    (fun _ _ _ => (1 : Int)) 0 0 0 % 2 ≠ 0 ∧
    TanFiber 2 2 1 1 1 (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ _ => 1) := by
  refine ⟨?_, by decide, ?_⟩
  · intro i _ j _ k _
    simp [tri, ssum]
  · refine ⟨fun s _ => if s = 0 then 1 else 0, fun _ _ => 0, fun _ _ => 0, ?_⟩
    intro i _ j _ k _
    exact ⟨0, by simp [tan, ssum]⟩

end WittCarryBorderRank
