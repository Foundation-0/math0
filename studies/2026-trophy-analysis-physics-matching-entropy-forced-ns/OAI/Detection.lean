import OAI.Pulse

namespace OAI.BalancedTransport
noncomputable section

def pulseVelocity : Family Velocity := fun M w => driven (signal M w)
def firstForce : Family Velocity := fun M w => inertialCoefficient (pulseVelocity M w)
def secondForce : Family Velocity := fun M w => viscousCoefficient (pulseVelocity M w)
def pulseFlow : Family MaterialFlow := fun M w => paths (signal M w)
def repeatZero (_ : FiniteMachine) : Velocity := 0

/-- The analytic construction and the exact halting test for this family.
The computability and uniqueness requirements are separate. -/
theorem pulse_properties :
    (∀ M, Function.Periodic (repeatZero M) 1) ∧
    ∀ (M : FiniteMachine) (w : Input M),
      let U := pulseVelocity M w
      let f₀ := firstForce M w
      let f₁ := secondForce M w
      Smooth U ∧ Smooth f₀ ∧ Smooth f₁ ∧
      f₀ = inertialCoefficient U ∧ f₁ = viscousCoefficient U ∧
      CommonCompactSupport U f₀ f₁ ∧ BoundedMixed U ∧ PeriodicAfterOne U ∧
      (∀ t, 1 ≤ t → ∀ x, U t x = repeatZero M t x) ∧
      ComparisonClass U (fun _ _ => 0) ∧
      IsMaterialFlow U (pulseFlow M w) ∧
      ((∃ t : ℝ, 0 ≤ t ∧ pulseFlow M w t fixedLabel ∈ observer) ↔ Halts M w) ∧
      ∀ ν : ℝ,
        let f := affineForce f₀ f₁ ν
        ZeroDataSolution ν f U (fun _ _ => 0) ∧ Smooth f ∧
          BoundedMixed f ∧ PeriodicAfterOne f := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro M w
  have hv : Localized (pulseVelocity M w) := driven_local (signal M w)
  refine ⟨hv.smooth, hv.inertial.smooth, hv.viscous.smooth, rfl, rfl, hv.common,
    hv.bounded, hv.periodic, hv.future, driven_comparison (signal M w),
    driven_flow (signal M w), detection M w, ?_⟩
  intro ν
  have hf := hv.inertial.affine hv.viscous ν
  exact ⟨hv.solves (driven_div (signal M w)) ν, hf.smooth, hf.bounded, hf.periodic⟩

end
end OAI.BalancedTransport
