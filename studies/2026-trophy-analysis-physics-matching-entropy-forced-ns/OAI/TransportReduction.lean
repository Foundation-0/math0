import OAI.Detection
import OAI.Oracle
import OAI.Simulation

namespace OAI.BalancedTransport
noncomputable section

/-- All quantifiers on the observer and viscosity follow once the uniform
field algorithms and the comparison estimate for this pulse are supplied. -/
theorem realization_of_effective_unique
    (hu : EffectiveFamily pulseVelocity) (h₀ : EffectiveFamily firstForce)
    (h₁ : EffectiveFamily secondForce)
    (hunique : ∀ (M : FiniteMachine) (w : Input M) (ν : ℝ), 0 < ν →
      UniqueInComparison ν (affineForce (firstForce M w) (secondForce M w) ν)
        (pulseVelocity M w)) :
    ∃ U f₀ f₁ : Family Velocity,
    ∃ X : Family MaterialFlow,
    ∃ repeated : FiniteMachine → Velocity,
      EffectiveFamily U ∧ EffectiveFamily f₀ ∧ EffectiveFamily f₁ ∧
      (∀ M, Function.Periodic (repeated M) 1) ∧
      ∀ (M : FiniteMachine) (w : Input M),
        Smooth (U M w) ∧ Smooth (f₀ M w) ∧ Smooth (f₁ M w) ∧
        f₀ M w = inertialCoefficient (U M w) ∧
        f₁ M w = viscousCoefficient (U M w) ∧
        CommonCompactSupport (U M w) (f₀ M w) (f₁ M w) ∧
        BoundedMixed (U M w) ∧
        PeriodicAfterOne (U M w) ∧
        (∀ t, 1 ≤ t → ∀ x, U M w t x = repeated M t x) ∧
        ComparisonClass (U M w) (fun _ _ => 0) ∧
        IsMaterialFlow (U M w) (X M w) ∧
        ((∃ t : ℝ, 0 ≤ t ∧ X M w t fixedLabel ∈ observer) ↔ Halts M w) ∧
        ∀ ν : ℝ, 0 < ν →
          let f := affineForce (f₀ M w) (f₁ M w) ν
          ZeroDataSolution ν f (U M w) (fun _ _ => 0) ∧
          Smooth f ∧ BoundedMixed f ∧ PeriodicAfterOne f ∧
          UniqueInComparison ν f (U M w) ∧
          (ComputableReal ν → EffectiveFieldIn ∅ f) ∧
          (∀ name : ℕ → ℚ, RealName name ν → EffectiveFieldIn {nameOracle name} f) := by
  refine ⟨pulseVelocity, firstForce, secondForce, pulseFlow, repeatZero, hu, h₀, h₁,
    pulse_properties.1, ?_⟩
  intro M w
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,n⟩ := pulse_properties.2 M w
  refine ⟨a,b,c,d,e,f,g,h,i,j,k,l,?_⟩
  intro ν hν
  obtain ⟨s,t,u,v⟩ := n ν
  have hv : Localized (pulseVelocity M w) := driven_local (signal M w)
  exact ⟨s,t,u,v,hunique M w ν hν,
    effective_force_clauses h₀ h₁ M w hv.inertial hv.viscous ν⟩

end
end OAI.BalancedTransport
