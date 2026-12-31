noncomputable section
open Distinct67.FullBasis

theorem score_eq : candidateKappa = (score : ℝ) := by
  unfold candidateKappa score
  push_cast
  rfl

theorem candidate_strict_improvement :
    currentRecordKappa < candidateKappa := by
  norm_num [currentRecordKappa, candidateKappa]

theorem candidate_critical_line_bound :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ RiemannCounts.low T (2 * T) := by
  rw [score_eq]
  exact (windows _root_.riemannHypothesis).1

theorem candidate_critical_line_bound_cumulative :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (candidateKappa - ε) * (Zeta23.Ncount 0 T : ℝ) ≤ RiemannCounts.low 0 T := by
  rw [score_eq]
  exact (windows _root_.riemannHypothesis).2
end
