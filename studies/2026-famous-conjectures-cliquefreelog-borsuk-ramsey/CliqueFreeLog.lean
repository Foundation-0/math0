import CliquePerturb
import CliqueDyadic

namespace OAI.CliqueFreeLog

/-- The uniform constant is fixed before choosing the finite graph. -/
theorem triangle_estimate (r : ℕ) (hr : 4 ≤ r) : ∃ B : ℝ, 0 ≤ B ∧ TriangleEstimate r B := by
  classical
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨B,hB,h⟩ := good_triangles (4*(r : ℝ)+10) (by linarith)
  refine ⟨B,hB,?_⟩
  intro V _ G _ hf w hw hm
  simp_rw [inside_links]
  exact h (good_max G w hw hm r hf)

theorem logarithmic_independence_bound (r : ℕ) (hr : 4 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ) := by
  obtain ⟨B,hB,h⟩ := triangle_estimate r hr
  exact average_of_triangles r B hB h

end OAI.CliqueFreeLog
