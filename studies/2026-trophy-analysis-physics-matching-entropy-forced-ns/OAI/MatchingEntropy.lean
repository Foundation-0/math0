import OAI.GraphEntropy
import OAI.Integrality
import OAI.Contraction

namespace OAI.MatchingEntropy
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem entropy_four (G : LooplessGraph V E) (m : ℕ)
    (hm : 0 < m) (hV : Fintype.card V = 2 * m)
    (hPM : Nonempty G.Matching) (y : E → ℝ) (hy : y ∈ G.polytope) :
    marginalEntropy y - maxMatchingEntropy G y ≤
      4 * (m : ℝ) * (1 - Real.exp (-marginalEntropy y / (m : ℝ))) := by
  exact entropy_four_of_integral G m hm hV hPM (integral_of_contract G contract_cut) y hy

/-- Main entropy comparison, for every marginal in the actual matching polytope. -/
theorem entropy_main (G : LooplessGraph V E) (m : ℕ)
    (hm : 0 < m) (hV : Fintype.card V = 2 * m)
    (hPM : Nonempty G.Matching) (y : E → ℝ) (hy : y ∈ G.polytope) :
    marginalEntropy y - maxMatchingEntropy G y ≤
      8 * (m : ℝ) * (1 - Real.exp (-marginalEntropy y / (m : ℝ))) := by
  have hH := (marginal_facts G hV hy).2.2
  have he : Real.exp (-marginalEntropy y / (m : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hH)
      (Nat.cast_nonneg m))
  exact (entropy_four G m hm hV hPM y hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) (Nat.cast_nonneg m))
    (sub_nonneg.mpr he))

end
end OAI.MatchingEntropy
