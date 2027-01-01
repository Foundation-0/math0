import OAI.Necessity
import OAI.Tangent
import OAI.Trace

namespace OAI.MatchingEntropy
noncomputable section
open Filter Topology

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Pass from the fractional direction bound to matching entropy.
The only graph input here is sufficiency of the odd-cut inequalities. -/
theorem entropy_four_of_integral (G : LooplessGraph V E) (m : ℕ) (hm : 0 < m)
    (hV : Fintype.card V = 2 * m) (hPM : Nonempty G.Matching)
    (hint : ∀ z, Fractional G z → z ∈ G.polytope)
    (y : E → ℝ) (hy : y ∈ G.polytope) :
    marginalEntropy y - maxMatchingEntropy G y ≤
      4 * (m : ℝ) * (1 - Real.exp (-marginalEntropy y / (m : ℝ))) := by
  obtain ⟨z, hz, hmax⟩ := penalized_attained G m hPM
  apply sub_nonpos.mp
  apply (hmax y hy).trans
  by_contra! hpos
  obtain ⟨S, hdim, hdir⟩ := fractional_directions G (fractional_of_mem G hz)
  have hd : ∀ v ∈ S, ∀ᶠ t : ℝ in 𝓝 0, (fun e => z e + t * v e) ∈ G.polytope :=
    fun v hv => (hdir v hv).mono fun _ h => hint _ h
  obtain ⟨p, hp, hopt⟩ := exists_entropy_law G hz
  obtain ⟨v, hv, hortho⟩ := weighted_directions G m hV z hz S hd
  apply hpos.not_ge
  refine penalized_nonpos_of_trace G m hm hV z hz (Module.finrank ℝ S) ?_
    (trace_upper G m hm hV z hz hpos hmax p hp hopt (optimal_full_support G hp hopt)
      _ v (fun i => hd _ (hv i)) hortho)
  rw [sub_le_iff_le_add]
  have h : (positiveEdges z).card ≤ Module.finrank ℝ S + 4 * m := by omega
  exact_mod_cast h

end
end OAI.MatchingEntropy
