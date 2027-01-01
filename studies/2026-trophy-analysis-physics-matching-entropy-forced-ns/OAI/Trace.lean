import OAI.Variation
import OAI.Attainment

/-! A reduction of the entropy estimate to a lower bound on the
dimension of the space of feasible two-sided perturbations. -/

open Filter Topology

namespace OAI.MatchingEntropy
noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Rescale by the square roots of the edge marginals. The scaling
is injective on every subspace of feasible directions, even at a boundary
point with some zero marginal coordinates. -/
theorem weighted_directions (G : LooplessGraph V E) (m : ℕ)
    (hV : Fintype.card V = 2 * m) (y : E → ℝ) (hy : y ∈ G.polytope)
    (S : Submodule ℝ (E → ℝ))
    (hdir : ∀ v ∈ S, ∀ᶠ t : ℝ in 𝓝 0, (fun e => y e + t * v e) ∈ G.polytope) :
    ∃ v : Fin (Module.finrank ℝ S) → E → ℝ,
      (∀ i, v i ∈ S) ∧
      ∀ i j, ∑ e, v i e * v j e / y e = if i = j then (1 : ℝ) else 0 := by
  have hn (e) := ((marginal_facts G hV hy).1 e).1
  let f : S →ₗ[ℝ] EuclideanSpace ℝ E := {
    toFun := fun w => WithLp.toLp 2 (fun e => w.val e / Real.sqrt (y e))
    map_add' := by
      intro w z
      ext e
      simp [add_div]
    map_smul' := by
      intro c w
      ext e
      simp [mul_div_assoc]
  }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    funext e
    by_cases he : y e = 0
    · exact tangent_support G m hV y w.val (hdir _ w.property) e he
    have hne : Real.sqrt (y e) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (hn e) (Ne.symm he))).ne'
    have hz : w.val e / Real.sqrt (y e) = 0 :=
      congrArg (fun u : EuclideanSpace ℝ E => u e) hw
    exact (div_eq_zero_iff.mp hz).resolve_right hne
  let b := (stdOrthonormalBasis ℝ (LinearMap.range f)).reindex
    (finCongr (LinearMap.finrank_range_of_inj hf))
  let w := fun i => (LinearEquiv.ofInjective f hf).symm (b i)
  refine ⟨fun i => (w i).val, fun i => (w i).property, ?_⟩
  intro i j
  have hw (a) : f (w a) = (b a).val := LinearEquiv.ofInjective_symm_apply f (b a)
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [Submodule.coe_inner, ← hw, ← hw, PiLp.inner_apply] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun e _ => ?_
  change (w i).val e * (w j).val e / y e =
    inner ℝ ((w i).val e / Real.sqrt (y e)) ((w j).val e / Real.sqrt (y e))
  rw [Real.inner_apply, div_mul_div_comm, Real.mul_self_sqrt (hn e), mul_comm]

/-- All analytic steps of the entropy estimate. The remaining input is
a lower dimension bound on a feasible subspace at each marginal. -/
theorem entropy_main_of_subspace (G : LooplessGraph V E) (m : ℕ)
    (hm : 0 < m) (hV : Fintype.card V = 2 * m) (hPM : Nonempty G.Matching)
    (hrank : ∀ y ∈ G.polytope, ∃ S : Submodule ℝ (E → ℝ),
      (positiveEdges y).card ≤ Module.finrank ℝ S + 4 * m ∧
      ∀ v ∈ S, ∀ᶠ t : ℝ in 𝓝 0, (fun e => y e + t * v e) ∈ G.polytope)
    (y : E → ℝ) (hy : y ∈ G.polytope) :
    marginalEntropy y - maxMatchingEntropy G y ≤
      8 * (m : ℝ) * (1 - Real.exp (-marginalEntropy y / (m : ℝ))) := by
  apply entropy_main_of_variation G m hm hV (penalized_attained G m hPM) _ y hy
  intro z hz hpos hmax
  obtain ⟨S, hdim, hdir⟩ := hrank z hz
  obtain ⟨p, hp, hopt⟩ := exists_entropy_law G hz
  obtain ⟨v, hv, hortho⟩ := weighted_directions G m hV z hz S hdir
  refine ⟨Module.finrank ℝ S, ?_, trace_upper G m hm hV z hz hpos hmax p hp hopt
    (optimal_full_support G hp hopt) _ v (fun i => hdir _ (hv i)) hortho⟩
  rw [sub_le_iff_le_add]
  exact_mod_cast hdim

end
end OAI.MatchingEntropy
