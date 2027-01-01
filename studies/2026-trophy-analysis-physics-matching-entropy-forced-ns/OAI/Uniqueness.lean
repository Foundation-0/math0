import OAI.Energy
import OAI.SpatialEstimate

namespace OAI.BalancedTransport
noncomputable section
open MeasureTheory Set

private theorem constant_pressure {ν : ℝ} {f u U : Velocity} {p : Pressure}
    (hu : ZeroDataSolution ν f u p) (hU : ZeroDataSolution ν f U (fun _ _ => 0))
    (he : ∀ t, 0 ≤ t → ∀ x, u t x = U t x) :
    ∀ t, 0 ≤ t → ∀ x y, p t x = p t y := by
  intro t ht
  have hu' : u t = U t := funext (he t ht)
  have hd (x) : timeD u t x = timeD U t x :=
    derivWithin_congr (fun s hs => he s hs x) (he t ht x)
  have hspace (i) : spaceD i u t = spaceD i U t := by
    funext y
    rw [spaceD, spaceD, hu']
  have hgrad (x) : gradient p t x = 0 := by
    have hz : gradient (fun _ _ => 0) t x = 0 := by ext i; simp [gradient, spaceD]
    have a := hu.2.2.2.2 t ht x
    have b := hU.2.2.2.2 t ht x
    rw [hz, neg_zero, zero_add] at b
    simp only [convection, laplacian, hspace, spaceD, hu', hd] at a b
    rw [b, add_assoc] at a
    exact neg_eq_zero.mp (add_right_cancel (a.symm.trans (zero_add _).symm))
  apply is_const_of_fderiv_eq_zero ((hu.2.1.slice ht).differentiable (by simp))
  intro x
  apply ContinuousLinearMap.ext
  intro z
  have decomp : z = ∑ i, z i • (Pi.single i 1 : Space) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hz (i) : fderiv ℝ (p t) x (Pi.single i 1) = 0 := congrFun (hgrad x) i
  rw [decomp, map_sum]
  simp [hz]

/-- Uniqueness of the velocity and spatial constancy of the pressure
under the comparison hypotheses from the problem. -/
theorem comparison_unique {ν : ℝ} {f U : Velocity} (hν : 0 < ν)
    (hU : ZeroDataSolution ν f U (fun _ _ => 0))
    (cU : ComparisonClass U (fun _ _ => 0)) : UniqueInComparison ν f U := by
  intro u p hu cu
  have he (t) (ht : 0 ≤ t) : ∀ x, u t x = U t x := by
    obtain ⟨C,hC⟩ := spatial_estimate hν hu hU cu cU t ht
    exact energy_comparison hu.1 hU.1 cu.2.1 cU.2.1
      (fun x => (hu.2.2.1 x).trans (hU.2.2.1 x).symm) t ht hC
  exact ⟨he, constant_pressure hu hU he⟩

end
end OAI.BalancedTransport
