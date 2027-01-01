import OAI.Localization
namespace OAI.BalancedTransport
noncomputable section
open MeasureTheory Filter Topology Set

private theorem tensor_ch {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℝ → ℝ) (hd : Continuous d) (v : Space → F)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hc : HasCompactSupport v) (k : ℕ) :
    CH k (fun t x => d t • v x) := by
  intro a _
  have aux : ∀ (a : List (Fin 3)) (v : Space → F), ContDiff ℝ (⊤ : ℕ∞) v →
      HasCompactSupport v →
      ∃ u : Space → F, ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧
        (spatialD a (fun t x => d t • v x)) = fun t x => d t • u x := by
    intro l
    induction l with
    | nil => exact fun v hv hc => ⟨v,hv,hc,rfl⟩
    | cons j l il =>
      intro v hv hc
      obtain ⟨u,hu,hc',eq⟩ := il v hv hc
      refine ⟨fun x => fderiv ℝ u x (Pi.single j 1),
        (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const,
        hc'.fderiv_apply ℝ _, ?_⟩
      rw [spatialD, eq]
      funext t x
      exact congrArg (fun T : Space →L[ℝ] F => T (Pi.single j 1))
        (fderiv_const_smul ((contDiff_infty_iff_fderiv.mp hu).1 x) (d t))
  obtain ⟨u,hu,hc',eq⟩ := aux a v hv hc
  have hm : MemLp u 2 volume := hu.continuous.memLp_of_hasCompactSupport hc'
  let V := hm.toLp u
  rw [eq]
  refine ⟨fun t => d t • V, (hd.smul continuous_const).continuousOn, fun t _ => ?_⟩
  filter_upwards [Lp.coeFn_smul (d t) V, hm.coeFn_toLp] with x hx he
  exact hx.trans (congrArg (fun z => d t • z) he)


theorem tensor_comparison (d : ℝ → ℝ) (hd : ContDiff ℝ (⊤ : ℕ∞) d) (v : Space → Space)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hc : HasCompactSupport v)
    (hl : Localized (fun t x => d t • v x)) :
    ComparisonClass (fun t x => d t • v x) (fun _ _ => 0) := by
  refine ⟨tensor_ch d hd.continuous v hv hc 2, ?_, hl.slabs, fun t => 0, ?_⟩
  · have hm : MemLp v 2 volume := hv.continuous.memLp_of_hasCompactSupport hc
    let V := hm.toLp v
    obtain ⟨da, dc⟩ := contDiff_infty_iff_deriv.mp hd
    refine ⟨fun t => d t • V, fun t => deriv d t • V,
      (hd.continuous.smul continuous_const).continuousOn,
      (dc.continuous.smul continuous_const).continuousOn, ?_⟩
    intro t ht
    have rep (c : ℝ) : (⇑(c • V)) =ᵐ[volume] (fun x => c • v x) := by
      filter_upwards [Lp.coeFn_smul c V, hm.coeFn_toLp] with x hx he
      exact hx.trans (congrArg (fun z => c • z) he)
    refine ⟨rep _, (rep _).trans ?_, ((da t).hasDerivAt.smul_const V).hasDerivWithinAt⟩
    exact Eventually.of_forall fun x =>
      (((da t).hasDerivAt.smul_const (v x)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 t ht)).symm
  · simpa using tensor_ch (fun _ => 0) continuous_const (fun _ => (0 : ℝ))
      contDiff_const (HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)) 1

end
end OAI.BalancedTransport
