import OAI.Rotation

namespace OAI.BalancedTransport

theorem spin_div (c d : ℝ → ℝ) (hc : Differentiable ℝ c) (t : ℝ) (x : Space) :
    div (spin c d) t x = 0 := by
  have hx := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).sub_const (2 : ℝ)
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have hz := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x
  have hq := ((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)
  change HasFDerivAt q _ x at hq
  have hw := ((hc (q x)).hasDerivAt.comp_hasFDerivAt x hq).const_mul (d t)
  have h₀ := hw.neg.mul hy
  have h₁ := hw.mul hx
  have h₂ := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
  have hg : DifferentiableAt ℝ (spin c d t) x := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact h₀.differentiableAt
    · exact h₁.differentiableAt
    · exact h₂.differentiableAt
  have hp := hasFDerivAt_pi'.mp hg.hasFDerivAt
  have he₀ := congrArg (fun T : Space →L[ℝ] ℝ => T (Pi.single (0 : Fin 3) 1))
    ((hp 0).unique h₀)
  have he₁ := congrArg (fun T : Space →L[ℝ] ℝ => T (Pi.single (1 : Fin 3) 1))
    ((hp 1).unique h₁)
  have he₂ := congrArg (fun T : Space →L[ℝ] ℝ => T (Pi.single (2 : Fin 3) 1))
    ((hp 2).unique h₂)
  simp [smul_eq_mul] at he₀ he₁ he₂
  rw [div, Fin.sum_univ_three]
  unfold spaceD
  rw [he₀, he₁, he₂]
  ring

theorem spin_smooth (c d : ℝ → ℝ) (hc : ContDiff ℝ (⊤ : ℕ∞) c)
    (hd : ContDiff ℝ (⊤ : ℕ∞) d) : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (spin c d)) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [Function.uncurry, spin, q] <;> fun_prop

end OAI.BalancedTransport
