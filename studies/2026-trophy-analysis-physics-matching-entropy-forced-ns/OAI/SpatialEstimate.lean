import OAI.EnergyBasic

namespace OAI.BalancedTransport
noncomputable section
open MeasureTheory

/- The product and both differentiated products are integrable.
This permits integration by parts on the whole space. -/
private def ZeroMean (r : Space → ℝ) : Prop :=
  Integrable r volume ∧ (∫ x, r x) = 0

private lemma ZeroMean.sum {r : Fin 3 → Space → ℝ} (hr : ∀ i, ZeroMean (r i)) :
    ZeroMean (fun x => ∑ i, r i x) := by
  have h : ∀ i ∈ Finset.univ, Integrable (r i) volume := fun i _ => (hr i).1
  exact ⟨integrable_finsetSum _ h, by
    rw [integral_finsetSum _ h]
    exact Finset.sum_eq_zero fun i _ => (hr i).2⟩

private lemma ZeroMean.combine {r s : Space → ℝ} (hr : ZeroMean r) (hs : ZeroMean s) (ν : ℝ) :
    ZeroMean (fun x => ν * r x - s x) := by
  refine ⟨(hr.1.const_mul ν).sub hs.1, ?_⟩
  rw [integral_sub (hr.1.const_mul ν) hs.1, integral_const_mul, hr.2, hs.2]
  ring

private lemma ibp {f g f' g' : Space → ℝ} (i : Fin 3)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : ∀ x, fderiv ℝ f x (Pi.single i 1) = f' x)
    (hg' : ∀ x, fderiv ℝ g x (Pi.single i 1) = g' x)
    (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (mf' : MemLp f' 2 volume) (mg' : MemLp g' 2 volume) :
    ZeroMean (fun x => f x * g' x + f' x * g x) := by
  have h₁ : Integrable (fun x => f x * g' x) volume := mf.integrable_mul mg'
  have h₂ : Integrable (fun x => f' x * g x) volume := mf'.integrable_mul mg
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, ← eq_neg_iff_add_eq_zero]
  simp_rw [← hf', ← hg']
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (by simpa only [hf'] using h₂) (by simpa only [hg'] using h₁)
    (mf.integrable_mul mg) (fun x _ => hf x) (fun x _ => hg x)

private lemma diff_coord {v w : Velocity} {t : ℝ}
    (hv : Differentiable ℝ (v t)) (hw : Differentiable ℝ (w t))
    (i j : Fin 3) (x : Space) :
    fderiv ℝ (fun y => v t y j - w t y j) x (Pi.single i 1) =
      spaceD i v t x j - spaceD i w t x j := by
  have h := (hasFDerivAt_apply (𝕜 := ℝ) j ((v t - w t) x)).comp x
    ((hv.sub hw) x).hasFDerivAt
  have he := congrArg (fun d : Space →L[ℝ] ℝ => d (Pi.single i 1)) h.fderiv
  rw [fderiv_sub (hv x) (hw x)] at he
  exact he

private lemma space_diff {v : Velocity} (hv : Smooth v) {t : ℝ} (ht : 0 ≤ t) (i : Fin 3) :
    Differentiable ℝ (spaceD i v t) :=
  ((contDiff_infty_iff_fderiv.mp (hv.slice ht)).2.clm_apply
    (contDiff_const (c := Pi.single i 1))).differentiable (by simp)

private lemma diffusion_zero {u U : Velocity} (hu : Smooth u) (hU : Smooth U)
    (cu : CH 2 u) (cU : CH 2 U) {t : ℝ} (ht : 0 ≤ t) (j i : Fin 3) :
    ZeroMean (fun x => (u t x j - U t x j) *
        (spaceD i (spaceD i u) t x j - spaceD i (spaceD i U) t x j) +
      (spaceD i u t x j - spaceD i U t x j) * (spaceD i u t x j - spaceD i U t x j)) := by
  have d := (hu.slice ht).differentiable (by simp)
  have D := (hU.slice ht).differentiable (by simp)
  exact ibp i (differentiable_pi.mp (d.sub D) j)
    (differentiable_pi.mp ((space_diff hu ht i).sub (space_diff hU ht i)) j)
    (diff_coord d D i j) (diff_coord (space_diff hu ht i) (space_diff hU ht i) i j)
    (((cu.mem ht [] (by decide)).sub (cU.mem ht [] (by decide))).eval j)
    (((cu.mem ht [i] (by simp)).sub (cU.mem ht [i] (by simp))).eval j)
    (((cu.mem ht [i] (by simp)).sub (cU.mem ht [i] (by simp))).eval j)
    (((cu.mem ht [i,i] (by simp)).sub (cU.mem ht [i,i] (by simp))).eval j)

private lemma pressure_zero {u U : Velocity} {p : Pressure} {c : ℝ → ℝ}
    (hu : Smooth u) (hU : Smooth U) (hp : Smooth p)
    (cu : CH 2 u) (cU : CH 2 U) (cp : CH 1 (fun t x => p t x - c t))
    {t : ℝ} (ht : 0 ≤ t) (j : Fin 3) :
    ZeroMean (fun x => (u t x j - U t x j) * spaceD j p t x +
      (spaceD j u t x j - spaceD j U t x j) * (p t x - c t)) := by
  have d := (hu.slice ht).differentiable (by simp)
  have D := (hU.slice ht).differentiable (by simp)
  have hq : spaceD j (fun t x => p t x - c t) t = spaceD j p t := by
    funext x
    simp only [spaceD, fderiv_sub_const]
  have mq : MemLp (spaceD j p t) 2 volume := by
    rw [← hq]
    exact cp.mem ht [j] (by simp)
  exact ibp j (differentiable_pi.mp (d.sub D) j)
    (((hp.slice ht).differentiable (by simp)).sub (differentiable_const (c t)))
    (diff_coord d D j j) (congrFun hq)
    (((cu.mem ht [] (by decide)).sub (cU.mem ht [] (by decide))).eval j)
    (cp.mem ht [] (by decide))
    (((cu.mem ht [j] (by simp)).sub (cU.mem ht [j] (by simp))).eval j) mq

private lemma pressure_sum {u U : Velocity} {p : Pressure} {c : ℝ → ℝ}
    (hu : Smooth u) (hU : Smooth U) (hp : Smooth p)
    (cu : CH 2 u) (cU : CH 2 U) (cp : CH 1 (fun t x => p t x - c t))
    {t : ℝ} (ht : 0 ≤ t) (du : ∀ x, div u t x = 0) (dU : ∀ x, div U t x = 0) :
    ZeroMean (fun x => ∑ j, (u t x j - U t x j) * spaceD j p t x) := by
  convert ZeroMean.sum (pressure_zero hu hU hp cu cU cp ht) using 1
  funext x
  simp only [div] at du dU
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    du x, dU x, sub_self, zero_mul, add_zero]

/- Absorb the first transport term by viscosity and bound the second
using the first spatial derivatives of the comparison velocity. -/
private lemma absorb {ν A B a b d : ℝ} (hν : 0 < ν) (ha : |a| ≤ A)
    (hd : |d| ≤ B) (y z : ℝ) :
    -(z * (a * y - b * d)) ≤
    (A^2 / (4 * ν) + 1) * z^2 + B^2 * (a - b)^2 + ν * ((y - d) * (y - d)) := by
  have h₁ : -(z * a * (y - d)) ≤ A^2 / (4 * ν) * z^2 + ν * ((y - d) * (y - d)) := by
    have h := mul_le_mul_of_nonneg_right (sq_le_sq.mpr (ha.trans (le_abs_self A))) (sq_nonneg z)
    field_simp
    nlinarith only [sq_nonneg (a * z + 2 * ν * (y - d)), h]
  have h₂ : -(z * (a - b) * d) ≤ z^2 + B^2 * (a - b)^2 := by
    have h := mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hd.trans (le_abs_self B))) (sq_nonneg (a-b))
    nlinarith only [sq_nonneg (z + (a-b) * d), sq_nonneg z, sq_nonneg (B * (a-b)), h]
  linarith only [h₁, h₂]

private lemma conv_bound {ν A B : ℝ} (hν : 0 < ν)
    (u U : Space) (du dU : Fin 3 → Space)
    (hu : ‖u‖ ≤ A) (hU : ∀ i, ‖dU i‖ ≤ B) :
    -(∑ j, (u j - U j) * ((∑ i, u i * du i j) - ∑ i, U i * dU i j)) ≤
    3 * (A^2 / (4 * ν) + 1 + B^2) * (∑ j, (u j - U j)^2) +
      ν * ∑ j, ∑ i, (du i j - dU i j) * (du i j - dU i j) := by
  calc
    _ = ∑ j, ∑ i, -((u j - U j) * (u i * du i j - U i * dU i j)) := by
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ j, ∑ i, ((A^2 / (4 * ν) + 1) * (u j - U j)^2 + B^2 * (u i - U i)^2 +
        ν * ((du i j - dU i j) * (du i j - dU i j))) := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      exact absorb hν (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm u i).trans hu)
        (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (dU i) j).trans (hU i)) _ _
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      push_cast
      ring

private lemma pointwise {ν A B : ℝ} {f u U : Velocity} {p : Pressure}
    (hν : 0 < ν) (hu : ZeroDataSolution ν f u p) (hU : ZeroDataSolution ν f U (fun _ _ => 0))
    {t : ℝ} (ht : 0 ≤ t) (x : Space) (ha : ‖u t x‖ ≤ A) (hb : ∀ i, ‖spaceD i U t x‖ ≤ B) :
    (∑ j, (u t x j - U t x j) * (timeD u t x j - timeD U t x j)) ≤
    3 * (A^2 / (4 * ν) + 1 + B^2) * (∑ j, (u t x j - U t x j)^2) +
      (ν * (∑ j, ∑ i, ((u t x j - U t x j) *
          (spaceD i (spaceD i u) t x j - spaceD i (spaceD i U) t x j) +
        (spaceD i u t x j - spaceD i U t x j) * (spaceD i u t x j - spaceD i U t x j))) -
       ∑ j, (u t x j - U t x j) * spaceD j p t x) := by
  have eqj (j : Fin 3) :
      (u t x j - U t x j) * (timeD u t x j - timeD U t x j) =
      -((u t x j - U t x j) * ((∑ i, u t x i * spaceD i u t x j) -
          ∑ i, U t x i * spaceD i U t x j)) +
      ν * (∑ i, (u t x j - U t x j) *
          (spaceD i (spaceD i u) t x j - spaceD i (spaceD i U) t x j)) -
        (u t x j - U t x j) * spaceD j p t x := by
    have h := congrFun (hu.2.2.2.2 t ht x) j
    have H := congrFun (hU.2.2.2.2 t ht x) j
    have hz : gradient (fun _ _ => 0) t x = 0 := by ext i; simp [gradient, spaceD]
    rw [hz] at H
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      convection, gradient, laplacian, Finset.sum_apply] at h H
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [eq_sub_of_add_eq h, eq_sub_of_add_eq H]
    ring
  have h := conv_bound hν (u t x) (U t x) (fun i => spaceD i u t x) (fun i => spaceD i U t x) ha hb
  simp_rw [eqj]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  linarith only [h]

private lemma mem_dt {u : Velocity} (hu : C1L2 u) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (timeD u t) 2 volume := by
  obtain ⟨_,W,_,_,h⟩ := hu
  exact (memLp_congr_ae (h t ht).2.1).mp (Lp.memLp (W t))

private lemma bound_by_zero_mean {a b r : Space → ℝ} (C : ℝ)
    (ha : Integrable a volume) (hb : Integrable b volume) (hr : ZeroMean r)
    (h : ∀ x, a x ≤ C * b x + r x) :
    (∫ x, a x) ≤ C * ∫ x, b x := by
  calc
    _ ≤ ∫ x, C * b x + r x := integral_mono ha ((hb.const_mul C).add hr.1) h
    _ = _ := by rw [integral_add (hb.const_mul C) hr.1, integral_const_mul, hr.2, add_zero]

/-- On a finite slab, the energy pairing of a velocity difference with its
time derivative is bounded by a constant times its squared L² norm. -/
theorem spatial_estimate {ν : ℝ} {f u U : Velocity} {p : Pressure}
    (hν : 0 < ν) (hu : ZeroDataSolution ν f u p) (hU : ZeroDataSolution ν f U (fun _ _ => 0))
    (cu : ComparisonClass u p) (cU : ComparisonClass U (fun _ _ => 0))
    (T : ℝ) (hT : 0 ≤ T) : ∃ C : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
    (∫ x, ∑ i, (u t x i - U t x i) * (timeD u t x i - timeD U t x i)) ≤
      C * ∫ x, ∑ i, (u t x i - U t x i)^2 := by
  obtain ⟨A,_,ha⟩ := cu.2.2.1 T hT
  obtain ⟨B,_,hb⟩ := cU.2.2.1 T hT
  obtain ⟨c,cp⟩ := cu.2.2.2
  refine ⟨3 * (A^2 / (4 * ν) + 1 + B^2), fun t ht => ?_⟩
  have md : MemLp (u t - U t) 2 volume :=
    (cu.1.mem ht.1 [] (by decide)).sub (cU.1.mem ht.1 [] (by decide))
  have mt := (mem_dt cu.2.1 ht.1).sub (mem_dt cU.2.1 ht.1)
  have hp := pressure_sum hu.1 hU.1 hu.2.1 cu.1 cU.1 cp ht.1
    (hu.2.2.2.1 t ht.1) (hU.2.2.2.1 t ht.1)
  have hd := ZeroMean.sum fun j => ZeroMean.sum (diffusion_zero hu.1 hU.1 cu.1 cU.1 ht.1 j)
  refine bound_by_zero_mean _ ?_ ?_ (hd.combine hp ν)
    (fun x => pointwise hν hu hU ht.1 x (ha t ht x).1 (hb t ht x).2)
  · exact integrable_finsetSum _ fun j _ => (md.eval j).integrable_mul (mt.eval j)
  · exact integrable_finsetSum _ fun j _ => (md.eval j).integrable_sq

end
end OAI.BalancedTransport
