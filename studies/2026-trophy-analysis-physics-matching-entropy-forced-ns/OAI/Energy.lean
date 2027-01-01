import OAI.EnergyBasic

namespace OAI.BalancedTransport
noncomputable section
open MeasureTheory Set Filter Topology

private abbrev V2 := Lp Space 2 (volume : Measure Space)
private abbrev S2 := Lp ℝ 2 (volume : Measure Space)

private def coord (i : Fin 3) : V2 →L[ℝ] S2 :=
  (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).compLpL 2 volume

private theorem coord_sub {V W : V2} {a b : Space → Space}
    (hv : ⇑V =ᵐ[volume] a) (hw : ⇑W =ᵐ[volume] b) (i : Fin 3) :
    ⇑(coord i (V - W)) =ᵐ[volume] fun x => a x i - b x i := by
  filter_upwards [(ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).coeFn_compLpL (V-W),
    Lp.coeFn_sub V W, hv, hw] with x hx he ha hb
  refine hx.trans ?_
  rw [he, Pi.sub_apply, ha, hb]
  rfl

private theorem dot_rep {A B : Fin 3 → S2} {a b : Space → Space}
    (ha : ∀ i, ⇑(A i) =ᵐ[volume] fun x => a x i)
    (hb : ∀ i, ⇑(B i) =ᵐ[volume] fun x => b x i) :
    (∑ i, inner ℝ (A i) (B i)) = ∫ x, ∑ i, a x i * b x i := by
  simp_rw [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => L2.integrable_inner (𝕜 := ℝ) (A i) (B i))]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr ha, ae_all_iff.mpr hb] with x hx hy
  exact Finset.sum_congr rfl fun i _ => by rw [Real.inner_apply, hx i, hy i]

private theorem scalar_comparison {E D : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (hE : E 0 = 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt E (2 * D t) (Ici 0) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, D t ≤ C * E t) : E T ≤ 0 := by
  let G := fun t => Real.exp ((-2*C)*t) * E t
  let Dg := fun t => Real.exp ((-2*C)*t) * ((-2*C)*1) * E t +
      Real.exp ((-2*C)*t) * (2 * D t)
  have hg (t) (ht : t ∈ Icc (0 : ℝ) T) : HasDerivWithinAt G (Dg t) (Icc 0 T) t := by
    exact (((hasDerivWithinAt_id t (Ici 0)).const_mul (-2*C)).exp.mul (hd t ht)).mono
      (fun _ h => h.1)
  have ha : AntitoneOn G (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun t ht => (hg t ht).continuousWithinAt
    · intro t ht
      exact (hg t (interior_subset ht)).differentiableWithinAt.mono interior_subset
    · intro t ht
      rw [((hg t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
      dsimp only [Dg]
      linarith [mul_le_mul_of_nonneg_left (hbound t (interior_subset ht))
        (Real.exp_pos ((-2*C)*t)).le]
  have hh := ha (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  change Real.exp ((-2*C)*T) * E T ≤ Real.exp ((-2*C)*0) * E 0 at hh
  rw [hE, mul_zero] at hh
  exact nonpos_of_mul_nonpos_right hh (Real.exp_pos _)

/-- The scalar projections land in Hilbert spaces even though the source
uses the supremum norm on the velocity vectors. The energy comparison
therefore uses exactly the sum of the squares of the three coordinates. -/
theorem energy_comparison {u U : Velocity} (hu : Smooth u) (hU : Smooth U)
    (cu : C1L2 u) (cU : C1L2 U) (hi : ∀ x, u 0 x = U 0 x)
    (T : ℝ) (hT : 0 ≤ T) {C : ℝ}
    (hbound : ∀ t ∈ Icc (0 : ℝ) T,
      (∫ x, ∑ i, (u t x i - U t x i) * (timeD u t x i - timeD U t x i)) ≤
       C * ∫ x, ∑ i, (u t x i - U t x i)^2) :
    ∀ x, u T x = U T x := by
  obtain ⟨V,W,_,_,hv⟩ := cu
  obtain ⟨A,B,_,_,ha⟩ := cU
  let P := fun t i => coord i (V t - A t)
  let Q := fun t i => coord i (W t - B t)
  let E := fun t => ∑ i, inner ℝ (P t i) (P t i)
  let D := fun t => ∑ i, inner ℝ (P t i) (Q t i)
  have hp (t) (ht : 0 ≤ t) (i : Fin 3) :
      ⇑(P t i) =ᵐ[volume] fun x => u t x i - U t x i :=
    coord_sub (hv t ht).1 (ha t ht).1 i
  have hq (t) (ht : 0 ≤ t) (i : Fin 3) :
      ⇑(Q t i) =ᵐ[volume] fun x => timeD u t x i - timeD U t x i :=
    coord_sub (hv t ht).2.1 (ha t ht).2.1 i
  have e_eq (t) (ht : 0 ≤ t) : E t = ∫ x, ∑ i, (u t x i - U t x i)^2 := by
    simp_rw [sq]
    exact dot_rep (a := fun x i => u t x i - U t x i) (b := fun x i => u t x i - U t x i)
      (hp t ht) (hp t ht)
  have h0 : E 0 = 0 := by simp [e_eq 0 le_rfl, hi]
  have hd (t) (ht : t ∈ Icc (0 : ℝ) T) : HasDerivWithinAt E (2 * D t) (Ici 0) t := by
    have hpd (i : Fin 3) : HasDerivWithinAt (fun t => P t i) (Q t i) (Ici 0) t :=
      (coord i).hasFDerivAt.comp_hasDerivWithinAt t
        ((hv t ht.1).2.2.fun_sub (ha t ht.1).2.2)
    unfold D
    rw [Finset.mul_sum]
    apply HasDerivWithinAt.fun_sum (A := fun i t => inner ℝ (P t i) (P t i))
    intro i _
    rw [two_mul, ← real_inner_comm (P t i) (Q t i)]
    have d := (hpd i).inner ℝ (hpd i)
    rwa [← real_inner_comm (P t i) (Q t i)] at d
  have hbd (t) (ht : t ∈ Icc (0 : ℝ) T) : D t ≤ C * E t := by
    have he : D t = ∫ x, ∑ i, (u t x i - U t x i) * (timeD u t x i - timeD U t x i) :=
      dot_rep (a := fun x i => u t x i - U t x i)
        (b := fun x i => timeD u t x i - timeD U t x i) (hp t ht.1) (hq t ht.1)
    rw [he, e_eq t ht.1]
    exact hbound t ht
  have hne : E T = 0 := le_antisymm (scalar_comparison hT h0 hd hbd)
    (Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
  have hn (i : Fin 3) : P T i = 0 :=
    inner_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => real_inner_self_nonneg (x := P T j))).mp hne i (Finset.mem_univ _))
  have he : u T =ᵐ[volume] U T := by
    filter_upwards [ae_all_iff.mpr (hp T hT), Lp.coeFn_zero ℝ 2 (volume : Measure Space)]
      with x hx hz
    funext i
    have h := hx i
    rw [hn, hz] at h
    exact sub_eq_zero.mp h.symm
  exact congrFun (Measure.eq_of_ae_eq he (hu.slice hT).continuous (hU.slice hT).continuous)

end
end OAI.BalancedTransport
