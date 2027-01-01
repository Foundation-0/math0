import OAI.Transport

namespace OAI.BalancedTransport

noncomputable section
open Set Filter Topology MeasureTheory

structure Localized (v : Velocity) : Prop where
  regular : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry v)
  past : ∀ t, t ≤ 0 → ∀ x, v t x = 0
  future : ∀ t, 1 ≤ t → ∀ x, v t x = 0
  outside : ∀ t x, 5 < ‖x‖ → v t x = 0

namespace Localized
variable {v w : Velocity}

theorem smooth (hv : Localized v) : Smooth v := hv.regular.contDiffOn

theorem periodic (hv : Localized v) : PeriodicAfterOne v := by
  intro t ht x
  rw [hv.future _ (by linarith) x, hv.future _ ht x]

theorem space (hv : Localized v) (i : Fin 3) : Localized (spaceD i v) := by
  have zeroSlice {t : ℝ} (ht : ∀ x, v t x = 0) (x : Space) : spaceD i v t x = 0 := by
    simp [spaceD, show v t = 0 from funext ht]
  refine ⟨?_, fun t ht => zeroSlice (hv.past t ht), fun t ht => zeroSlice (hv.future t ht), ?_⟩
  · have h : ContDiff ℝ (⊤ : ℕ∞)
        (Function.uncurry (fun z : ℝ × Space => v z.1)) :=
      hv.regular.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact h.fderiv_apply contDiff_snd contDiff_const (by simp)
  · intro t x hx
    have he : v t =ᶠ[𝓝 x] (0 : Space → Space) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hx] with y hy
      exact hv.outside t y hy
    simp [spaceD, he.fderiv_eq (𝕜 := ℝ)]

theorem time (hv : Localized v) : Localized (timeD v) := by
  let T := fun (t : ℝ) (x : Space) => fderiv ℝ (Function.uncurry v) (t,x) (1,0)
  have hder (t : ℝ) (x : Space) : HasDerivAt (fun s => v s x) (T t x) t :=
    ((contDiff_infty_iff_fderiv.mp hv.regular).1 (t,x)).hasFDerivAt.comp_hasDerivAt (l := Function.uncurry v) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have pastZero (t : ℝ) (ht : t ≤ 0) (x : Space) : T t x = 0 := by
    have he : EqOn (fun s => v s x) (fun _ => 0) (Iic (0 : ℝ)) := fun s hs => hv.past s hs x
    rw [← (hder t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 t ht),
      derivWithin_congr he (he ht)]
    simp
  have eq : timeD v = T := by
    funext t x
    by_cases ht : 0 ≤ t
    · exact (hder t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    · have hn : t ∉ closure (Ici (0 : ℝ)) := by simpa [isClosed_Ici.closure_eq] using ht
      rw [pastZero t (le_of_not_ge ht), timeD, derivWithin, fderivWithin_zero_of_notMem_closure hn]
      rfl
  rw [eq]
  refine ⟨(contDiff_infty_iff_fderiv.mp hv.regular).2.clm_apply contDiff_const, pastZero, ?_, ?_⟩
  · intro t ht x
    have he : EqOn (fun s => v s x) (fun _ => 0) (Ici (1 : ℝ)) := fun s hs => hv.future s hs x
    rw [← (hder t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 t ht),
      derivWithin_congr he (he ht)]
    simp
  · intro t x hx
    simpa [show (fun s => v s x) = fun _ => (0 : Space) from funext fun s => hv.outside s x hx]
      using (hder t x).deriv.symm

theorem mixed (hv : Localized v) (a : MultiIndex) : Localized (mixedD a v) := by
  induction a with
  | nil => exact hv
  | cons i a ih =>
    cases i with
    | none => exact ih.time
    | some i => exact ih.space i

theorem compact (hv : Localized v) : HasCompactSupport (Function.uncurry v) := by
  apply HasCompactSupport.intro ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_closedBall (0 : Space) 5))
  rintro ⟨t,x⟩ h
  change v t x = 0
  by_cases hx : 5 < ‖x‖
  · exact hv.outside _ _ hx
  by_cases ht : t ≤ 0
  · exact hv.past _ ht _
  by_cases ht' : 1 ≤ t
  · exact hv.future _ ht' _
  exact False.elim (h ⟨⟨(not_le.mp ht).le, (not_le.mp ht').le⟩,
    by simpa [Metric.mem_closedBall] using le_of_not_gt hx⟩)

theorem bounded (hv : Localized v) : BoundedMixed v := by
  intro a
  have hm := hv.mixed a
  obtain ⟨C,hC⟩ := hm.compact.exists_bound_of_continuous hm.regular.continuous
  exact ⟨max 0 C, le_max_left .., fun t _ x => (hC (t,x)).trans (le_max_right ..)⟩

theorem slabs (hv : Localized v) : BoundedOnFiniteSlabs v := by
  intro T _
  obtain ⟨a,ha,ha'⟩ := hv.bounded []
  choose b hb hb' using fun i : Fin 3 => (hv.space i).bounded []
  obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
  exact ⟨max a B,ha.trans (le_max_left ..),fun t ht x =>
    ⟨(ha' t ht.1 x).trans (le_max_left ..), fun i =>
      (hb' i t ht.1 x).trans ((hB (Set.mem_range_self i)).trans (le_max_right ..))⟩⟩

theorem viscous (hv : Localized v) : Localized (viscousCoefficient v) := by
  have h (i : Fin 3) := (hv.space i).space i
  constructor
  · change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × Space => -∑ i, spaceD i (spaceD i v) z.1 z.2)
    exact (ContDiff.sum (fun i _ => (h i).regular)).neg
  · intro t ht x
    simp [viscousCoefficient, laplacian, fun i => (h i).past t ht x]
  · intro t ht x
    simp [viscousCoefficient, laplacian, fun i => (h i).future t ht x]
  · intro t x hx
    simp [viscousCoefficient, laplacian, fun i => (h i).outside t x hx]

theorem inertial (hv : Localized v) : Localized (inertialCoefficient v) := by
  constructor
  · change ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × Space =>
      timeD v z.1 z.2 + ∑ i, (v z.1 z.2 i) • spaceD i v z.1 z.2)
    exact hv.time.regular.add (ContDiff.sum fun i _ =>
      (contDiff_pi.mp hv.regular i).smul (hv.space i).regular)
  · intro t ht x
    simp [inertialCoefficient, convection, hv.time.past t ht x, hv.past t ht x]
  · intro t ht x
    simp [inertialCoefficient, convection, hv.time.future t ht x, hv.future t ht x]
  · intro t x hx
    simp [inertialCoefficient, convection, hv.time.outside t x hx, hv.outside t x hx]

theorem affine (hv : Localized v) (hw : Localized w) (ν : ℝ) :
    Localized (affineForce v w ν) := by
  refine ⟨hv.regular.add ((contDiff_const (c := ν)).smul hw.regular), ?_, ?_, ?_⟩
  · intro t ht x
    simp [affineForce, hv.past t ht x, hw.past t ht x]
  · intro t ht x
    simp [affineForce, hv.future t ht x, hw.future t ht x]
  · intro t x hx
    simp [affineForce, hv.outside t x hx, hw.outside t x hx]

theorem common (hv : Localized v) :
    CommonCompactSupport v (inertialCoefficient v) (viscousCoefficient v) := by
  refine ⟨Metric.closedBall 0 5, isCompact_closedBall .., ?_⟩
  intro t _ x hx
  have hl : 5 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
  exact ⟨hv.outside t x hl, hv.inertial.outside t x hl, hv.viscous.outside t x hl⟩

theorem solves (hv : Localized v) (hd : ∀ t x, div v t x = 0) (ν : ℝ) :
    ZeroDataSolution ν (affineForce (inertialCoefficient v) (viscousCoefficient v) ν)
      v (fun _ _ => 0) := by
  refine ⟨hv.smooth, contDiff_const.contDiffOn, hv.past _ le_rfl, fun t _ => hd t, ?_⟩
  intro t _ x
  have hg : gradient (fun _ _ => 0) t x = 0 := by ext i; simp [gradient, spaceD]
  rw [hg]
  simp only [affineForce, inertialCoefficient, viscousCoefficient, neg_zero, zero_add, smul_neg]
  abel

end Localized
end
end OAI.BalancedTransport
