import BorsukLabeling

/- Extend the labeling by the uniform norm over a sphere. The norm is
   continuous even when the dimension of the matrix range changes. -/

namespace OAI.BorsukNine
open BorsukIncidence NormedSpace
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology
noncomputable section

abbrev SpectralMatrix := Matrix (Fin 4) (Fin 4) ℝ
abbrev SymmetricOperator := selfAdjoint SpectralMatrix
private abbrev UnitInput := Metric.sphere (0 : Vector4) 1
variable {f : Vector4 → TenLabel → ℝ}

private def radial (f : Vector4 → TenLabel → ℝ) (i : TenLabel) (x : Vector4) : ℝ :=
  ‖x‖ * f (normalize x) i

private theorem radial_continuous (hf : OpenLabels f) (i : TenLabel) :
    Continuous (radial f i) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst x
    have hs := isCompact_sphere (0 : Vector4) (1 : ℝ)
    have hn : (Metric.sphere (0 : Vector4) 1).Nonempty :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨y,_,hy⟩ := hs.exists_isMaxOn hn (hf.1 i).continuousOn
    apply continuousAt_of_tendsto_nhds (y := (0 : ℝ))
    have ht : Filter.Tendsto (fun z : Vector4 => ‖z‖ * f y i) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_norm.mul (continuous_const (y := f y i))).tendsto (0 : Vector4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun z => mul_nonneg (norm_nonneg _) (hf.2.2.1 _ _)) (fun z => ?_)
    by_cases hz : z = 0
    · simp [hz,radial]
    · exact mul_le_mul_of_nonneg_left (hy (show normalize z ∈ Metric.sphere (0 : Vector4) 1
        by simpa using norm_normalize hz)) (norm_nonneg _)
  · have h' : ContinuousAt (fun y : Vector4 => normalize y) x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id
    exact continuous_norm.continuousAt.mul ((hf.1 i).continuousAt.comp h')

private def detect (hf : OpenLabels f) (i : TenLabel) :
    C(SpectralMatrix, C(UnitInput, ℝ)) := by
  refine ContinuousMap.curry ⟨fun p => radial f i (p.1.toEuclideanLin p.2.val), ?_⟩
  apply (radial_continuous hf i).comp
  change Continuous (fun a : SpectralMatrix × UnitInput =>
    WithLp.toLp 2 (a.1.mulVec (a.2.val.ofLp)))
  fun_prop

/-- The largest homogeneous label weight seen on the image of the unit sphere. -/
def rangeWeight (hf : OpenLabels f) (A : SpectralMatrix) (i : TenLabel) : ℝ :=
  ‖detect hf i A‖

theorem rangeWeight_continuous (hf : OpenLabels f) :
    Continuous (rangeWeight hf) :=
  continuous_pi (fun i => (detect hf i).continuous.norm)

theorem rangeWeight_nonneg (hf : OpenLabels f) (A : SpectralMatrix) (i : TenLabel) :
    0 ≤ rangeWeight hf A i := norm_nonneg _

theorem rangeWeight_pos_iff (hf : OpenLabels f) (A : SpectralMatrix) (i : TenLabel) :
    0 < rangeWeight hf A i ↔
      ∃ x ∈ LinearMap.range A.toEuclideanLin, ‖x‖ = 1 ∧ 0 < f x i := by
  unfold rangeWeight
  rw [norm_pos_iff]
  constructor
  · intro h
    have ex : ∃ u, detect hf i A u ≠ 0 := by
      by_contra! hc
      exact h (ContinuousMap.ext hc)
    obtain ⟨u,hu⟩ := ex
    let y := A.toEuclideanLin u.val
    change ‖y‖ * f (normalize y) i ≠ 0 at hu
    obtain ⟨hy,hf'⟩ := mul_ne_zero_iff.mp hu
    refine ⟨normalize y, ?_, norm_normalize (norm_ne_zero_iff.mp hy),
      lt_of_le_of_ne (hf.2.2.1 _ _) hf'.symm⟩
    exact Submodule.smul_mem _ _ (show y ∈ LinearMap.range A.toEuclideanLin from ⟨u.val,rfl⟩)
  · rintro ⟨x,⟨v,rfl⟩,hx,hi⟩ h
    have hv : v ≠ 0 := by
      intro h0
      simp [h0] at hx
    let u : UnitInput := ⟨normalize v,by simpa using norm_normalize hv⟩
    have hz := DFunLike.congr_fun h u
    change ‖A.toEuclideanLin (normalize v)‖ * f (normalize (A.toEuclideanLin (normalize v))) i = 0 at hz
    have he : A.toEuclideanLin (normalize v) = ‖v‖⁻¹ • A.toEuclideanLin v := map_smul _ _ _
    have hp := inv_pos.mpr (norm_pos_iff.mpr hv)
    rw [he,normalize_smul_of_pos hp,normalize_eq_self_of_norm_eq_one hx,
      norm_smul,Real.norm_eq_abs,abs_of_pos hp,hx,mul_one] at hz
    exact (mul_pos hp hi).ne' hz

private theorem positive_continuous :
    Continuous (fun A : SymmetricOperator => (A.val)⁺) := by
  apply Continuous.cfcₙ (s := fun A : SymmetricOperator =>
    Metric.closedBall (0 : ℝ) (‖A.val‖ + 1)) (·⁺ : ℝ → ℝ) continuous_subtype_val
      (fun _ => isCompact_closedBall _ _) _ (fun _ => continuous_posPart.continuousOn)
      (by simp) (fun x => x.property)
  intro A
  have h := (continuous_subtype_val (p := fun x : SpectralMatrix => IsSelfAdjoint x)).norm
  filter_upwards [h.continuousAt.eventually_lt continuousAt_const
    (show ‖A.val‖ < ‖A.val‖ + 1 by linarith)] with B hB
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (quasispectrum.norm_le_norm_of_mem hx).trans hB.le

/-- Positive and negative ranges contribute with opposite signs. -/
def spectralLabels (hf : OpenLabels f) (A : SymmetricOperator) : TenLabel → ℝ :=
  rangeWeight hf A.val⁺ - rangeWeight hf A.val⁻

theorem spectralLabels_continuous (hf : OpenLabels f) : Continuous (spectralLabels hf) := by
  have hn : Continuous (fun A : SymmetricOperator => A.val⁻) := by
    have h := positive_continuous.comp (continuous_neg (G := SymmetricOperator))
    change Continuous (fun A : SymmetricOperator => (-A.val)⁺) at h
    simpa only [CFC.posPart_neg] using h
  exact ((rangeWeight_continuous hf).comp positive_continuous).sub
    ((rangeWeight_continuous hf).comp hn)

theorem spectralLabels_odd (hf : OpenLabels f) (A : SymmetricOperator) :
    spectralLabels hf (-A) = -spectralLabels hf A := by
  change rangeWeight hf (-A.val)⁺ - rangeWeight hf (-A.val)⁻ = _
  rw [CFC.posPart_neg,CFC.negPart_neg,spectralLabels,neg_sub]

private theorem spectral_orthogonal (A : SpectralMatrix) {x y : Vector4}
    (hx : x ∈ LinearMap.range A⁺.toEuclideanLin) (hy : y ∈ LinearMap.range A⁻.toEuclideanLin) :
    ⟪x,y⟫ = 0 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  have hs : A⁺.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A)).1
  have he : (A⁺ * A⁻).toEuclideanLin = A⁺.toEuclideanLin.comp A⁻.toEuclideanLin :=
    Matrix.toLpLin_mul 2 2 2 _ _
  rw [hs,← LinearMap.comp_apply,← he,CFC.posPart_mul_negPart,map_zero,
    LinearMap.zero_apply,inner_zero_right]

private theorem incompatible (hf : OpenLabels f) {x y : Vector4}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ⟪x,y⟫ = 0) (i : TenLabel) :
    0 < f x i → 0 < f y i → False := by
  rw [PiLp.inner_apply] at h
  simp only [Real.inner_apply] at h
  exact hf.2.2.2.2 _ _ hx hy h i

private theorem spectral_disjoint (hf : OpenLabels f) (A : SpectralMatrix) (i : TenLabel) :
    0 < rangeWeight hf A⁺ i → rangeWeight hf A⁻ i = 0 := by
  intro h
  apply le_antisymm _ (rangeWeight_nonneg _ _ _)
  by_contra! h'
  obtain ⟨x,hx,hx',hi⟩ := (rangeWeight_pos_iff _ _ _).mp h
  obtain ⟨y,hy,hy',hj⟩ := (rangeWeight_pos_iff _ _ _).mp h'
  exact incompatible hf hx' hy' (spectral_orthogonal A hx hy) i hi hj

theorem spectralLabels_pos_iff (hf : OpenLabels f) (A : SymmetricOperator) (i : TenLabel) :
    0 < spectralLabels hf A i ↔
      ∃ x ∈ LinearMap.range A.val⁺.toEuclideanLin, ‖x‖ = 1 ∧ 0 < f x i := by
  rw [← rangeWeight_pos_iff hf,spectralLabels,Pi.sub_apply,sub_pos]
  exact ⟨fun h => (rangeWeight_nonneg _ _ _).trans_lt h,
    fun h => (spectral_disjoint hf A.val i h).symm ▸ h⟩

theorem spectralLabels_neg_iff (hf : OpenLabels f) (A : SymmetricOperator) (i : TenLabel) :
    spectralLabels hf A i < 0 ↔
      ∃ x ∈ LinearMap.range A.val⁻.toEuclideanLin, ‖x‖ = 1 ∧ 0 < f x i := by
  have h := spectralLabels_pos_iff hf (-A) i
  rw [spectralLabels_odd,Pi.neg_apply,neg_pos] at h
  change _ ↔ ∃ x ∈ LinearMap.range (-A.val)⁺.toEuclideanLin, ‖x‖ = 1 ∧ 0 < f x i at h
  rwa [CFC.posPart_neg] at h

private theorem no_range_labels (hf : OpenLabels f) (A : SpectralMatrix)
    (h : ∀ i, ¬ ∃ x ∈ LinearMap.range A.toEuclideanLin, ‖x‖ = 1 ∧ 0 < f x i) : A = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [map_zero]
  apply LinearMap.ext
  intro u
  change A.toEuclideanLin u = 0
  by_contra hn
  have hu := norm_normalize hn
  obtain ⟨i,hi⟩ := hf.2.2.2.1 _ hu
  exact h i ⟨_,Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _),hu,hi⟩

theorem spectralLabels_ne_zero (hf : OpenLabels f) (A : SymmetricOperator) (ha : A ≠ 0) :
    spectralLabels hf A ≠ 0 := by
  intro he
  have hp : A.val⁺ = 0 := no_range_labels hf _ fun i => by
    rw [← spectralLabels_pos_iff hf A,he, Pi.zero_apply]
    exact lt_irrefl _
  have hn : A.val⁻ = 0 := no_range_labels hf _ fun i => by
    rw [← spectralLabels_neg_iff hf A,he, Pi.zero_apply]
    exact lt_irrefl _
  apply ha
  apply Subtype.ext
  change A.val = 0
  rw [← CFC.posPart_sub_negPart A.val A.property,hp,hn,sub_zero]

private theorem kernel_orthogonal (A : SymmetricOperator) {x y : Vector4}
    (hx : A.val.toEuclideanLin x = 0) (hy : y ∈ LinearMap.range A.val⁺.toEuclideanLin) :
    ⟪x,y⟫ = 0 := by
  have he : A.val⁺.toEuclideanLin x = A.val⁻.toEuclideanLin x := by
    rw [← CFC.posPart_sub_negPart A.val A.property,map_sub,LinearMap.sub_apply,sub_eq_zero] at hx
    exact hx
  have ho := spectral_orthogonal A.val (LinearMap.mem_range_self _ x)
    (LinearMap.mem_range_self _ x)
  rw [← he,inner_self_eq_zero] at ho
  obtain ⟨u,rfl⟩ := hy
  have hs : A.val⁺.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A.val)).1
  rw [← hs,ho,inner_zero_left]

theorem spectralLabels_kernel (hf : OpenLabels f) (A : SymmetricOperator)
    {x : Vector4} (hx : A.val.toEuclideanLin x = 0) (hu : ‖x‖ = 1)
    (i : TenLabel) (hi : 0 < f x i) : spectralLabels hf A i = 0 := by
  have h (B : SymmetricOperator) (hb : B.val.toEuclideanLin x = 0) :
      spectralLabels hf B i ≤ 0 := by
    by_contra! hp
    obtain ⟨y,hy,hy',hj⟩ := (spectralLabels_pos_iff hf B i).mp hp
    exact incompatible hf hu hy' (kernel_orthogonal B hb hy) i hi hj
  have hneg : (-A).val.toEuclideanLin x = 0 := by
    change (-A.val).toEuclideanLin x = 0
    rw [map_neg,LinearMap.neg_apply,hx,neg_zero]
  have ht := h (-A) hneg
  rw [spectralLabels_odd,Pi.neg_apply,neg_nonpos] at ht
  exact le_antisymm (h A hx) ht

theorem spectralLabels_full_rank (hf : OpenLabels f) (A : SymmetricOperator)
    (h : ∀ i, spectralLabels hf A i ≠ 0) : Function.Injective A.val.toEuclideanLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hne
  have hu := norm_normalize hne
  obtain ⟨i,hi⟩ := hf.2.2.2.1 _ hu
  apply h i
  apply spectralLabels_kernel hf A _ hu i hi
  rw [NormedSpace.normalize,map_smul,hx,smul_zero]

/-- Two labels alone on a spectral range must occur together. Interpolate
    their two witnesses and use the evenness of the labels to exclude
    cancellation of the witnesses on that segment. -/
theorem spectralLabels_pair (hf : OpenLabels f) (A : SymmetricOperator)
    (i j : TenLabel) (hp : ∀ k, 0 < spectralLabels hf A k ↔ k = i ∨ k = j) :
    ∃ z ∈ LinearMap.range A.val⁺.toEuclideanLin, ‖z‖ = 1 ∧
      0 < f z i ∧ 0 < f z j := by
  obtain ⟨x,hx,hux,hi⟩ := (spectralLabels_pos_iff hf A i).mp ((hp i).mpr (.inl rfl))
  obtain ⟨y,hy,huy,hj⟩ := (spectralLabels_pos_iff hf A j).mp ((hp j).mpr (.inr rfl))
  let R := LinearMap.range A.val⁺.toEuclideanLin
  by_cases h : 0 < f x j
  · exact ⟨x,hx,hux,hi,h⟩
  by_cases h' : 0 < f y i
  · exact ⟨y,hy,huy,h',hj⟩
  let p (t : ℝ) := (1-t) • x + t • y
  have hn (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : p t ≠ 0 := by
    intro hz
    have hxy : (1-t) • x = -(t • y) := eq_neg_of_add_eq_zero_left hz
    have he := congrArg norm hxy
    rw [norm_neg,norm_smul,norm_smul,hux,huy,mul_one,mul_one,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1] at he
    have hne : t ≠ 0 := by linarith
    rw [he,← smul_neg] at hxy
    have e : x = -y := smul_right_injective _ hne hxy
    rw [e,hf.2.1 y] at hi
    exact h' hi
  have hc : Continuous p := by unfold p; fun_prop
  let g (t : ℝ) := radial f i (p t) - radial f j (p t)
  have hg : Continuous g := ((radial_continuous hf i).comp hc).sub
    ((radial_continuous hf j).comp hc)
  have h₀ : 0 ≤ g 0 := by
    simp only [g,p,sub_zero,one_smul,zero_smul,add_zero,radial,hux,
      normalize_eq_self_of_norm_eq_one hux,one_mul]
    exact sub_nonneg.mpr ((not_lt.mp h).trans hi.le)
  have h₁ : g 1 ≤ 0 := by
    simp only [g,p,sub_self,one_smul,zero_smul,zero_add,radial,huy,
      normalize_eq_self_of_norm_eq_one huy,one_mul]
    exact sub_nonpos.mpr ((not_lt.mp h').trans hj.le)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    hg.continuousOn (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨h₁,h₀⟩)
  have hu := norm_normalize (hn t ht)
  have hr : normalize (p t) ∈ R := R.smul_mem _
    (R.add_mem (R.smul_mem _ hx) (R.smul_mem _ hy))
  have heq : f (normalize (p t)) i = f (normalize (p t)) j :=
    mul_left_cancel₀ (norm_ne_zero_iff.mpr (hn t ht)) (sub_eq_zero.mp he)
  obtain ⟨k,hk⟩ := hf.2.2.2.1 _ hu
  rcases (hp k).mp ((spectralLabels_pos_iff hf A k).mpr ⟨_,hr,hu,hk⟩) with rfl | rfl
  · exact ⟨_,hr,hu,hk,heq ▸ hk⟩
  · exact ⟨_,hr,hu,heq.symm ▸ hk,hk⟩

private theorem radial_smul (hf : OpenLabels f) (i : TenLabel) (r : ℝ) (x : Vector4) :
    radial f i (r • x) = |r| * radial f i x := by
  unfold radial
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [normalize_smul_of_neg h,hf.2.1,norm_smul,Real.norm_eq_abs,mul_assoc]
  · simp
  · rw [normalize_smul_of_pos h,norm_smul,Real.norm_eq_abs,mul_assoc]

theorem rangeWeight_smul (hf : OpenLabels f) (r : ℝ) (A : SpectralMatrix) :
    rangeWeight hf (r • A) = |r| • rangeWeight hf A := by
  ext i
  have h : detect hf i (r • A) = |r| • detect hf i A := by
    apply ContinuousMap.ext
    intro u
    change radial f i ((r • A).toEuclideanLin u.val) = |r| * radial f i (A.toEuclideanLin u.val)
    rw [map_smul,LinearMap.smul_apply,radial_smul hf]
  rw [Pi.smul_apply,rangeWeight,h,norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul]
  rfl

/-- On rank one orthogonal projectors the extension agrees exactly with
    the initial labeling, including all its weights. -/
theorem rangeWeight_projector (hf : OpenLabels f) (u : Vector4) (hu : ‖u‖ = 1) :
    rangeWeight hf (Matrix.of (fun i j => projector u (i,j))) = f u := by
  let P : SpectralMatrix := Matrix.of (fun i j => projector u (i,j))
  have hp (x : Vector4) : P.toEuclideanLin x = ⟪u,x⟫ • u := by
    ext i
    change (∑ j, (u i * u j) * x j) = ⟪u,x⟫ * u i
    rw [PiLp.inner_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.inner_apply]
    ring
  ext i
  have he (x : UnitInput) : ‖detect hf i P x‖ = |⟪u,x.val⟫| * f u i := by
    change ‖radial f i (P.toEuclideanLin x.val)‖ = _
    rw [hp,radial_smul hf,radial,normalize_eq_self_of_norm_eq_one hu,hu,one_mul,
      Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (hf.2.2.1 _ _))]
  change ‖detect hf i P‖ = f u i
  apply le_antisymm
  · apply (ContinuousMap.norm_le (detect hf i P) (hf.2.2.1 _ _)).mpr
    intro x
    have hx : ‖x.val‖ = 1 := by simp
    have hb := abs_real_inner_le_norm u x.val
    rw [hu,hx,mul_one] at hb
    rw [he]
    exact mul_le_of_le_one_left (hf.2.2.1 _ _) hb
  · let x : UnitInput := ⟨u, by simpa using hu⟩
    have h := (detect hf i P).norm_coe_le_norm x
    rw [he] at h
    change |⟪u,u⟫| * f u i ≤ _ at h
    simpa [real_inner_self_eq_norm_sq,hu] using h

end
end OAI.BorsukNine
