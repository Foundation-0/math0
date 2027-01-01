import Mathlib

/-! # Closed ideals and transport of extended traces

uncompiled_source
Adapted from openai/math at a2bbc6fd79ca59f967fa6599169d1e688ca75185, Apache-2.0.
The interface follows lean/ComparatorChallenges/TraceIdealTransportSupport.lean:1-237.
Proofs and supporting results from lean/OAI/Analysis/TraceCone/
* Basic.lean:71-152,156-172,180-309,324-325
* FiniteIdeal.lean:27-229,235-382
* IdealTransport.lean:25-321,336-418

This version uses a single Mathlib import and retains the comparator declaration order.
It inlines the supporting results, omits unused lemmas, and confines the unitization
notation to the ideal arguments. The transport proof uses canonical convergence of
positive scalar multiples at zero and infinity.
-/

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
variable (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

abbrev Positive := {a : A // 0 ≤ a}

namespace Positive
variable {A}
def zero : Positive A := ⟨0, le_rfl⟩
def add (a b : Positive A) : Positive A := ⟨a.1 + b.1, add_nonneg a.2 b.2⟩
def scale (r : ℝ≥0) (a : Positive A) : Positive A :=
  ⟨(r : ℝ) • a.1, smul_nonneg r.2 a.2⟩
def starMul (x : A) : Positive A := ⟨star x * x, star_mul_self_nonneg x⟩
def mulStar (x : A) : Positive A := ⟨x * star x, mul_star_self_nonneg x⟩
def cut (a : Positive A) (ε : ℝ≥0) : Positive A :=
  ⟨cfcₙ (fun t : ℝ => max (t - (ε : ℝ)) 0) a.1,
    cfcₙ_nonneg (fun _ _ => le_max_right _ _)⟩
end Positive

structure ExtendedTrace where
  toFun : Positive A → ℝ≥0∞
  map_zero : toFun Positive.zero = 0
  map_add : ∀ a b, toFun (Positive.add a b) = toFun a + toFun b
  map_scale : ∀ (r : ℝ≥0), 0 < r → ∀ a,
    toFun (Positive.scale r a) = (r : ℝ≥0∞) * toFun a
  tracial : ∀ x : A, toFun (Positive.starMul x) = toFun (Positive.mulStar x)
  lowerSemicontinuous : LowerSemicontinuous toFun

instance : CoeFun (ExtendedTrace A) (fun _ => Positive A → ℝ≥0∞) :=
  ⟨ExtendedTrace.toFun⟩

def CanonicalConvergence {ι : Type*} (l : Filter ι) (τ : ι → ExtendedTrace A)
    (σ : ExtendedTrace A) : Prop :=
  ∀ (a : Positive A) (ε : ℝ≥0), 0 < ε →
    Filter.limsup (fun i => τ i (Positive.cut a ε)) l ≤ σ a ∧
    σ a ≤ Filter.liminf (fun i => τ i a) l

-- Positive cuts recover the trace by lower semicontinuity.

namespace ExtendedTrace

variable {A} (τ : ExtendedTrace A)

lemma monotone : Monotone τ := by
  intro a b hab
  let c : Positive A := ⟨b.1 - a.1, sub_nonneg.mpr hab⟩
  have hac : Positive.add a c = b := Subtype.ext (add_sub_cancel _ _)
  calc
    τ a ≤ τ a + τ c := le_add_right le_rfl
    _ = τ b := by rw [← τ.map_add, hac]

lemma map_scale_all (r : ℝ≥0) (a : Positive A) :
    τ (Positive.scale r a) = (r : ℝ≥0∞) * τ a := by
  rcases eq_or_lt_of_le r.2 with h | h
  · have hr : r = 0 := NNReal.eq (by simpa using h.symm)
    subst r
    simpa [Positive.scale, Positive.zero] using τ.map_zero
  · exact τ.map_scale r h a

end ExtendedTrace

namespace Positive

variable {A}

lemma cut_le (a : Positive A) (ε : ℝ≥0) : cut a ε ≤ a := by
  change cfcₙ (fun t : ℝ => max (t - (ε : ℝ)) 0) a.1 ≤ a.1
  conv_rhs => rw [← cfcₙ_id ℝ a.1 a.2.isSelfAdjoint]
  refine cfcₙ_mono ?_ (by fun_prop) (by fun_prop) ?_ rfl
  · intro t ht
    exact max_le (sub_le_self _ ε.2) (quasispectrum_nonneg_of_nonneg a.1 a.2 t ht)
  · simp

lemma norm_cut_sub_le (a : Positive A) (ε : ℝ≥0) :
    ‖(cut a ε).1 - a.1‖ ≤ ε := by
  rw [norm_sub_rev]
  have heq : a.1 - (cut a ε).1 =
      cfcₙ (fun t : ℝ => t - max (t - (ε : ℝ)) 0) a.1 := by
    rw [cfcₙ_sub (fun t : ℝ => t) (fun t : ℝ => max (t - (ε : ℝ)) 0) a.1
      (by fun_prop) rfl (by fun_prop) (by simp)]
    simp only [cfcₙ_id' ℝ a.1 a.2.isSelfAdjoint, cut]
  rw [heq]
  apply norm_cfcₙ_le
  intro t ht
  have ht0 := quasispectrum_nonneg_of_nonneg a.1 a.2 t ht
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have hm : max (t - (ε : ℝ)) 0 ≤ t := max_le (sub_le_self _ ε.2) ht0
    exact (neg_nonpos.mpr ε.2).trans (sub_nonneg.mpr hm)
  · have hm := le_max_left (t - (ε : ℝ)) 0
    linarith

lemma tendsto_cut_reciprocal (a : Positive A) :
    Tendsto (fun n : ℕ => cut a (1 / (n + 1))) atTop (𝓝 a) := by
  rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_cut_sub_le _ _)
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end Positive

/-- Lower semicontinuity recovers a trace value from its positive cuts. -/
theorem trace_eq_iSup_positive_cuts (τ : ExtendedTrace A) (a : Positive A) :
    τ a = ⨆ (ε : ℝ≥0) (_ : 0 < ε), τ (Positive.cut a ε) := by
  apply le_antisymm
  · let c := ⨆ (ε : ℝ≥0) (_ : 0 < ε), τ (Positive.cut a ε)
    apply (τ.lowerSemicontinuous.isClosed_preimage c).mem_of_tendsto
        (Positive.tendsto_cut_reciprocal a)
    apply Filter.Eventually.of_forall
    intro n
    change τ (Positive.cut a (1 / (n + 1))) ≤ c
    exact le_iSup_of_le (1 / (n + 1)) (le_iSup_of_le (by positivity) le_rfl)
  · exact iSup_le fun ε => iSup_le fun _ => τ.monotone (Positive.cut_le a ε)

variable {A}

def positiveCut (b : A) (δ : ℝ) : A := cfcₙ (fun t : ℝ => max (t - δ) 0) b

/-- A continuous extension of the manuscript's `gδ` away from the nonnegative
spectrum. The denominator is never zero when `δ>0`. -/
def cutTransfer (δ t : ℝ) : ℝ := Real.sqrt (max (t - δ) 0 / max t δ)

lemma cutTransfer_continuous {δ : ℝ} (hδ : 0 < δ) : Continuous (cutTransfer δ) := by
  unfold cutTransfer
  apply Continuous.sqrt
  exact (continuous_id.sub continuous_const |>.max continuous_const).div
    (continuous_id.max continuous_const) (fun t => ne_of_gt (hδ.trans_le (le_max_right t δ)))

lemma cutTransfer_zero {δ : ℝ} (hδ : 0 < δ) : cutTransfer δ 0 = 0 := by
  simp [cutTransfer, max_eq_right hδ.le, max_eq_right (neg_nonpos.mpr hδ.le)]

lemma cutTransfer_sq {δ t : ℝ} (hδ : 0 < δ) :
    cutTransfer δ t * cutTransfer δ t = max (t - δ) 0 / max t δ := by
  exact Real.mul_self_sqrt (div_nonneg (le_max_right _ _) (hδ.le.trans (le_max_right t δ)))

lemma cutTransfer_product {δ t : ℝ} (hδ : 0 < δ) :
    cutTransfer δ t * t * cutTransfer δ t = max (t - δ) 0 := by
  rw [mul_right_comm, cutTransfer_sq hδ]
  by_cases h : δ ≤ t
  · rw [max_eq_left h]
    exact div_mul_cancel₀ _ (ne_of_gt (hδ.trans_le h))
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    simp

lemma cutTransfer_bound {δ t : ℝ} (hδ : 0 < δ) :
    cutTransfer δ t * cutTransfer δ t ≤ δ⁻¹ * max (t - δ) 0 := by
  rw [cutTransfer_sq hδ, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (le_max_right _ _) hδ (le_max_right _ _)

lemma cutTransfer_cfc_product {b : A} (hb : 0 ≤ b) {δ : ℝ} (hδ : 0 < δ) :
    let g := cfcₙ (cutTransfer δ) b
    g * b * g = positiveCut b δ := by
  have hc := (cutTransfer_continuous hδ).continuousOn (s := quasispectrum ℝ b)
  have hz := cutTransfer_zero hδ
  have hid : ContinuousOn (fun t : ℝ => t) (quasispectrum ℝ b) := continuous_id.continuousOn
  dsimp only
  calc
    cfcₙ (cutTransfer δ) b * b * cfcₙ (cutTransfer δ) b =
        cfcₙ (cutTransfer δ) b * cfcₙ (fun t : ℝ => t) b * cfcₙ (cutTransfer δ) b := by
      rw [cfcₙ_id' ℝ b]
    _ = cfcₙ (fun t : ℝ => cutTransfer δ t * t * cutTransfer δ t) b := by
      rw [cfcₙ_mul (fun t : ℝ => cutTransfer δ t * t) (cutTransfer δ) b
        (hf := hc.mul hid) (hf0 := by simp [hz]) (hg := hc) (hg0 := hz)]
      rw [cfcₙ_mul (cutTransfer δ) (fun t : ℝ => t) b
        (hf := hc) (hf0 := hz) (hg := hid) (hg0 := rfl)]
    _ = positiveCut b δ := cfcₙ_congr (fun t _ => cutTransfer_product hδ)

lemma cutTransfer_cfc_bound {b : A} {δ : ℝ} (hδ : 0 < δ) :
    let g := cfcₙ (cutTransfer δ) b
    g * g ≤ δ⁻¹ • positiveCut b δ := by
  have hc := (cutTransfer_continuous hδ).continuousOn (s := quasispectrum ℝ b)
  have hz := cutTransfer_zero hδ
  have hcut : ContinuousOn (fun t : ℝ => max (t - δ) 0) (quasispectrum ℝ b) :=
    (continuous_id.sub continuous_const |>.max continuous_const).continuousOn
  have hzcut : max (0 - δ) 0 = 0 := max_eq_right (by linarith)
  dsimp only
  calc
    cfcₙ (cutTransfer δ) b * cfcₙ (cutTransfer δ) b =
        cfcₙ (fun t : ℝ => cutTransfer δ t * cutTransfer δ t) b := by
      rw [cfcₙ_mul (cutTransfer δ) (cutTransfer δ) b
        (hf := hc) (hf0 := hz) (hg := hc) (hg0 := hz)]
    _ ≤ cfcₙ (fun t : ℝ => δ⁻¹ * max (t - δ) 0) b :=
      cfcₙ_mono (fun t _ => cutTransfer_bound hδ)
        (hf := hc.mul hc) (hf0 := by simp [hz])
        (hg := continuousOn_const.mul hcut) (hg0 := by change δ⁻¹ * max (0 - δ) 0 = 0; rw [hzcut, mul_zero])
    _ = δ⁻¹ • positiveCut b δ :=
      cfcₙ_const_mul δ⁻¹ (fun t : ℝ => max (t - δ) 0) b (hf := hcut) (h0 := hzcut)

namespace Positive

/-- Positive conjugation inside the same (possibly nonunital) C*-algebra. -/
def conjugate (x : A) (b : Positive A) : Positive A :=
  ⟨star x * b.1 * x, star_left_conjugate_nonneg b.2 x⟩

end Positive

namespace ExtendedTrace

lemma conjugate_le (τ : ExtendedTrace A) (x : A) (b : Positive A) :
    τ (Positive.conjugate x b) ≤ (‖x * star x‖₊ : ℝ≥0∞) * τ b := by
  let y := CFC.sqrt b.1 * x
  have hs : star (CFC.sqrt b.1) = CFC.sqrt b.1 :=
    (CFC.sqrt_nonneg b.1).isSelfAdjoint.star_eq
  have hy : Positive.starMul y = Positive.conjugate x b := by
    apply Subtype.ext
    dsimp [Positive.starMul, Positive.conjugate, y]
    calc
      star (CFC.sqrt b.1 * x) * (CFC.sqrt b.1 * x) =
          star x * (CFC.sqrt b.1 * CFC.sqrt b.1) * x := by simp only [star_mul, hs, mul_assoc]
      _ = star x * b.1 * x := by rw [CFC.sqrt_mul_sqrt_self _ b.2]
  have hbound : Positive.mulStar y ≤ Positive.scale ‖x * star x‖₊ b := by
    have h := CStarAlgebra.star_left_conjugate_le_norm_smul
      (a := CFC.sqrt b.1) (b := x * star x)
    change y * star y ≤ ‖x * star x‖ • b.1
    simpa only [y, star_mul, hs, mul_assoc, CFC.sqrt_mul_sqrt_self _ b.2] using h
  calc
    τ (Positive.conjugate x b) = τ (Positive.starMul y) := congrArg τ hy.symm
    _ = τ (Positive.mulStar y) := τ.tracial y
    _ ≤ τ (Positive.scale ‖x * star x‖₊ b) := τ.monotone hbound
    _ = _ := τ.map_scale_all _ _

lemma conjugate_finite (τ : ExtendedTrace A) (x : A) (b : Positive A) (hb : τ b < ∞) :
    τ (Positive.conjugate x b) < ∞ :=
  (τ.conjugate_le x b).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hb)

end ExtendedTrace

/-- A necessary finite-domain consequence of positive norm-cut comparison. -/
theorem trace_cut_finite_of_near_finite (τ : ExtendedTrace A) (a b : Positive A)
    (ε : ℝ≥0) (hε : 0 < ε) (hab : ‖a.1 - b.1‖ < ε) (hb : τ b < ∞) :
    τ (Positive.cut a ε) < ∞ := by
  let g := cfcₙ (cutTransfer (ε : ℝ)) a.1
  have hε' : (0 : ℝ) < ε := hε
  have hg : g * a.1 * g = (Positive.cut a ε).1 := cutTransfer_cfc_product a.2 hε'
  have hgpos : 0 ≤ g := cfcₙ_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hgstar : star g = g := hgpos.isSelfAdjoint.star_eq
  have hgbound : g * g ≤ (ε : ℝ)⁻¹ • (Positive.cut a ε).1 := cutTransfer_cfc_bound hε'
  have hraw : (Positive.cut a ε).1 - g * b.1 * g ≤ ‖a.1 - b.1‖ • (g * g) := by
    have h := CStarAlgebra.star_left_conjugate_le_norm_smul
      (a := g) (b := a.1 - b.1) (a.2.isSelfAdjoint.sub b.2.isSelfAdjoint)
    simpa only [hgstar, mul_sub, sub_mul, hg] using h
  have hscaled : ‖a.1 - b.1‖ • (g * g) ≤
      (‖a.1 - b.1‖ / (ε : ℝ)) • (Positive.cut a ε).1 := by
    simpa only [smul_smul, div_eq_mul_inv] using
      smul_le_smul_of_nonneg_left hgbound (norm_nonneg (a.1 - b.1))
  have horder : (1 - ‖a.1 - b.1‖ / (ε : ℝ)) • (Positive.cut a ε).1 ≤ g * b.1 * g := by
    rw [sub_smul, one_smul, sub_le_iff_le_add]
    exact (sub_le_iff_le_add.mp (hraw.trans hscaled)).trans_eq (add_comm _ _)
  have hr : 0 < 1 - ‖a.1 - b.1‖ / (ε : ℝ) :=
    sub_pos.mpr ((div_lt_one hε').mpr hab)
  let r : ℝ≥0 := ⟨1 - ‖a.1 - b.1‖ / (ε : ℝ), hr.le⟩
  have htrace : (r : ℝ≥0∞) * τ (Positive.cut a ε) < ∞ := by
    rw [← τ.map_scale_all]
    apply lt_of_le_of_lt (τ.monotone (show Positive.scale r (Positive.cut a ε) ≤
        Positive.conjugate g b from by
          change (r : ℝ) • (Positive.cut a ε).1 ≤ star g * b.1 * g
          rw [hgstar]
          exact horder))
    exact τ.conjugate_finite g b hb
  by_contra hn
  have ht : τ (Positive.cut a ε) = ∞ := not_lt_top_iff.mp hn
  rw [ht, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (ne_of_gt (show (0 : ℝ≥0) < r from hr)))] at htrace
  exact lt_irrefl _ htrace

namespace ExtendedTrace

def scale (r : ℝ≥0) (τ : ExtendedTrace A) : ExtendedTrace A where
  toFun a := (r : ℝ≥0∞) * τ a
  map_zero := by rw [τ.map_zero, mul_zero]
  map_add a b := by rw [τ.map_add, mul_add]
  map_scale s hs a := by rw [τ.map_scale s hs]; ac_rfl
  tracial x := by rw [τ.tracial x]
  lowerSemicontinuous :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous
      τ.lowerSemicontinuous (fun _ _ h => mul_le_mul_of_nonneg_left h bot_le)

@[simp] lemma scale_apply (r : ℝ≥0) (τ : ExtendedTrace A) (a : Positive A) :
    τ.scale r a = (r : ℝ≥0∞) * τ a := rfl

end ExtendedTrace

section
open Unitization CStarAlgebra

/-- Approximate-unit estimate in the original nonunital algebra. -/
lemma residual_norm_bound {x b e : A} (hb : 0 ≤ b)
    (hxb : star x * x ≤ b) (he : IsSelfAdjoint e) (he1 : ‖e‖ ≤ 1) :
    ‖x - x * e‖ ^ 2 ≤ 2 * ‖b - e * b‖ := by
  have heS : star e = e := he.star_eq
  have hr : 0 ≤ b - e * b - b * e + e * b * e := by
    rw [← inr_nonneg_iff (A := A)]
    have hn := star_left_conjugate_nonneg (Unitization.inr_nonneg_iff.mpr hb) (1 - (e : A⁺¹))
    convert hn using 1
    simp only [inr_add, inr_sub, inr_mul, star_sub, star_one, ← inr_star, heS]
    noncomm_ring
  have hle : star (x - x * e) * (x - x * e) ≤ b - e * b - b * e + e * b * e := by
    rw [← inr_le_inr_iff]
    have hh := star_left_conjugate_le_conjugate
      (inr_le_inr_iff.mpr hxb) (1 - (e : A⁺¹))
    convert hh using 1 <;>
      simp only [inr_add, inr_sub, inr_mul, star_sub, star_one, ← inr_star, star_mul, heS] <;>
      noncomm_ring
  calc
    ‖x - x * e‖ ^ 2 = ‖star (x - x * e) * (x - x * e)‖ := by
      rw [CStarRing.norm_star_mul_self, pow_two]
    _ ≤ ‖b - e * b - b * e + e * b * e‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg _)
    _ = ‖(b - e * b) - (b - e * b) * e‖ := by congr 1; noncomm_ring
    _ ≤ ‖b - e * b‖ + ‖(b - e * b) * e‖ := norm_sub_le _ _
    _ ≤ ‖b - e * b‖ + ‖b - e * b‖ * ‖e‖ := add_le_add_right (norm_mul_le _ _) _
    _ ≤ 2 * ‖b - e * b‖ := by nlinarith [norm_nonneg (b - e * b)]

/-- A closed absorbing star ideal contains elements whose square is dominated by one of its positives. -/
lemma closed_ideal_mem_of_square_le
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I)
    {x b : A} (hb : 0 ≤ b) (hxb : star x * x ≤ b) (hbI : b ∈ I) : x ∈ I := by
  let : IsClosed (I : Set A) := hI
  let : PartialOrder I := CStarAlgebra.spectralOrder I
  let : StarOrderedRing I := CStarAlgebra.spectralOrderedRing I
  let l := CStarAlgebra.approximateUnit I
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit I
  have : l.NeBot := hl.toIsApproximateUnit.neBot
  have hbt : Tendsto (fun e : I => (e : A) * b) l (𝓝 b) := by
    have h := hl.tendsto_mul_right (⟨b, hbI⟩ : I)
    exact continuous_subtype_val.tendsto _ |>.comp h
  have hzero : Tendsto (fun e : I => 2 * ‖b - (e : A) * b‖) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := b)).sub hbt).norm.const_mul (2 : ℝ))
  have hsq : Tendsto (fun e : I => ‖x - x * (e : A)‖ ^ 2) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ hzero
    filter_upwards [hl.eventually_isSelfAdjoint, hl.eventually_norm] with e he he1
    exact residual_norm_bound hb hxb (he.map (NonUnitalStarSubalgebraClass.subtype I)) he1
  have hn : Tendsto (fun e : I => ‖x - x * (e : A)‖) l (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  have hxlim : Tendsto (fun e : I => x * (e : A)) l (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using hn
  exact hI.mem_of_tendsto hxlim (Eventually.of_forall fun e => hleft x e e.2)

/-- A closed two-sided star ideal is hereditary. -/
theorem closed_ideal_hereditary
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I)
    (_hright : ∀ (x y : A), x ∈ I → x * y ∈ I)
    {a b : A} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ∈ I) : a ∈ I := by
  have hsq : star (CFC.sqrt a) * CFC.sqrt a = a := by
    rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ ha]
  have hs : CFC.sqrt a ∈ I := closed_ideal_mem_of_square_le I hI hleft (ha.trans hab)
    (by rw [hsq]; exact hab) hb
  have hsS : star (CFC.sqrt a) ∈ I := star_mem hs
  have hm : star (CFC.sqrt a) * CFC.sqrt a ∈ I := I.mul_mem hsS hs
  rwa [hsq] at hm

lemma closed_ideal_star_mul_mem_iff
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I) (x : A) :
    star x * x ∈ I ↔ x ∈ I := by
  constructor
  · exact closed_ideal_mem_of_square_le I hI hleft (star_mul_self_nonneg x) le_rfl
  · exact hleft (star x) x

-- The proof obligations below make the ideal and equivalence constructions well typed.

theorem closed_ideal_weight_exists
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I)
    (hright : ∀ (x y : A), x ∈ I → x * y ∈ I) :
    ∃ τ : ExtendedTrace A, ∀ a : Positive A, τ a = if a.1 ∈ I then 0 else ∞ := by
  classical
  let f : Positive A → ℝ≥0∞ := fun a => if a.1 ∈ I then 0 else ∞
  have hadd (a b : Positive A) : (a.1 + b.1 ∈ I) ↔ (a.1 ∈ I ∧ b.1 ∈ I) := by
    constructor
    · intro h
      exact ⟨closed_ideal_hereditary I hI hleft hright a.2 (le_add_of_nonneg_right b.2) h,
        closed_ideal_hereditary I hI hleft hright b.2 (le_add_of_nonneg_left a.2) h⟩
    · exact fun h => I.add_mem h.1 h.2
  have hscale (r : ℝ) (a : A) (ha : a ∈ I) : r • a ∈ I := by
    have h : (r : ℂ) • a ∈ I := I.smul_mem (r : ℂ) ha
    simpa only [Complex.coe_smul] using h
  have hscale_iff (r : ℝ≥0) (hr : 0 < r) (a : Positive A) :
      (Positive.scale r a).1 ∈ I ↔ a.1 ∈ I := by
    constructor
    · intro h
      have hm := hscale (r : ℝ)⁻¹ _ h
      simpa only [Positive.scale, inv_smul_smul₀ (show (r : ℝ) ≠ 0 by exact_mod_cast hr.ne')] using hm
    · exact hscale r a.1
  refine ⟨{
    toFun := f
    map_zero := by simp [f, Positive.zero]
    map_add := ?_
    map_scale := ?_
    tracial := ?_
    lowerSemicontinuous := ?_ }, fun _ => rfl⟩
  · intro a b
    dsimp [f, Positive.add]
    rw [hadd]
    by_cases ha : a.1 ∈ I <;> by_cases hb : b.1 ∈ I <;> simp [ha, hb]
  · intro r hr a
    dsimp [f]
    rw [hscale_iff r hr a]
    by_cases ha : a.1 ∈ I
    · simp [ha]
    · simp [ha, ENNReal.coe_ne_zero.mpr hr.ne']
  · intro x
    have hm : star x * x ∈ I ↔ x * star x ∈ I := by
      rw [closed_ideal_star_mul_mem_iff I hI hleft x]
      constructor
      · intro hx
        exact hleft x (star x) (star_mem hx)
      · intro hx
        have hs : star x ∈ I := (closed_ideal_star_mul_mem_iff I hI hleft (star x)).mp (by simpa using hx)
        simpa only [star_star] using star_mem hs
    simp only [f, Positive.starMul, Positive.mulStar, hm]
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    by_cases hy : y = ∞
    · subst y
      simp
    · have heq : f ⁻¹' Set.Iic y = {a : Positive A | a.1 ∈ I} := by
        ext a
        by_cases ha : a.1 ∈ I <;> simp [f, ha, hy]
      rw [heq]
      exact hI.preimage continuous_subtype_val

namespace ExtendedTrace
variable (τ : ExtendedTrace A)
def finiteSquareSet : Set A := {x | τ (Positive.starMul x) < ∞}

lemma zero_mem_finiteSquareSet : (0 : A) ∈ τ.finiteSquareSet := by
  simpa [finiteSquareSet, Positive.starMul, Positive.zero] using
    (τ.map_zero ▸ ENNReal.zero_lt_top : τ Positive.zero < ∞)

lemma star_mem_finiteSquareSet {x : A} (hx : x ∈ τ.finiteSquareSet) :
    star x ∈ τ.finiteSquareSet := by
  change τ (Positive.starMul (star x)) < ∞
  have heq : Positive.starMul (star x) = Positive.mulStar x := by
    apply Subtype.ext
    simp [Positive.starMul, Positive.mulStar]
  rw [heq, ← τ.tracial]
  exact hx

lemma smul_mem_finiteSquareSet (c : ℂ) {x : A} (hx : x ∈ τ.finiteSquareSet) :
    c • x ∈ τ.finiteSquareSet := by
  let r : ℝ≥0 := ⟨Complex.normSq c, Complex.normSq_nonneg c⟩
  have heq : Positive.starMul (c • x) = Positive.scale r (Positive.starMul x) := by
    apply Subtype.ext
    dsimp [Positive.starMul, Positive.scale, r]
    simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    change (c * star c) • (star x * x) = (Complex.normSq c : ℝ) • (star x * x)
    rw [mul_comm c (star c)]
    change ((starRingEnd ℂ) c * c) • (star x * x) = _
    rw [← Complex.normSq_eq_conj_mul_self, Complex.coe_smul]
  change τ (Positive.starMul (c • x)) < ∞
  rw [heq, τ.map_scale_all]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hx

lemma add_mem_finiteSquareSet {x y : A}
    (hx : x ∈ τ.finiteSquareSet) (hy : y ∈ τ.finiteSquareSet) :
    x + y ∈ τ.finiteSquareSet := by
  have hb : star (x + y) * (x + y) ≤ (2 : ℝ) • (star x * x + star y * y) := by
    apply sub_nonneg.mp
    convert star_mul_self_nonneg (x - y) using 1
    simp only [two_smul, star_add, star_sub, mul_add, add_mul, mul_sub, sub_mul]
    noncomm_ring
  calc
    τ (Positive.starMul (x + y)) ≤
        τ (Positive.scale 2 (Positive.add (Positive.starMul x) (Positive.starMul y))) :=
      τ.monotone hb
    _ < ∞ := by
      rw [τ.map_scale_all, τ.map_add]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)

lemma mul_mem_finiteSquareSet_left (x : A) {y : A} (hy : y ∈ τ.finiteSquareSet) :
    x * y ∈ τ.finiteSquareSet := by
  have hb : star (x * y) * (x * y) ≤ ‖star x * x‖ • (star y * y) := by
    simpa only [star_mul, mul_assoc] using
      (CStarAlgebra.star_left_conjugate_le_norm_smul (a := y) (b := star x * x))
  calc
    τ (Positive.starMul (x * y)) ≤
        τ (Positive.scale ‖star x * x‖₊ (Positive.starMul y)) := τ.monotone hb
    _ < ∞ := by
      rw [τ.map_scale_all]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hy

def finiteSquareAlgebra : NonUnitalStarSubalgebra ℂ A where
  carrier := τ.finiteSquareSet
  zero_mem' := τ.zero_mem_finiteSquareSet
  add_mem' := τ.add_mem_finiteSquareSet
  smul_mem' := τ.smul_mem_finiteSquareSet
  mul_mem' := fun _ hy => τ.mul_mem_finiteSquareSet_left _ hy
  star_mem' := τ.star_mem_finiteSquareSet

def finiteIdeal : NonUnitalStarSubalgebra ℂ A := τ.finiteSquareAlgebra.topologicalClosure

lemma isClosed_finiteIdeal : IsClosed (τ.finiteIdeal : Set A) := by
  exact NonUnitalStarSubalgebra.isClosed_topologicalClosure _

lemma mul_mem_finiteIdeal_left (x : A) {y : A} (hy : y ∈ τ.finiteIdeal) :
    x * y ∈ τ.finiteIdeal := by
  change y ∈ closure (τ.finiteSquareAlgebra : Set A) at hy
  change x * y ∈ closure (τ.finiteSquareAlgebra : Set A)
  exact (map_mem_closure (continuous_const.mul continuous_id) hy)
    (fun z hz => τ.mul_mem_finiteSquareSet_left x hz)

lemma mul_mem_finiteIdeal_right {x : A} (hx : x ∈ τ.finiteIdeal) (y : A) :
    x * y ∈ τ.finiteIdeal := by
  simpa only [star_mul, star_star] using
    star_mem (τ.mul_mem_finiteIdeal_left (star y) (star_mem hx))

lemma positive_mem_finiteIdeal_of_finite (a : Positive A) (ha : τ a < ∞) :
    a.1 ∈ τ.finiteIdeal := by
  have hs : CFC.sqrt a.1 ∈ τ.finiteSquareAlgebra := by
    have heq : Positive.starMul (CFC.sqrt a.1) = a := by
      apply Subtype.ext
      dsimp [Positive.starMul]
      rw [(CFC.sqrt_nonneg a.1).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ a.2]
    change τ (Positive.starMul (CFC.sqrt a.1)) < ∞
    rwa [heq]
  have hm : CFC.sqrt a.1 * CFC.sqrt a.1 ∈ τ.finiteSquareAlgebra :=
    τ.finiteSquareAlgebra.mul_mem hs hs
  rw [CFC.sqrt_mul_sqrt_self _ a.2] at hm
  exact NonUnitalStarSubalgebra.le_topologicalClosure _ hm

lemma finiteIdeal_le_iff (J : NonUnitalStarSubalgebra ℂ A)
    (hJ : IsClosed (J : Set A))
    (hleft : ∀ (x y : A), y ∈ J → x * y ∈ J)
    (_hright : ∀ (x y : A), x ∈ J → x * y ∈ J) :
    τ.finiteIdeal ≤ J ↔ ∀ a : Positive A, τ a < ∞ → a.1 ∈ J := by
  constructor
  · intro h a ha
    exact h (τ.positive_mem_finiteIdeal_of_finite a ha)
  · intro h
    apply NonUnitalStarSubalgebra.topologicalClosure_minimal _ (ht := hJ)
    intro x hx
    exact closed_ideal_mem_of_square_le J hJ hleft (star_mul_self_nonneg x) le_rfl
      (h (Positive.starMul x) hx)

lemma finite_positive_dense (a : Positive A) (ha : a.1 ∈ τ.finiteIdeal) :
    ∃ b : ℕ → Positive A, (∀ n, τ (b n) < ∞) ∧ Tendsto b atTop (𝓝 a) := by
  let : IsClosed (τ.finiteIdeal : Set A) := τ.isClosed_finiteIdeal
  have hs : CFC.sqrt a.1 ∈ τ.finiteIdeal := by
    rw [CFC.sqrt_eq_real_sqrt _ a.2]
    exact cfcₙ_mem (𝕜' := ℂ) Real.sqrt ha
  change CFC.sqrt a.1 ∈ closure (τ.finiteSquareAlgebra : Set A) at hs
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp hs
  refine ⟨fun n => Positive.starMul (x n), hx, ?_⟩
  have hc : Continuous (fun x : A => Positive.starMul x) := by
    unfold Positive.starMul
    fun_prop
  have heq : Positive.starMul (CFC.sqrt a.1) = a := by
    apply Subtype.ext
    dsimp [Positive.starMul]
    rw [(CFC.sqrt_nonneg a.1).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ a.2]
  simpa only [heq, Function.comp_def] using (hc.tendsto _).comp hlim

lemma positive_mem_finiteIdeal_iff_cuts (a : Positive A) :
    a.1 ∈ τ.finiteIdeal ↔ ∀ (ε : ℝ≥0), 0 < ε → τ (Positive.cut a ε) < ∞ := by
  constructor
  · intro ha ε hε
    obtain ⟨b, hb, ht⟩ := τ.finite_positive_dense a ha
    have ht' : Tendsto (fun n => (b n).1) atTop (𝓝 a.1) := tendsto_subtype_rng.mp ht
    have hnear : ∀ᶠ n in atTop, ‖a.1 - (b n).1‖ < ε := by
      have hnorm : Tendsto (fun n => ‖a.1 - (b n).1‖) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := a.1)).sub ht').norm
      exact hnorm.eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε))
    obtain ⟨n, hn⟩ := hnear.exists
    exact trace_cut_finite_of_near_finite τ a (b n) ε hε hn (hb n)
  · intro h
    apply τ.isClosed_finiteIdeal.mem_of_tendsto
      ((continuous_subtype_val.tendsto a).comp (Positive.tendsto_cut_reciprocal a))
    exact Eventually.of_forall fun n =>
      τ.positive_mem_finiteIdeal_of_finite _ (h (1 / (n + 1)) (by positivity))

end ExtendedTrace

/-- Positive scalar multiples of a finite trace value tend to zero. -/
lemma tendsto_scale_zero_of_finite (τ : ExtendedTrace A) (a : Positive A)
    (ha : τ a < ∞) :
    Tendsto (fun r : ℝ≥0 => τ.scale r a) (𝓝[>] 0) (𝓝 0) := by
  have ht := ((ENNReal.continuous_mul_const ha.ne).comp ENNReal.continuous_coe).tendsto
    (0 : ℝ≥0)
  simpa only [ExtendedTrace.scale_apply, Function.comp_def, ENNReal.coe_zero, zero_mul] using
    ht.mono_left nhdsWithin_le_nhds

theorem finite_domain_ideal_and_scalar_limit (τ : ExtendedTrace A) :
    ∃ I : NonUnitalStarSubalgebra ℂ A,
      IsClosed (I : Set A) ∧
      (∀ (x y : A), y ∈ I → x * y ∈ I) ∧
      (∀ (x y : A), x ∈ I → x * y ∈ I) ∧
      (∀ J : NonUnitalStarSubalgebra ℂ A, IsClosed (J : Set A) →
        (∀ (x y : A), y ∈ J → x * y ∈ J) →
        (∀ (x y : A), x ∈ J → x * y ∈ J) →
        (I ≤ J ↔ ∀ a : Positive A, τ a < ∞ → a.1 ∈ J)) ∧
      (∀ a : Positive A, a.1 ∈ I ↔
        ∀ (ε : ℝ≥0), 0 < ε → τ (Positive.cut a ε) < ∞) ∧
      ∃ ω : ExtendedTrace A,
        (∀ a : Positive A, ω a = if a.1 ∈ I then 0 else ∞) ∧
        CanonicalConvergence A (𝓝[>] (0 : ℝ≥0)) (fun r => τ.scale r) ω := by
  let I := τ.finiteIdeal
  have hl : ∀ (x y : A), y ∈ I → x * y ∈ I :=
    fun x _ hy => τ.mul_mem_finiteIdeal_left x hy
  have hr : ∀ (x y : A), x ∈ I → x * y ∈ I :=
    fun _ y hx => τ.mul_mem_finiteIdeal_right hx y
  obtain ⟨ω, hω⟩ := closed_ideal_weight_exists I τ.isClosed_finiteIdeal hl hr
  refine ⟨I, τ.isClosed_finiteIdeal, hl, hr, τ.finiteIdeal_le_iff,
    τ.positive_mem_finiteIdeal_iff_cuts, ω, hω, ?_⟩
  intro a ε hε
  rw [hω a]
  by_cases ha : a.1 ∈ I
  · simp only [ha, ite_true]
    constructor
    · have hc := (τ.positive_mem_finiteIdeal_iff_cuts a).mp ha ε hε
      exact le_of_eq (tendsto_scale_zero_of_finite τ _ hc).limsup_eq
    · exact bot_le
  · simp only [ha, ite_false]
    refine ⟨le_top, ?_⟩
    have ht : τ a = ∞ := by
      by_contra ht
      exact ha (τ.positive_mem_finiteIdeal_of_finite a (lt_top_iff_ne_top.mpr ht))
    have he : (fun r : ℝ≥0 => τ.scale r a) =ᶠ[𝓝[>] 0] (fun _ => ∞) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [ExtendedTrace.scale_apply, ht]
      exact ENNReal.mul_top (ENNReal.coe_ne_zero.mpr (ne_of_gt hr))
    have hlim : Tendsto (fun r : ℝ≥0 => τ.scale r a) (𝓝[>] 0) (𝓝 ∞) :=
      tendsto_const_nhds.congr' he.symm
    exact le_of_eq hlim.liminf_eq.symm

end

end TraceConeClassification

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

namespace ExtendedTrace

@[ext] theorem ext {τ σ : ExtendedTrace A} (h : ∀ a, τ a = σ a) : τ = σ := by
  cases τ
  cases σ
  congr
  exact funext h

def add (τ σ : ExtendedTrace A) : ExtendedTrace A where
  toFun a := τ a + σ a
  map_zero := by rw [τ.map_zero, σ.map_zero, add_zero]
  map_add a b := by rw [τ.map_add, σ.map_add]; ac_rfl
  map_scale r hr a := by rw [τ.map_scale r hr, σ.map_scale r hr, mul_add]
  tracial x := by rw [τ.tracial x, σ.tracial x]
  lowerSemicontinuous := τ.lowerSemicontinuous.add σ.lowerSemicontinuous

@[simp] theorem add_apply (τ σ : ExtendedTrace A) (a : Positive A) :
    τ.add σ a = τ a + σ a := rfl

def zero : ExtendedTrace A where
  toFun _ := 0
  map_zero := rfl
  map_add _ _ := (add_zero _).symm
  map_scale _ _ _ := (mul_zero _).symm
  tracial _ := rfl
  lowerSemicontinuous := lowerSemicontinuous_const

@[simp] theorem zero_apply (a : Positive A) : (zero : ExtendedTrace A) a = 0 := rfl

/-- Additive idempotence cannot hide any finite nonzero values. -/
theorem idempotent_values {τ : ExtendedTrace A} (hτ : τ.add τ = τ) (a : Positive A) :
    τ a = 0 ∨ τ a = ∞ := by
  by_cases ha : τ a = ∞
  · exact Or.inr ha
  · left
    apply (ENNReal.add_right_inj ha).mp
    simpa only [add_apply, add_zero] using congrArg (fun σ : ExtendedTrace A => σ a) hτ

end ExtendedTrace

def ClosedIdeal (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :=
  {I : NonUnitalStarSubalgebra ℂ A // IsClosed (I : Set A) ∧
    (∀ (x y : A), y ∈ I → x * y ∈ I) ∧ (∀ (x y : A), x ∈ I → x * y ∈ I)}

namespace ExtendedTrace

def finIdeal (τ : ExtendedTrace A) : ClosedIdeal A :=
  ⟨τ.finiteIdeal, τ.isClosed_finiteIdeal, fun x _ hy => τ.mul_mem_finiteIdeal_left x hy,
    fun _ y hx => τ.mul_mem_finiteIdeal_right hx y⟩

lemma lowerSemicontinuous_supportWeight (τ : ExtendedTrace A) :
    LowerSemicontinuous (fun a : Positive A => if τ a = 0 then (0 : ℝ≥0∞) else ∞) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c = ∞
  · subst c
    simp
  · have he : (fun a : Positive A => if τ a = 0 then (0 : ℝ≥0∞) else ∞) ⁻¹' Set.Iic c =
        τ ⁻¹' Set.Iic 0 := by
      ext a
      by_cases ha : τ a = 0 <;> simp [ha, hc]
    rw [he]
    exact τ.lowerSemicontinuous.isClosed_preimage 0

def supportWeight (τ : ExtendedTrace A) : ExtendedTrace A where
  toFun a := if τ a = 0 then 0 else ∞
  map_zero := by simp [τ.map_zero]
  map_add a b := by
    rw [τ.map_add]
    by_cases ha : τ a = 0 <;> by_cases hb : τ b = 0 <;> simp [ha, hb]
  map_scale r hr a := by
    rw [τ.map_scale r hr]
    by_cases ha : τ a = 0 <;> simp [ha, ENNReal.coe_ne_zero.mpr hr.ne']
  tracial x := by rw [τ.tracial x]
  lowerSemicontinuous := τ.lowerSemicontinuous_supportWeight

lemma supportWeight_apply (τ : ExtendedTrace A) (a : Positive A) :
    τ.supportWeight a = if τ a = 0 then 0 else ∞ := rfl

lemma supportWeight_idempotent (τ : ExtendedTrace A) :
    τ.supportWeight.add τ.supportWeight = τ.supportWeight := by
  apply ext
  intro a
  rw [add_apply, supportWeight_apply]
  split <;> simp

def zeroIdeal (τ : ExtendedTrace A) : ClosedIdeal A := τ.supportWeight.finIdeal
end ExtendedTrace

namespace ClosedIdeal
instance : PartialOrder (ClosedIdeal A) := inferInstanceAs (PartialOrder (Subtype _))
def weight (I : ClosedIdeal A) : ExtendedTrace A :=
  (closed_ideal_weight_exists I.1 I.2.1 I.2.2.1 I.2.2.2).choose

lemma weight_apply (I : ClosedIdeal A) (a : Positive A) :
    I.weight a = if a.1 ∈ I.1 then 0 else ∞ :=
  (closed_ideal_weight_exists I.1 I.2.1 I.2.2.1 I.2.2.2).choose_spec a

theorem weight_idempotent (I : ClosedIdeal A) : I.weight.add I.weight = I.weight := by
  apply ExtendedTrace.ext
  intro a
  rw [ExtendedTrace.add_apply, weight_apply]
  split <;> simp

theorem finiteIdeal_weight (I : ClosedIdeal A) : I.weight.finiteIdeal = I.1 := by
  apply le_antisymm
  · apply (ExtendedTrace.finiteIdeal_le_iff _ I.1 I.2.1 I.2.2.1 I.2.2.2).mpr
    intro a ha
    by_contra hn
    rw [weight_apply, ite_eq_right hn] at ha
    exact lt_irrefl _ ha
  · intro x hx
    apply NonUnitalStarSubalgebra.le_topologicalClosure I.weight.finiteSquareAlgebra
    change I.weight (Positive.starMul x) < ∞
    simp only [weight_apply, Positive.starMul, ite_eq_left (I.2.2.1 (star x) x hx)]
    exact ENNReal.zero_lt_top

lemma weight_injective : Function.Injective (weight : ClosedIdeal A → ExtendedTrace A) := by
  intro I J h
  apply Subtype.ext
  simpa only [finiteIdeal_weight] using congrArg ExtendedTrace.finiteIdeal h

theorem le_iff_add_weight (I J : ClosedIdeal A) :
    I ≤ J ↔ I.weight.add J.weight = I.weight := by
  constructor
  · intro h
    apply ExtendedTrace.ext
    intro a
    rw [ExtendedTrace.add_apply, weight_apply, weight_apply]
    by_cases ha : a.1 ∈ I.1
    · simp only [ite_eq_left ha, ite_eq_left (h ha), add_zero]
    · simp only [ite_eq_right ha, top_add]
  · intro h x hx
    have hs : star x * x ∈ I.1 := I.2.2.1 _ _ hx
    have hv := congrArg (fun τ : ExtendedTrace A => τ (Positive.starMul x)) h
    simp only [ExtendedTrace.add_apply, weight_apply, Positive.starMul, ite_eq_left hs,
      zero_add] at hv
    have hj : star x * x ∈ J.1 := by
      by_contra hn
      rw [ite_eq_right hn] at hv
      exact ENNReal.top_ne_zero hv
    exact (closed_ideal_star_mul_mem_iff J.1 J.2.1 J.2.2.1 x).mp hj

end ClosedIdeal

namespace ExtendedTrace

theorem idempotent_zero_on_finIdeal {τ : ExtendedTrace A} (hτ : τ.add τ = τ)
    (a : Positive A) (ha : a.1 ∈ τ.finiteIdeal) : τ a = 0 := by
  obtain ⟨b, hb, ht⟩ := τ.finite_positive_dense a ha
  apply le_antisymm _ bot_le
  apply (τ.lowerSemicontinuous.isClosed_preimage 0).mem_of_tendsto ht
  apply Eventually.of_forall
  intro n
  have hzero : τ (b n) = 0 := (idempotent_values hτ (b n)).resolve_right (hb n).ne
  exact hzero.le

theorem idempotent_eq_weight {τ : ExtendedTrace A} (hτ : τ.add τ = τ) :
    τ.finIdeal.weight = τ := by
  apply ext
  intro a
  rw [ClosedIdeal.weight_apply]
  change (if a.1 ∈ τ.finiteIdeal then 0 else ∞) = τ a
  by_cases ha : a.1 ∈ τ.finiteIdeal
  · rw [ite_eq_left ha, idempotent_zero_on_finIdeal hτ a ha]
  · rw [ite_eq_right ha]
    exact (eq_top_iff.mpr (not_lt.mp (fun hf => ha
      (τ.positive_mem_finiteIdeal_of_finite a hf)))).symm

end ExtendedTrace

def IdempotentTrace (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] := {τ : ExtendedTrace A // τ.add τ = τ}

def closedIdealEquivIdempotent : ClosedIdeal A ≃ IdempotentTrace A where
  toFun I := ⟨I.weight, I.weight_idempotent⟩
  invFun τ := τ.1.finIdeal
  left_inv I := Subtype.ext (ClosedIdeal.finiteIdeal_weight I)
  right_inv τ := Subtype.ext (ExtendedTrace.idempotent_eq_weight τ.2)

/-- Uniqueness of limits for canonical cut limsup/liminf convergence. -/
theorem canonicalConvergence_unique {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → ExtendedTrace A) {τ σ : ExtendedTrace A}
    (hτ : CanonicalConvergence A l f τ) (hσ : CanonicalConvergence A l f σ) : τ = σ := by
  have hle {ρ κ : ExtendedTrace A} (hρ : CanonicalConvergence A l f ρ)
      (hκ : CanonicalConvergence A l f κ) (a : Positive A) : ρ a ≤ κ a := by
    rw [trace_eq_iSup_positive_cuts A ρ a]
    apply iSup_le
    intro ε
    apply iSup_le
    intro hε
    exact ((hρ (Positive.cut a ε) 1 (by norm_num)).2.trans liminf_le_limsup).trans
      (hκ a ε hε).1
  exact ExtendedTrace.ext fun a => le_antisymm (hle hτ hσ a) (hle hσ hτ a)

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def idempotentTraceEquiv (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : IdempotentTrace A ≃ IdempotentTrace B where
  toFun τ := ⟨e τ.1, by rw [← he, τ.2]⟩
  invFun σ := ⟨e.symm σ.1, by
    apply e.injective
    rw [he, e.apply_symm_apply, σ.2]⟩
  left_inv τ := Subtype.ext (e.symm_apply_apply τ.1)
  right_inv σ := Subtype.ext (e.apply_symm_apply σ.1)

def closedIdealEquivOfAdditive (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : ClosedIdeal A ≃ ClosedIdeal B :=
  closedIdealEquivIdempotent.trans ((idempotentTraceEquiv e he).trans
    closedIdealEquivIdempotent.symm)

lemma closedIdealEquivOfAdditive_weight (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) (I : ClosedIdeal A) :
    (closedIdealEquivOfAdditive e he I).weight = e I.weight := by
  exact ExtendedTrace.idempotent_eq_weight
    ((idempotentTraceEquiv e he) (closedIdealEquivIdempotent I)).2

def closedIdealOrderEquivOfAdditive (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : ClosedIdeal A ≃o ClosedIdeal B where
  toEquiv := closedIdealEquivOfAdditive e he
  map_rel_iff' := by
    intro I J
    rw [ClosedIdeal.le_iff_add_weight, ClosedIdeal.le_iff_add_weight,
      closedIdealEquivOfAdditive_weight, closedIdealEquivOfAdditive_weight, ← he]
    exact e.injective.eq_iff

theorem canonicalConvergence_of_pointwise {ι : Type*} (l : Filter ι) [l.NeBot]
    (f : ι → ExtendedTrace A) (σ : ExtendedTrace A)
    (h : ∀ a, Tendsto (fun i => f i a) l (𝓝 (σ a))) :
    CanonicalConvergence A l f σ := by
  intro a ε hε
  exact ⟨(h (Positive.cut a ε)).limsup_eq.le.trans (σ.monotone (Positive.cut_le a ε)),
    (h a).liminf_eq.symm.le⟩

/-- Reindexing a net by its image filter does not change the cut inequalities. -/
lemma canonicalConvergence_map_iff {ι κ : Type*} (l : Filter ι) (g : ι → κ)
    (f : κ → ExtendedTrace A) (σ : ExtendedTrace A) :
    CanonicalConvergence A (map g l) f σ ↔ CanonicalConvergence A l (f ∘ g) σ := by
  simp only [CanonicalConvergence, ← limsup_comp, ← liminf_comp, Function.comp_def]

def PreservesCanonicalConvergence (f : ExtendedTrace A → ExtendedTrace B) : Prop :=
  ∀ (l : Filter (ExtendedTrace A)) (σ : ExtendedTrace A),
    CanonicalConvergence A l id σ → CanonicalConvergence B l f (f σ)

lemma PreservesCanonicalConvergence.net {f : ExtendedTrace A → ExtendedTrace B}
    (hf : PreservesCanonicalConvergence f) {ι : Type*} (l : Filter ι)
    (g : ι → ExtendedTrace A) (σ : ExtendedTrace A)
    (h : CanonicalConvergence A l g σ) :
    CanonicalConvergence B l (f ∘ g) (f σ) := by
  apply (canonicalConvergence_map_iff l g f (f σ)).mp
  apply hf
  apply (canonicalConvergence_map_iff l g id σ).mpr
  exact h

namespace ExtendedTrace

/-- Positive scalar multiples converge to the finite-ideal weight as the scalar tends to zero. -/
theorem scale_zero_limit (τ : ExtendedTrace A) :
    CanonicalConvergence A (𝓝[>] (0 : ℝ≥0)) (fun r => τ.scale r) τ.finIdeal.weight := by
  obtain ⟨I, hI, hl, hr, hu, _, ω, hω, hc⟩ := finite_domain_ideal_and_scalar_limit τ
  have he : I = τ.finiteIdeal := by
    apply le_antisymm
    · apply (hu τ.finiteIdeal τ.isClosed_finiteIdeal
        (fun x _ hy => τ.mul_mem_finiteIdeal_left x hy)
        (fun _ y hx => τ.mul_mem_finiteIdeal_right hx y)).mpr
      exact τ.positive_mem_finiteIdeal_of_finite
    · apply (τ.finiteIdeal_le_iff I hI hl hr).mpr
      exact (hu I hI hl hr).mp le_rfl
  have hωeq : ω = τ.finIdeal.weight := by
    apply ext
    intro a
    rw [hω, ClosedIdeal.weight_apply, he]
    rfl
  rwa [hωeq] at hc

lemma zeroIdeal_weight (τ : ExtendedTrace A) : τ.zeroIdeal.weight = τ.supportWeight :=
  idempotent_eq_weight τ.supportWeight_idempotent

theorem scale_infty_limit (τ : ExtendedTrace A) :
    CanonicalConvergence A atTop (fun r : ℝ≥0 => τ.scale r) τ.zeroIdeal.weight := by
  rw [zeroIdeal_weight]
  apply canonicalConvergence_of_pointwise
  intro a
  by_cases ha : τ a = 0
  · simpa only [scale_apply, supportWeight_apply, ha, ite_true, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · have ht : Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_coe_nhds_top.mpr tendsto_id
    have hm := ENNReal.Tendsto.mul_const ht (b := τ a) (Or.inl ENNReal.top_ne_zero)
    simpa only [scale_apply, supportWeight_apply, ite_eq_right ha, ENNReal.top_mul ha] using hm

lemma scale_zero (τ : ExtendedTrace A) : τ.scale 0 = zero := by
  apply ext
  intro a
  simp only [scale_apply, ENNReal.coe_zero, zero_mul, zero_apply]

end ExtendedTrace

structure TraceConeEquiv (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (B : Type v) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] where
  toEquiv : ExtendedTrace A ≃ ExtendedTrace B
  map_add : ∀ τ σ, toEquiv (τ.add σ) = (toEquiv τ).add (toEquiv σ)
  map_zero : toEquiv ExtendedTrace.zero = ExtendedTrace.zero
  map_scale : ∀ (r : ℝ≥0), 0 < r → ∀ τ, toEquiv (τ.scale r) = (toEquiv τ).scale r
  continuous_toFun : PreservesCanonicalConvergence toEquiv
  continuous_invFun : PreservesCanonicalConvergence toEquiv.symm

namespace TraceConeEquiv
variable (F : TraceConeEquiv A B)

lemma map_scale_all (r : ℝ≥0) (τ : ExtendedTrace A) :
    F.toEquiv (τ.scale r) = (F.toEquiv τ).scale r := by
  by_cases hr : r = 0
  · subst r
    rw [ExtendedTrace.scale_zero, ExtendedTrace.scale_zero, F.map_zero]
  · exact F.map_scale r (pos_iff_ne_zero.mpr hr) τ

def idealOrderIso : ClosedIdeal A ≃o ClosedIdeal B :=
  closedIdealOrderEquivOfAdditive F.toEquiv F.map_add

lemma idealOrderIso_weight (I : ClosedIdeal A) :
    (F.idealOrderIso I).weight = F.toEquiv I.weight :=
  closedIdealEquivOfAdditive_weight F.toEquiv F.map_add I

theorem idealOrderIso_finIdeal (τ : ExtendedTrace A) :
    F.idealOrderIso τ.finIdeal = (F.toEquiv τ).finIdeal := by
  apply ClosedIdeal.weight_injective
  rw [F.idealOrderIso_weight]
  have hc := F.continuous_toFun.net (𝓝[>] (0 : ℝ≥0))
    (fun r => τ.scale r) τ.finIdeal.weight τ.scale_zero_limit
  simp only [Function.comp_def, F.map_scale_all] at hc
  exact canonicalConvergence_unique _ _ hc (F.toEquiv τ).scale_zero_limit

theorem idealOrderIso_zeroIdeal (τ : ExtendedTrace A) :
    F.idealOrderIso τ.zeroIdeal = (F.toEquiv τ).zeroIdeal := by
  apply ClosedIdeal.weight_injective
  rw [F.idealOrderIso_weight]
  have hc := F.continuous_toFun.net atTop
    (fun r : ℝ≥0 => τ.scale r) τ.zeroIdeal.weight τ.scale_infty_limit
  simp only [Function.comp_def, F.map_scale_all] at hc
  exact canonicalConvergence_unique _ _ hc (F.toEquiv τ).scale_infty_limit

end TraceConeEquiv
end TraceConeClassification
end

end OAI
