import Mathlib

/- uncompiled_source
   Derived from openai/math at a2bbc6fd79ca59f967fa6599169d1e688ca75185, Apache-2.0.
   ComparatorChallenges/HilbertCrouzeix.lean:1-143 supplies declarations.
   Selected proofs from lean/OAI/Analysis/HilbertCrouzeix are integrated here,
   retaining the comparator definitions and omitting unrelated results.
-/

namespace OAI

noncomputable section

open Complex Set
open scoped TensorProduct Matrix.Norms.L2Operator Classical ComplexConjugate

namespace HilbertCrouzeix

universe u

abbrev Coeff (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev CoeffSpace (m : ℕ) := EuclideanSpace ℂ (Fin m)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def numericalRange (A : H →L[ℂ] H) : Set ℂ :=
  {z | ∃ x : H, ‖x‖ = 1 ∧ inner ℂ x (A x) = z}

def numericalClosure (A : H →L[ℂ] H) : Set ℂ := closure (numericalRange A)

abbrev Amplification (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (m : ℕ) := UniformSpace.Completion (H ⊗[ℂ] CoeffSpace m)

def tensorOp {m : ℕ} (A : H →L[ℂ] H) (B : Coeff m) :
    Amplification H m →L[ℂ] Amplification H m :=
  (TensorProduct.mapL A (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) B)).completion

def matrixPolynomial {m d : ℕ} (B : Fin (d + 1) → Coeff m) (z : ℂ) : Coeff m :=
  ∑ k : Fin (d + 1), z ^ k.val • B k

def polynomialEval {m d : ℕ} (A : H →L[ℂ] H) (B : Fin (d + 1) → Coeff m) :
    Amplification H m →L[ℂ] Amplification H m :=
  ∑ k : Fin (d + 1), tensorOp (A ^ k.val) (B k)

def normSup {E : Type*} [Norm E] (S : Set ℂ) (f : ℂ → E) : ℝ :=
  if S.Nonempty then sSup ((fun z => ‖f z‖) '' S) else 0
def contourIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (γ : ℝ → ℂ) (f : ℂ → E) : E :=
  ∫ t : ℝ in (0 : ℝ)..1, deriv γ t • f (γ t)

def contourIndex (γ : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * contourIntegral γ (fun w => (w - z)⁻¹)

def IsCauchyContour (K U : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 γ ∧ γ 0 = γ 1 ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U \ K) ∧
  (∀ z ∈ K, contourIndex γ z = 1) ∧
  (∀ z ∉ U, contourIndex γ z = 0)

def chosenContour (K U : Set ℂ) : ℝ → ℂ :=
  Classical.epsilon (IsCauchyContour K U)

variable [CompleteSpace H]

def dunfordIntegral (A : H →L[ℂ] H) (γ : ℝ → ℂ) (f : ℂ → ℂ) : H →L[ℂ] H :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    contourIntegral γ (fun z => f z • resolvent A z)

def holomorphicCalculus (A : H →L[ℂ] H) (U : Set ℂ) (f : ℂ → ℂ) : H →L[ℂ] H :=
  dunfordIntegral A (chosenContour (numericalClosure A) U) f

def matrixUnit {m : ℕ} (i j : Fin m) : Coeff m := Matrix.single i j 1

def holomorphicEval {m : ℕ} (A : H →L[ℂ] H) (U : Set ℂ) (F : ℂ → Coeff m) :
    Amplification H m →L[ℂ] Amplification H m :=
  ∑ i : Fin m, ∑ j : Fin m,
    tensorOp (holomorphicCalculus A U (fun z => F z i j)) (matrixUnit i j)
abbrev RationalMatrix (m : ℕ) := Matrix (Fin m) (Fin m) (RatFunc ℂ)

def poleFreeSet {m : ℕ} (R : RationalMatrix m) : Set ℂ :=
  {z | ∀ i j, (R i j).denom.eval z ≠ 0}

def rationalFunction {m : ℕ} (R : RationalMatrix m) (z : ℂ) : Coeff m :=
  fun i j => RatFunc.eval (RingHom.id ℂ) z (R i j)

def rationalCalculus (A : H →L[ℂ] H) (r : RatFunc ℂ) : H →L[ℂ] H :=
  Polynomial.aeval A r.num * Ring.inverse (Polynomial.aeval A r.denom)

def rationalEval {m : ℕ} (A : H →L[ℂ] H) (R : RationalMatrix m) :
    Amplification H m →L[ℂ] Amplification H m :=
  ∑ i : Fin m, ∑ j : Fin m, tensorOp (rationalCalculus A (R i j)) (matrixUnit i j)
def ZeroConclusion (A : H →L[ℂ] H) : Prop :=
  numericalRange A = ∅ ∧
  (∀ (m : ℕ) (F : ℂ → Coeff m), normSup (numericalRange A) F = 0) ∧
  ∀ (m : ℕ), 0 < m →
    (∀ T : Amplification H m →L[ℂ] Amplification H m, T = 0) ∧
    (∀ (d : ℕ) (B : Fin (d + 1) → Coeff m), polynomialEval A B = 0 ∧
      ‖polynomialEval A B‖ ≤ 2 * normSup (numericalRange A) (matrixPolynomial B)) ∧
    (∀ (U : Set ℂ) (F : ℂ → Coeff m), holomorphicEval A U F = 0 ∧
      ‖holomorphicEval A U F‖ ≤ 2 * normSup (numericalRange A) F) ∧
    (∀ (R : RationalMatrix m), rationalEval A R = 0 ∧
      ‖rationalEval A R‖ ≤ 2 * normSup (numericalRange A) (rationalFunction R))

section CompressionDefinitions
omit [CompleteSpace H]

def compression (A : H →L[ℂ] H) (E : Submodule ℂ H) [E.HasOrthogonalProjection] :
    E →L[ℂ] E := E.orthogonalProjectionOnto.comp (A.comp E.subtypeL)
def completedIsometry {V : Type*} {W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℂ V] [NormedSpace ℂ W]
    (f : V →ₗᵢ[ℂ] W) : UniformSpace.Completion V →ₗᵢ[ℂ] UniformSpace.Completion W :=
  { f.toContinuousLinearMap.completion.toLinearMap with
    norm_map' := f.isometry.completion_map.norm_map_of_map_zero
      (f.toContinuousLinearMap.completion.map_zero) }

def tensorInclusion (E : Submodule ℂ H) (m : ℕ) :
    Amplification E m →ₗᵢ[ℂ] Amplification H m :=
  completedIsometry (TensorProduct.mapIsometry E.subtypeₗᵢ (.id : CoeffSpace m →ₗᵢ[ℂ] CoeffSpace m))

end CompressionDefinitions

-- NumericalRange.lean:16-40,51-52,93-231

section Elementary
omit [CompleteSpace H]

theorem norm_le_of_mem_numericalRange (A : H →L[ℂ] H) {z : ℂ}
    (hz : z ∈ numericalRange A) : ‖z‖ ≤ ‖A‖ := by
  obtain ⟨x, hx, rfl⟩ := hz
  calc
    ‖inner ℂ x (A x)‖ ≤ ‖x‖ * ‖A x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ := by rw [hx]; ring

theorem numericalRange_subset_closedBall (A : H →L[ℂ] H) :
    numericalRange A ⊆ Metric.closedBall 0 ‖A‖ := by
  intro z hz
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    norm_le_of_mem_numericalRange A hz

theorem numericalClosure_subset_closedBall (A : H →L[ℂ] H) :
    numericalClosure A ⊆ Metric.closedBall 0 ‖A‖ :=
  closure_minimal (numericalRange_subset_closedBall A) Metric.isClosed_closedBall

theorem isCompact_numericalClosure (A : H →L[ℂ] H) :
    IsCompact (numericalClosure A) :=
  (isCompact_closedBall (0 : ℂ) ‖A‖).of_isClosed_subset isClosed_closure
    (numericalClosure_subset_closedBall A)

@[simp] theorem normSup_empty {E : Type*} [Norm E] (f : ℂ → E) :
    normSup ∅ f = 0 := by simp [normSup]

lemma exists_unit_phase (w z : ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (c * w).im = 0 ∧ 0 ≤ (c * z).re := by
  have he : ∃ c : ℂ, ‖c‖ = 1 ∧ (c * w).im = 0 := by
    by_cases hw : w = 0
    · exact ⟨1, norm_one, by simp [hw]⟩
    let c : ℂ := (‖w‖ : ℂ)⁻¹ * conj w
    refine ⟨c, ?_, ?_⟩
    · simp [c, norm_inv, norm_ne_zero_iff.mpr hw]
    · simp only [c, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
      simp
  obtain ⟨c, hc, him⟩ := he
  by_cases hre : 0 ≤ (c * z).re
  · exact ⟨c, hc, him, hre⟩
  · exact ⟨-c, by simpa using hc, by simpa only [neg_mul, Complex.neg_im, neg_eq_zero] using him,
      by simpa using (le_of_not_ge hre)⟩

lemma quadratic_cross_im (T : H →L[ℂ] H) (x y : H) (c : ℂ)
    (hc : (c * (inner ℂ x (T y) - conj (inner ℂ y (T x)))).im = 0) :
    (inner ℂ x (T (c • y)) + inner ℂ (c • y) (T x)).im = 0 := by
  simp only [map_smul, inner_smul_right, inner_smul_left]
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.add_im] at *
  linear_combination hc

lemma quadratic_segment_im (T : H →L[ℂ] H) (x y : H)
    (hx : (inner ℂ x (T x)).im = 0) (hy : (inner ℂ y (T y)).im = 0)
    (hxy : (inner ℂ x (T y) + inner ℂ y (T x)).im = 0) (s t : ℝ) :
    (inner ℂ ((s : ℂ) • x + (t : ℂ) • y)
      (T ((s : ℂ) • x + (t : ℂ) • y))).im = 0 := by
  have heq : inner ℂ ((s : ℂ) • x + (t : ℂ) • y)
      (T ((s : ℂ) • x + (t : ℂ) • y)) =
      (s : ℂ)^2 * inner ℂ x (T x) + (s : ℂ) * (t : ℂ) *
        (inner ℂ x (T y) + inner ℂ y (T x)) + (t : ℂ)^2 * inner ℂ y (T y) := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  rw [heq]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im] at *
  linear_combination s * t * hxy + s ^ 2 * hx + t ^ 2 * hy

lemma unit_segment_ne_zero (x y : H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : 0 ≤ (inner ℂ x y).re) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (((1 - t : ℝ) : ℂ) • x + (t : ℂ) • y) ≠ 0 := by
  intro hz
  have hn := norm_add_sq (𝕜 := ℂ) (((1 - t : ℝ) : ℂ) • x) ((t : ℂ) • y)
  simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), norm_smul, hx, hy,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2), inner_smul_left, inner_smul_right,
    Complex.conj_ofReal] at hn
  have hp : 0 ≤ (1 - t) * t * (inner ℂ x y).re :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) hxy
  change 0 = (1 - t) ^ 2 + 2 * ((t : ℂ) * (((1 - t : ℝ) : ℂ) * inner ℂ x y)).re + t ^ 2 at hn
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, zero_mul, add_zero, sub_zero] at hn
  nlinarith [sq_nonneg (1 - 2 * t)]

lemma zero_mem_numericalRange_of_opposite (T : H →L[ℂ] H) (x y : H)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxim : (inner ℂ x (T x)).im = 0) (hyim : (inner ℂ y (T y)).im = 0)
    (hxre : (inner ℂ x (T x)).re ≤ 0) (hyre : 0 ≤ (inner ℂ y (T y)).re) :
    0 ∈ numericalRange T := by
  obtain ⟨c, hc, hcim, hcre⟩ := exists_unit_phase
    (inner ℂ x (T y) - conj (inner ℂ y (T x))) (inner ℂ x y)
  let y' : H := c • y
  have hy' : ‖y'‖ = 1 := by simp [y', norm_smul, hc, hy]
  have hqy : inner ℂ y' (T y') = inner ℂ y (T y) := by
    simp only [y', map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
      RCLike.mul_conj, hc, RCLike.ofReal_one, one_pow, one_mul]
  have hcross := quadratic_cross_im T x y c hcim
  have hpos : 0 ≤ (inner ℂ x y').re := by simpa only [y', inner_smul_right] using hcre
  let v (t : ℝ) : H := (((1 - t : ℝ) : ℂ) • x + (t : ℂ) • y')
  have hv : Continuous v :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul
      continuous_const).add ((Complex.continuous_ofReal).smul continuous_const)
  let f (t : ℝ) : ℝ := (inner ℂ (v t) (T (v t))).re
  have hf : Continuous f := Complex.continuous_re.comp (hv.inner (T.continuous.comp hv))
  have hf0 : f 0 ≤ 0 := by simpa [f, v] using hxre
  have hf1 : 0 ≤ f 1 := by simpa only [f, v, sub_self, Complex.ofReal_zero,
    zero_smul, Complex.ofReal_one, one_smul, zero_add, hqy] using hyre
  obtain ⟨t, ht, hfval⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hf.continuousOn ⟨hf0, hf1⟩
  have hn : v t ≠ 0 := unit_segment_ne_zero x y' hx hy' hpos ht
  have hzero : inner ℂ (v t) (T (v t)) = 0 := by
    apply Complex.ext
    · exact hfval
    · exact quadratic_segment_im T x y' hxim (hqy ▸ hyim) hcross (1 - t) t
  refine ⟨(‖v t‖ : ℂ)⁻¹ • v t, norm_smul_inv_norm hn, ?_⟩
  simp only [map_smul, inner_smul_left, inner_smul_right, hzero, mul_zero]

theorem convex_numericalRange (A : H →L[ℂ] H) : Convex ℝ (numericalRange A) := by
  intro z hz w hw a b ha hb hab
  by_cases hzw : z = w
  · subst w
    simpa only [← add_smul, hab, one_smul] using hz
  obtain ⟨x, hx, hxz⟩ := hz
  obtain ⟨y, hy, hyw⟩ := hw
  let δ : ℂ := w - z
  let z₀ : ℂ := a • z + b • w
  let T : H →L[ℂ] H := conj δ • (A - z₀ • (1 : H →L[ℂ] H))
  have hq (v : H) (hv : ‖v‖ = 1) :
      inner ℂ v (T v) = conj δ * (inner ℂ v (A v) - z₀) := by
    simp only [T, smul_apply, sub_apply, inner_smul_right,
      inner_sub_right, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hv,
      RCLike.ofReal_one, one_pow, mul_one]
  have hxq : inner ℂ x (T x) = ((-b * normSq δ : ℝ) : ℂ) := by
    rw [hq x hx, hxz]
    calc
      conj δ * (z - z₀) = (-b : ℂ) * (conj δ * δ) := by
        have ha' : a = 1 - b := by linarith
        simp only [z₀, δ, ha', Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      _ = ((-b * normSq δ : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self]
        push_cast
        rfl
  have hyq : inner ℂ y (T y) = ((a * normSq δ : ℝ) : ℂ) := by
    rw [hq y hy, hyw]
    calc
      conj δ * (w - z₀) = (a : ℂ) * (conj δ * δ) := by
        have hb' : b = 1 - a := by linarith
        simp only [z₀, δ, hb', Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      _ = ((a * normSq δ : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_conj_mul_self]
        push_cast
        rfl
  obtain ⟨v, hv, hTv⟩ := zero_mem_numericalRange_of_opposite T x y hx hy
    (by simp [hxq]) (by simp [hyq])
    (by simpa only [hxq, Complex.ofReal_re] using
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (normSq_nonneg δ))
    (by simpa only [hyq, Complex.ofReal_re] using mul_nonneg ha (normSq_nonneg δ))
  have hδ : conj δ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr (Ne.symm hzw))
  rw [hq v hv] at hTv
  exact ⟨v, hv, sub_eq_zero.mp ((mul_eq_zero.mp hTv).resolve_left hδ)⟩

theorem convex_numericalClosure (A : H →L[ℂ] H) : Convex ℝ (numericalClosure A) :=
  (convex_numericalRange A).closure

end Elementary

-- Spectrum.lean:16-93

section Elementary
omit [CompleteSpace H]

theorem lowerBound_of_unit_inner (T : H →L[ℂ] H) {δ : ℝ}
    (h : ∀ x : H, ‖x‖ = 1 → δ ≤ ‖inner ℂ x (T x)‖) (x : H) :
    δ * ‖x‖ ≤ ‖T x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let y : H := (‖x‖ : ℂ)⁻¹ • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm hx
  have hl : δ ≤ ‖T y‖ := calc
    δ ≤ ‖inner ℂ y (T y)‖ := h y hy
    _ ≤ ‖y‖ * ‖T y‖ := norm_inner_le_norm _ _
    _ = ‖T y‖ := by rw [hy, one_mul]
  calc
    δ * ‖x‖ ≤ ‖T y‖ * ‖x‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg x)
    _ = ‖T x‖ := by
      simp only [y, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_norm]
      field_simp

theorem antilipschitz_of_lowerBound (T : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x : H, δ * ‖x‖ ≤ ‖T x‖) :
    AntilipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩ T := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simp only [dist_eq_norm]
  change ‖x - y‖ ≤ δ⁻¹ * ‖T x - T y‖
  rw [← map_sub, inv_mul_eq_div]
  exact (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using h (x - y))

end Elementary

theorem isUnit_of_unit_inner (T : H →L[ℂ] H) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x : H, ‖x‖ = 1 → δ ≤ ‖inner ℂ x (T x)‖) : IsUnit T := by
  have hl := antilipschitz_of_lowerBound T hδ (lowerBound_of_unit_inner T h)
  have hadj : ∀ x : H, ‖x‖ = 1 → δ ≤ ‖inner ℂ x (T.adjoint x)‖ := by
    intro x hx
    rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]
    exact h x hx
  have hla := antilipschitz_of_lowerBound T.adjoint hδ
    (lowerBound_of_unit_inner T.adjoint hadj)
  have hc : IsClosed (T.toLinearMap.range : Set H) := hl.isClosed_range T.uniformContinuous
  have hbot : T.toLinearMap.rangeᗮ = ⊥ := by
    rw [T.orthogonal_range]
    exact LinearMap.ker_eq_bot.mpr hla.injective
  have htop : T.toLinearMap.range = ⊤ := by
    rw [← hc.submodule_topologicalClosure_eq]
    exact Submodule.topologicalClosure_eq_top_iff.mpr hbot
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hl.injective, LinearMap.range_eq_top.mp htop⟩

theorem spectrum_subset_numericalClosure (A : H →L[ℂ] H) :
    spectrum ℂ A ⊆ numericalClosure A := by
  intro z hz
  by_contra hnot
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp
    (isClosed_closure.isOpen_compl) z hnot
  have hdist : ∀ w ∈ numericalRange A, δ ≤ ‖z - w‖ := by
    intro w hw
    by_contra! hlt
    have hw' : w ∈ Metric.ball z δ := by
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hlt
    exact hb hw' (subset_closure hw)
  have hu : IsUnit ((algebraMap ℂ (H →L[ℂ] H)) z - A) := by
    apply isUnit_of_unit_inner _ hδ
    intro x hx
    simpa only [sub_apply, ContinuousLinearMap.algebraMap_apply,
      inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hx,
      RCLike.ofReal_one, one_pow, mul_one] using
      hdist (inner ℂ x (A x)) ⟨x, hx, rfl⟩
  exact spectrum.mem_iff.mp hz hu

-- HilbertCrouzeix.lean:115-118
theorem numericalClosure_geometry (A : H →L[ℂ] H) :
    IsCompact (numericalClosure A) ∧ Convex ℝ (numericalClosure A) ∧
      spectrum ℂ A ⊆ numericalClosure A := by
  exact ⟨isCompact_numericalClosure A, convex_numericalClosure A, spectrum_subset_numericalClosure A⟩

-- Compression.lean:16-17,28-57,70-119. The three definitions already appear above.

section Elementary
omit [CompleteSpace H]

theorem compression_pow (A : H →L[ℂ] H) (E : Submodule ℂ H)
    [E.HasOrthogonalProjection] (x : E) {d : ℕ}
    (hmem : ∀ k ≤ d, (A ^ k) (x : H) ∈ E) {k : ℕ} (hk : k ≤ d) :
    (((compression A E) ^ k) x : H) = (A ^ k) (x : H) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ d := by omega
    have hn : A ((A ^ k) (x : H)) ∈ E := by
      simpa only [pow_succ', mul_apply_eq_comp] using hmem (k + 1) hk
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    change E.starProjection (A (((compression A E) ^ k) x : H)) = _
    rw [ih hk']
    exact Submodule.starProjection_eq_self_iff.mpr hn

def iterateSpace {q : ℕ} (A : H →L[ℂ] H) (d : ℕ) (x : Fin q → H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun t : Fin (d + 1) × Fin q => (A ^ t.1.val) (x t.2))

instance iterateSpace_finiteDimensional {q : ℕ} (A : H →L[ℂ] H) (d : ℕ)
    (x : Fin q → H) : FiniteDimensional ℂ (iterateSpace A d x) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem pow_mem_iterateSpace {q : ℕ} (A : H →L[ℂ] H) (d : ℕ) (x : Fin q → H)
    {k : ℕ} (hk : k ≤ d) (j : Fin q) : (A ^ k) (x j) ∈ iterateSpace A d x := by
  apply Submodule.subset_span
  exact ⟨(⟨k, by omega⟩, j), rfl⟩

theorem mem_iterateSpace {q : ℕ} (A : H →L[ℂ] H) (d : ℕ) (x : Fin q → H)
    (j : Fin q) : x j ∈ iterateSpace A d x := by
  simpa using pow_mem_iterateSpace A d x (Nat.zero_le d) j

@[simp] theorem tensorInclusion_tmul (E : Submodule ℂ H) {m : ℕ}
    (x : E) (v : CoeffSpace m) :
    tensorInclusion E m (↑(x ⊗ₜ[ℂ] v)) = (↑((x : H) ⊗ₜ[ℂ] v) : Amplification H m) := by
  change (TensorProduct.mapIsometry E.subtypeₗᵢ (.id : CoeffSpace m →ₗᵢ[ℂ] CoeffSpace m)
    ).toContinuousLinearMap.completion (↑(x ⊗ₜ[ℂ] v)) = _
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

@[simp] theorem tensorOp_tmul {m : ℕ} (A : H →L[ℂ] H) (B : Coeff m)
    (x : H) (v : CoeffSpace m) :
    tensorOp A B (↑(x ⊗ₜ[ℂ] v)) =
      (↑(A x ⊗ₜ[ℂ] (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) B) v) : Amplification H m) := by
  simp only [tensorOp, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul]

theorem polynomialEval_compression_tmul (A : H →L[ℂ] H) (E : Submodule ℂ H)
    [E.HasOrthogonalProjection] {m d : ℕ} (B : Fin (d + 1) → Coeff m)
    (x : E) (v : CoeffSpace m) (hmem : ∀ k ≤ d, (A ^ k) (x : H) ∈ E) :
    tensorInclusion E m (polynomialEval (compression A E) B (↑(x ⊗ₜ[ℂ] v))) =
      polynomialEval A B (↑((x : H) ⊗ₜ[ℂ] v)) := by
  simp only [polynomialEval, sum_apply, map_sum, tensorOp_tmul,
    tensorInclusion_tmul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [compression_pow A E x hmem (Nat.le_of_lt_succ k.isLt)]

@[simp] theorem completion_coe_sum {V : Type*} [NormedAddCommGroup V]
    {ι : Type*} (s : Finset ι) (f : ι → V) :
    (↑(∑ i ∈ s, f i) : UniformSpace.Completion V) = ∑ i ∈ s, (↑(f i) : UniformSpace.Completion V) :=
  map_sum (UniformSpace.Completion.toCompl : V →+ UniformSpace.Completion V) f s

end Elementary

-- HilbertCrouzeix.lean:120-129
omit [CompleteSpace H] in
theorem exists_finite_compression {m d : ℕ} (A : H →L[ℂ] H)
    (B : Fin (d + 1) → Coeff m) (ξ : H ⊗[ℂ] CoeffSpace m) :
    ∃ (E : Submodule ℂ H) (hE : FiniteDimensional ℂ E),
      letI : FiniteDimensional ℂ E := hE
      ∃ η : Amplification E m,
        tensorInclusion E m η = (↑ξ : Amplification H m) ∧
        tensorInclusion E m (polynomialEval (compression A E) B η) =
          polynomialEval A B (↑ξ) := by
  obtain ⟨q, x, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq ξ
  let E := iterateSpace A d x
  let xE (j : Fin q) : E := ⟨x j, mem_iterateSpace A d x j⟩
  let η : Amplification E m := ∑ j : Fin q, (↑(xE j ⊗ₜ[ℂ] v j) : Amplification E m)
  refine ⟨E, inferInstance, η, ?_, ?_⟩
  · simp only [η, map_sum, tensorInclusion_tmul, completion_coe_sum]
    rfl
  · simp only [η, map_sum, completion_coe_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact polynomialEval_compression_tmul A E B (xE j) (v j)
      (fun k hk => pow_mem_iterateSpace A d x hk j)

-- HilbertCrouzeix.lean:131-137, with proofs from Calculus.lean:51-99

theorem rational_denominator_isUnit [Nontrivial H] (A : H →L[ℂ] H)
    {m : ℕ} (R : RationalMatrix m) (hR : numericalClosure A ⊆ poleFreeSet R)
    (i j : Fin m) : IsUnit (Polynomial.aeval A (R i j).denom) := by
  apply (spectrum.zero_notMem_iff ℂ).mp
  rw [spectrum.map_polynomial_aeval]
  rintro ⟨z, hz, hz0⟩
  exact hR (spectrum_subset_numericalClosure A hz) i j hz0

section TrivialSpace
omit [CompleteSpace H]

theorem numericalRange_eq_empty [Subsingleton H] (A : H →L[ℂ] H) :
    numericalRange A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro z ⟨x, hx, h⟩
  have hx0 : x = 0 := Subsingleton.elim _ _
  simp [hx0] at hx

theorem amplification_eq_zero [Subsingleton H] (m : ℕ) (x : Amplification H m) :
    x = 0 := by
  refine UniformSpace.Completion.induction_on x (isClosed_eq continuous_id continuous_const) ?_
  intro a
  have ha : a = 0 := Subsingleton.elim _ _
  simp only [ha, UniformSpace.Completion.coe_zero]

theorem amplifiedOperator_eq_zero [Subsingleton H] (m : ℕ)
    (T : Amplification H m →L[ℂ] Amplification H m) : T = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  exact amplification_eq_zero m (T x)

end TrivialSpace

theorem zeroConclusion [Subsingleton H] (A : H →L[ℂ] H) : ZeroConclusion A := by
  have hW := numericalRange_eq_empty A
  refine ⟨hW, ?_, ?_⟩
  · intro m F
    simp [hW]
  · intro m hm
    refine ⟨amplifiedOperator_eq_zero m, ?_, ?_, ?_⟩
    · intro d B
      have hP := amplifiedOperator_eq_zero m (polynomialEval A B)
      exact ⟨hP, by simp only [hP, hW, normSup_empty, mul_zero]; exact le_of_eq ContinuousLinearMap.opNorm_zero⟩
    · intro U F
      have hF := amplifiedOperator_eq_zero m (holomorphicEval A U F)
      exact ⟨hF, by simp only [hF, hW, normSup_empty, mul_zero]; exact le_of_eq ContinuousLinearMap.opNorm_zero⟩
    · intro R
      have hR := amplifiedOperator_eq_zero m (rationalEval A R)
      exact ⟨hR, by simp only [hR, hW, normSup_empty, mul_zero]; exact le_of_eq ContinuousLinearMap.opNorm_zero⟩

end HilbertCrouzeix

end

end OAI

-- Adapted from openai/math (Apache-2.0, see LICENSE).
-- ComparatorChallenges/DirectCrouzeix.lean:3-32,37-44. Only the lower bound.
namespace OAI

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace DirectCrouzeix

def numericalRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Set ℂ :=
  {z | ∃ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 ∧
    inner ℂ u (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A u) = z}

def polynomialValue {m d : ℕ} (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ)
    (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ k : Fin (d + 1), z ^ (k : ℕ) • B k

def tensorEvaluation {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  ∑ k : Fin (d + 1), (A ^ (k : ℕ)) ⊗ₖ (B k)

def rangeMaximum {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  sSup ((fun z => ‖polynomialValue B z‖) '' numericalRange A)

def UniversalBound (c : ℝ) : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m →
    ∀ (A : Matrix (Fin n) (Fin n) ℂ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ),
      ‖tensorEvaluation A B‖ ≤ c * rangeMaximum A B

-- OAI/Analysis/DirectCrouzeix/NumericalRange.lean:11-29,41-54.
theorem numericalRange_eq_image {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    numericalRange A =
      (fun u : EuclideanSpace ℂ (Fin n) => inner ℂ u
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A u)) '' Metric.sphere 0 1 := by
  ext z
  simp [numericalRange, Set.mem_image]

theorem isCompact_numericalRange {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsCompact (numericalRange A) := by
  rw [numericalRange_eq_image]
  exact (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).image
    (continuous_id.inner (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).continuous)

theorem numericalRange_nonempty {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) : (numericalRange A).Nonempty := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [numericalRange_eq_image]
  exact (NormedSpace.sphere_nonempty.mpr (by norm_num : (0 : ℝ) ≤ 1)).image _

theorem continuous_polynomialValue {m d : ℕ}
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) : Continuous (polynomialValue B) := by
  unfold polynomialValue
  exact continuous_finsetSum _ (fun k _ => (continuous_id.pow _).smul continuous_const)

theorem rangeMaximum_attained {n m d : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    ∃ z ∈ numericalRange A, ‖polynomialValue B z‖ = rangeMaximum A B := by
  have hc := (isCompact_numericalRange A).image (continuous_polynomialValue B).norm
  have hne := (numericalRange_nonempty hn A).image (fun z => ‖polynomialValue B z‖)
  obtain ⟨z, hz, he⟩ := hc.sSup_mem hne
  exact ⟨z, hz, he⟩

-- OAI/Analysis/DirectCrouzeix/Sharpness.lean:17-89, with explicit sign handling.
section
universe u_46
theorem norm_entry_le_l2_opNorm {ι : Type u_46} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ ι := EuclideanSpace.single j 1
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  have he : ‖e‖ = 1 := by simp [e]
  have hij : (T e) i = A i j := by
    change (A *ᵥ Pi.single j 1) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  calc
    ‖A i j‖ = ‖(T e) i‖ := congrArg norm hij.symm
    _ ≤ ‖T e‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖e‖ := T.le_opNorm _
    _ = ‖A‖ := by simp [T, he, Matrix.l2_opNorm_toEuclideanCLM]

end
def sharpnessMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 0, 0]

def sharpnessCoefficients : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![0, 1]

theorem norm_le_one_of_mem_sharpnessRange {z : ℂ}
    (hz : z ∈ numericalRange sharpnessMatrix) : ‖z‖ ≤ 1 := by
  obtain ⟨u, hu, rfl⟩ := hz
  have hsum : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 := by
    simpa [hu, Fin.sum_univ_two] using (EuclideanSpace.norm_sq_eq u).symm
  have hev : inner ℂ u
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) sharpnessMatrix u) =
      2 * star (u 0) * u 1 := by
    simp [sharpnessMatrix, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toEuclideanCLM, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hev]
  simp only [norm_mul, norm_star]
  norm_num
  nlinarith [sq_nonneg (‖u 0‖ - ‖u 1‖)]

@[simp] theorem sharpness_polynomialValue (z : ℂ) :
    polynomialValue (d := 1) sharpnessCoefficients z = z • 1 := by
  simp [polynomialValue, sharpnessCoefficients, Fin.sum_univ_two]

@[simp] theorem sharpness_tensorEvaluation :
    tensorEvaluation (d := 1) sharpnessMatrix sharpnessCoefficients =
      sharpnessMatrix ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  simp [tensorEvaluation, sharpnessCoefficients, Fin.sum_univ_two]

theorem sharpness_rangeMaximum_le_one :
    rangeMaximum (d := 1) sharpnessMatrix sharpnessCoefficients ≤ 1 := by
  obtain ⟨z, hz, he⟩ := rangeMaximum_attained (by norm_num : 0 < 2)
    sharpnessMatrix (d := 1) sharpnessCoefficients
  rw [← he, sharpness_polynomialValue, norm_smul, norm_one, mul_one]
  exact norm_le_one_of_mem_sharpnessRange hz

theorem sharpness_tensor_norm_ge_two :
    2 ≤ ‖tensorEvaluation (d := 1) sharpnessMatrix sharpnessCoefficients‖ := by
  have h := norm_entry_le_l2_opNorm
    (sharpnessMatrix ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (0, 0) (1, 0)
  rw [sharpness_tensorEvaluation]
  simpa [sharpnessMatrix, Matrix.kroneckerMap_apply] using h

theorem uniform_sharpness (c : ℝ) (hc : UniversalBound c) : 2 ≤ c := by
  have h := sharpness_tensor_norm_ge_two.trans
    (hc 2 1 1 (by norm_num) (by norm_num) sharpnessMatrix sharpnessCoefficients)
  have hnonneg : 0 ≤ rangeMaximum (d := 1) sharpnessMatrix sharpnessCoefficients := by
    obtain ⟨z, _, he⟩ := rangeMaximum_attained (by norm_num : 0 < 2)
      sharpnessMatrix (d := 1) sharpnessCoefficients
    rw [← he]
    exact norm_nonneg _
  have hcpos : 0 ≤ c := by
    by_contra hn
    have hle := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn) hnonneg
    exact (by norm_num : ¬ (2 : ℝ) ≤ 0) (h.trans hle)
  simpa only [mul_one] using h.trans
    (mul_le_mul_of_nonneg_left sharpness_rangeMaximum_le_one hcpos)

end DirectCrouzeix

end

end OAI
