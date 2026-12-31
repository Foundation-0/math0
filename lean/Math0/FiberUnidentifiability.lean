import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovery on a fiber

The same summary forces a common decision. We compute its sharp real-valued
worst error and weighted squared error, then quantify the effect of estimating
a missing cross moment. We also count the extra scalar linear
observations needed when the summary and target are linear.
-/

set_option autoImplicit false

namespace FiberUnidentifiability

section Recovery

variable {X Y Z : Type*}

/-- For a total decoder, a nonempty target supplies a value outside the image. -/
theorem factorization (S : X → Y) (F : X → Z) [Nonempty Z] :
    (∀ x x', S x = S x' → F x = F x') ↔ ∃ g : Y → Z, F = g ∘ S :=
  Function.factorsThrough_iff F

/-- A pointwise version, which also works for fibers of infinite size. -/
theorem twoPoint (S : X → Y) (F : X → ℝ) (g : Y → ℝ) {x x' : X}
    (h : S x = S x') :
    |F x - F x'| / 2 ≤ max |g (S x) - F x| |g (S x') - F x'| := by
  rw [h]
  have ht := abs_sub_le (F x) (g (S x')) (F x')
  rw [abs_sub_comm (F x) (g (S x'))] at ht
  linarith [le_max_left |g (S x') - F x| |g (S x') - F x'|,
    le_max_right |g (S x') - F x| |g (S x') - F x'|]

theorem twoPointMinimax (S : X → Y) (F : X → ℝ) {x x' : X} (h : S x = S x') :
    |F x - F x'| / 2 ≤ ⨅ g : Y → ℝ, max |g (S x) - F x| |g (S x') - F x'| :=
  le_ciInf fun g => twoPoint S F g h

/-- A sound lower bound incurs the full separation of any two targets in the
same fiber. Taking the supremum over pairs gives the diameter bound. -/
theorem oneSidedQuotientLowerBound (S : X → Y) (F : X → ℝ) (L : Y → ℝ)
    (sound : ∀ z, L (S z) ≤ F z) {x x' : X} (h : S x = S x') :
    |F x - F x'| ≤ max (F x - L (S x)) (F x' - L (S x')) := by
  have hx := sound x
  have hx' := sound x'
  rw [h] at hx ⊢
  rcases le_total (F x') (F x) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (sub_le_sub_left hx' (F x)).trans (le_max_left _ _)
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have hgap : -(F x - F x') ≤ F x' - L (S x') := by linarith
    exact hgap.trans (le_max_right _ _)

/-- The worst error on a finite nonempty set of inputs. -/
noncomputable def worst (s : Finset X) (hs : s.Nonempty) (S : X → Y)
    (F : X → ℝ) (g : Y → ℝ) : ℝ :=
  s.sup' hs (fun x => |g (S x) - F x|)

/-- The min and max are attained. Their midpoint attains half their separation
over all decoders on a common fiber. -/
theorem finiteFiberMinimax (s : Finset X) (hs : s.Nonempty) (S : X → Y) (F : X → ℝ)
    {y : Y} (hy : ∀ x ∈ s, S x = y) :
    ∃ l ∈ s, ∃ u ∈ s, (∀ x ∈ s, F l ≤ F x ∧ F x ≤ F u) ∧
      worst s hs S F (fun _ => (F l + F u) / 2) = (F u - F l) / 2 ∧
      (⨅ g : Y → ℝ, worst s hs S F g) = (F u - F l) / 2 := by
  obtain ⟨l, hl, hmin⟩ := s.exists_min_image F hs
  obtain ⟨u, hu, hmax⟩ := s.exists_max_image F hs
  have lower (g : Y → ℝ) : (F u - F l) / 2 ≤ worst s hs S F g := by
    have h := twoPoint S F g ((hy u hu).trans (hy l hl).symm)
    rw [abs_of_nonneg (sub_nonneg.mpr (hmin u hu))] at h
    let e := fun x => |g (S x) - F x|
    exact h.trans (max_le (Finset.le_sup' e hu) (Finset.le_sup' e hl))
  have mid : worst s hs S F (fun _ => (F l + F u) / 2) = (F u - F l) / 2 := by
    refine le_antisymm (Finset.sup'_le hs _ ?_) (lower _)
    intro x hx
    exact abs_le.mpr ⟨by linarith [hmax x hx], by linarith [hmin x hx]⟩
  refine ⟨l, hl, u, hu, fun x hx => ⟨hmin x hx, hmax x hx⟩, mid, ?_⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨_, mid⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact lower g

end Recovery

section Weighted

variable {X Y : Type*}

/-- Weighted absolute error on a single fiber. Each pair imposes a radius.
The greatest left endpoint of the corresponding intervals is a common center. -/
theorem weightedRadius (s : Finset X) (hs : s.Nonempty) (w f : X → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    IsLeast (Set.range fun b : ℝ => s.sup' hs (fun i => w i * |b - f i|))
      (s.sup' hs fun i => s.sup' hs fun j =>
        |f i - f j| / (1 / w i + 1 / w j)) := by
  let cost := fun b : ℝ => s.sup' hs fun i => w i * |b - f i|
  let gap := fun i j => |f i - f j| / (1 / w i + 1 / w j)
  let r := s.sup' hs fun i => s.sup' hs (gap i)
  have denom (i) (hi : i ∈ s) (j) (hj : j ∈ s) : 0 < 1 / w i + 1 / w j :=
    add_pos (one_div_pos.mpr (hw i hi)) (one_div_pos.mpr (hw j hj))
  have lower (b : ℝ) : r ≤ cost b := by
    have hb (i) (hi : i ∈ s) : |b - f i| ≤ cost b / w i :=
      (le_div_iff₀' (hw i hi)).mpr (Finset.le_sup' (fun j => w j * |b - f j|) hi)
    refine Finset.sup'_le hs _ fun i hi => Finset.sup'_le hs _ fun j hj => ?_
    apply (div_le_iff₀ (denom i hi j hj)).mpr
    rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one]
    have ht := abs_sub_le (f i) b (f j)
    rw [abs_sub_comm (f i) b] at ht
    exact ht.trans (add_le_add (hb i hi) (hb j hj))
  let b := s.sup' hs fun i => f i - r / w i
  have upper : cost b ≤ r := by
    refine Finset.sup'_le hs _ fun i hi => (le_div_iff₀' (hw i hi)).mp ?_
    have hlo : f i - r / w i ≤ b := Finset.le_sup' (fun j => f j - r / w j) hi
    have hhi : b ≤ f i + r / w i := by
      refine Finset.sup'_le hs _ fun j hj => ?_
      have hg : gap j i ≤ r :=
        (Finset.le_sup' (gap j) hi).trans (Finset.le_sup' (fun k => s.sup' hs (gap k)) hj)
      have ht := (div_le_iff₀ (denom j hj i hi)).mp hg
      rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one] at ht
      linarith [le_abs_self (f j - f i)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨⟨b, le_antisymm upper (lower b)⟩, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact lower a

/-- The weights on the fiber need not sum to one. -/
noncomputable def mean (s : Finset X) (w f : X → ℝ) : ℝ :=
  (∑ i ∈ s, w i * f i) / (∑ i ∈ s, w i)

noncomputable def squaredLoss (s : Finset X) (w f : X → ℝ) (b : ℝ) : ℝ :=
  ∑ i ∈ s, w i * (f i - b) ^ 2

theorem centered (s : Finset X) (w f : X → ℝ) (hw : 0 < ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * (f i - mean s w f) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold mean
  rw [mul_div_cancel₀ _ hw.ne', sub_self]

/-- Weighted orthogonality. The identity only needs a positive total mass. -/
theorem weightedPythagoras (s : Finset X) (w f : X → ℝ) (b : ℝ)
    (hw : 0 < ∑ i ∈ s, w i) :
    squaredLoss s w f b = squaredLoss s w f (mean s w f) +
      (∑ i ∈ s, w i) * (mean s w f - b) ^ 2 := by
  let μ := mean s w f
  have h := centered s w f hw
  calc
    _ = ∑ i ∈ s, (w i * (f i - μ) ^ 2 + w i * (μ - b) ^ 2 +
        w i * (f i - μ) * (2 * (μ - b))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, h, zero_mul, add_zero]
      rfl

/-- On this fiber the least total loss is its mass times conditional variance.
For probability weights it is the variance itself. -/
theorem weightedFiberMinimum (s : Finset X) (w f : X → ℝ) (S : X → Y)
    {y : Y} (hy : ∀ i ∈ s, S i = y) (hw : 0 < ∑ i ∈ s, w i) :
    (⨅ g : Y → ℝ, ∑ i ∈ s, w i * (f i - g (S i)) ^ 2) =
      squaredLoss s w f (mean s w f) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨fun _ => mean s w f, rfl⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  calc
    _ ≤ squaredLoss s w f (g y) := by
      rw [weightedPythagoras s w f (g y) hw]
      exact le_add_of_nonneg_right (mul_nonneg hw.le (sq_nonneg _))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hy i hi]

/-- With unit total mass the right side is the expectation of the conditional
variance. Zero-mass fibers contribute zero, regardless of the decoder there. -/
theorem conditionalVariance [DecidableEq Y] (s : Finset X) (w f : X → ℝ)
    (S : X → Y) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (⨅ g : Y → ℝ, ∑ i ∈ s, w i * (f i - g (S i)) ^ 2) =
      ∑ y ∈ s.image S, let t := s.filter (fun i => S i = y)
                       squaredLoss t w f (mean t w f) := by
  let fiber := fun y => s.filter (fun i => S i = y)
  have partition (g : Y → ℝ) :
      (∑ i ∈ s, w i * (f i - g (S i)) ^ 2) =
        ∑ y ∈ s.image S, squaredLoss (fiber y) w f (g y) := by
    have hm : ∀ i ∈ s, S i ∈ s.image S := fun _ hi => Finset.mem_image_of_mem S hi
    rw [← Finset.sum_fiberwise_of_maps_to hm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl ?_
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  apply IsLeast.csInf_eq
  let μ := fun y => mean (fiber y) w f
  refine ⟨⟨μ, partition μ⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  change (∑ y ∈ s.image S, squaredLoss (fiber y) w f (μ y)) ≤ ∑ i ∈ s, w i * (f i - g (S i)) ^ 2
  rw [partition g]
  apply Finset.sum_le_sum
  intro y _
  have h : ∀ i ∈ fiber y, 0 ≤ w i := fun i hi => hw i (Finset.mem_filter.mp hi).1
  rcases (Finset.sum_nonneg h).eq_or_lt with hz | hp
  · have zero (b : ℝ) : squaredLoss (fiber y) w f b = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [(Finset.sum_eq_zero_iff_of_nonneg h).mp hz.symm i hi, zero_mul]
    exact (zero _).le.trans (zero _).ge
  · rw [weightedPythagoras (fiber y) w f (g y) hp]
    exact le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _))

end Weighted

section Ridge

/-! For signal U and decoded-minus-source error E, use
A = E[U²], B = E[E²], C = −E[UE]. The scorer is fixed across calibration draws.
The unconstrained optimum is feasible without clipping in the interior. -/

variable {I : Type*}

noncomputable def risk (A B C g : ℝ) : ℝ :=
  A - 2 * (A - C) * g + (A + B - 2 * C) * g ^ 2

noncomputable def gain (A B C : ℝ) : ℝ :=
  (A - C) / (A + B - 2 * C)

theorem dampingRisk (A B C a : ℝ) (ha : 1 + a ≠ 0) :
    risk A B C (1 / (1 + a)) = (A * a ^ 2 + 2 * C * a + B) / (1 + a) ^ 2 := by
  unfold risk
  field_simp
  ring

/-- The optimizing gain corresponds to damping (B−C)/(A−C) in the interior. -/
theorem interiorGain (A B C : ℝ) (hA : C < A) (hB : C < B) :
    0 < gain A B C ∧ gain A B C < 1 ∧ gain A B C = 1 / (1 + (B - C) / (A - C)) := by
  have hD : 0 < A + B - 2 * C := by linarith
  have ha : 0 < A - C := by linarith
  have hb : 0 < B - C := by linarith
  unfold gain
  refine ⟨div_pos ha hD, (div_lt_one hD).mpr (by linarith), ?_⟩
  have hd : 0 < 1 + (B - C) / (A - C) := add_pos one_pos (div_pos hb ha)
  rw [div_eq_div_iff hD.ne' hd.ne', mul_add, mul_div_cancel₀ _ ha.ne']
  ring

/-- The exact regret for any real gain relative to the unconstrained optimum. -/
theorem riskExcess (A B C g : ℝ) (hD : 0 < A + B - 2 * C) :
    risk A B C g - risk A B C (gain A B C) =
      (A + B - 2 * C) * (g - gain A B C) ^ 2 := by
  have h : (A + B - 2 * C) * gain A B C = A - C := mul_div_cancel₀ _ hD.ne'
  unfold risk
  rw [← h]
  ring

/-- The nonlinear sensitivity of the fitted gain to a cross-moment error. -/
theorem gainDisplacement (A B C c : ℝ)
    (hD : 0 < A + B - 2 * C) (hd : 0 < A + B - 2 * c) :
    gain A B c - gain A B C =
      (A - B) * (c - C) / ((A + B - 2 * c) * (A + B - 2 * C)) := by
  unfold gain
  rw [div_sub_div _ _ hd.ne' hD.ne']
  congr 1
  ring

/-- Exact expected risk of a fitted gain, including clipped fits. -/
theorem expectedRisk (A B C : ℝ) (s : Finset I) (p fit : I → ℝ)
    (hp : (∑ i ∈ s, p i) = 1) :
    (∑ i ∈ s, p i * risk A B C (fit i)) =
      risk A B C (mean s p fit) + (A + B - 2 * C) * squaredLoss s p fit (mean s p fit) := by
  let μ := mean s p fit
  let D := A + B - 2 * C
  have h := centered s p fit (by rw [hp]; exact one_pos)
  calc
    _ = ∑ i ∈ s, (p i * risk A B C μ + D * (p i * (fit i - μ) ^ 2) +
        p i * (fit i - μ) * (2 * D * μ - 2 * (A - C))) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold risk D
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, h, hp, zero_mul, add_zero, one_mul]
      rfl

/-- The general crossover keeps endpoint effects by scoring the mean gain.
For a probability law, the last factor on the left is the gain variance. -/
theorem riskCrossover (A B C b : ℝ) (s : Finset I) (p fit : I → ℝ)
    (hp : (∑ i ∈ s, p i) = 1) :
    (∑ i ∈ s, p i * risk A B C (fit i)) < risk A B C b ↔
      (A + B - 2 * C) * squaredLoss s p fit (mean s p fit) <
        risk A B C b - risk A B C (mean s p fit) := by
  rw [expectedRisk A B C s p fit hp]
  exact (lt_sub_iff_add_lt').symm

/-- Estimation beats the two-term rule exactly when gain variance plus squared
bias costs less than ignoring C. The fit may be a plug-in gain or a clipped fit. -/
theorem twoTermCrossover (A B C : ℝ) (hD : 0 < A + B - 2 * C)
    (s : Finset I) (p fit : I → ℝ) (hp : (∑ i ∈ s, p i) = 1) :
    (∑ i ∈ s, p i * risk A B C (fit i)) < risk A B C (gain A B 0) ↔
      squaredLoss s p fit (mean s p fit) + (mean s p fit - gain A B C) ^ 2 <
        (gain A B 0 - gain A B C) ^ 2 := by
  rw [riskCrossover A B C _ s p fit hp]
  conv_rhs => rw [← mul_lt_mul_iff_right₀ hD, mul_add]
  constructor <;> intro h <;>
    linarith only [h, riskExcess A B C (gain A B 0) hD, riskExcess A B C (mean s p fit) hD]

/-- If only C is estimated and no clipping is used, divide each squared error
by its own squared fitted curvature. The weights may be any finite probability
law. A = B is excluded because the interior gain would then be constant. -/
theorem plugInCrossover (A B C : ℝ) (hne : A ≠ B) (h0 : 0 < A + B)
    (hD : 0 < A + B - 2 * C) (s : Finset I) (p c : I → ℝ)
    (hp : (∑ i ∈ s, p i) = 1) (hc : ∀ i ∈ s, 0 < A + B - 2 * c i) :
    (∑ i ∈ s, p i * risk A B C (gain A B (c i))) < risk A B C (gain A B 0) ↔
      (∑ i ∈ s, p i * ((c i - C) / (A + B - 2 * c i)) ^ 2) < (C / (A + B)) ^ 2 := by
  let fit := fun i => gain A B (c i)
  let k := ((A - B) / (A + B - 2 * C)) ^ 2
  have hk : 0 < k := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hne) hD.ne')
  have disp (x : ℝ) (hx : 0 < A + B - 2 * x) :
      (gain A B x - gain A B C) ^ 2 = k * ((x - C) / (A + B - 2 * x)) ^ 2 := by
    unfold k
    rw [gainDisplacement A B C x hD hx, ← mul_pow, div_mul_div_comm,
        mul_comm (A + B - 2 * C)]
  have ds := weightedPythagoras s p fit (gain A B C) (by rw [hp]; exact one_pos)
  rw [hp, one_mul] at ds
  rw [twoTermCrossover A B C hD s p fit hp, ← ds, disp 0 (by simpa using h0),
      zero_sub, neg_div, neg_sq, mul_zero, sub_zero]
  refine Iff.trans ?_ (mul_lt_mul_iff_right₀ hk)
  rw [Finset.mul_sum]
  suffices squaredLoss s p fit (gain A B C) =
      ∑ i ∈ s, k * (p i * ((c i - C) / (A + B - 2 * c i)) ^ 2) by rw [this]
  apply Finset.sum_congr rfl
  intro i hi
  unfold fit
  rw [disp (c i) (hc i hi), mul_left_comm]

end Ridge

section Linear

variable {K V Y Z W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W]

/-- A linear target is constant on the fibers precisely when it vanishes on
the summary kernel. This applies even if the decoder is allowed to be nonlinear. -/
theorem linearKernel (S : V →ₗ[K] Y) (F : V →ₗ[K] Z) :
    (∀ x x', S x = S x' → F x = F x') ↔ S.ker ≤ F.ker := by
  constructor
  · intro h v hv
    exact LinearMap.mem_ker.mpr (by simpa using h v 0 (by simpa using LinearMap.mem_ker.mp hv))
  · intro h x x' hx
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr (by rw [map_sub, hx, sub_self])))

/-- The new measurements need only distinguish the residual target on ker S. -/
theorem linearSplit (S : V →ₗ[K] Y) (F : V →ₗ[K] Z) (T : V →ₗ[K] W) :
    (∀ x x', S x = S x' → T x = T x' → F x = F x') ↔
      (T.domRestrict S.ker).ker ≤ (F.domRestrict S.ker).ker := by
  constructor
  · intro h v hv
    have hS := LinearMap.mem_ker.mp v.property
    have hT : T v = 0 := LinearMap.mem_ker.mp hv
    exact LinearMap.mem_ker.mpr (show F v = 0 from
      by simpa using h v 0 (by rw [map_zero, hS]) (by rw [map_zero, hT]))
  · intro h x x' hS hT
    let v : S.ker := ⟨x - x', LinearMap.mem_ker.mpr (by rw [map_sub, hS, sub_self])⟩
    have hv : v ∈ (T.domRestrict S.ker).ker := LinearMap.mem_ker.mpr
      (show T (x - x') = 0 by rw [map_sub, hT, sub_self])
    have hF : F (x - x') = 0 := LinearMap.mem_ker.mp (h hv)
    exact sub_eq_zero.mp ((map_sub F x x').symm.trans hF)

variable [FiniteDimensional K V]

/-- Minimum number of extra scalar linear measurements. No independence,
linearity or continuity assumption on the decoder is needed. -/
theorem minimumSplittingRank (S : V →ₗ[K] Y) (F : V →ₗ[K] Z) :
    IsLeast {n : ℕ | ∃ T : V →ₗ[K] (Fin n → K),
      ∀ x x', S x = S x' → T x = T x' → F x = F x'}
      (Module.finrank K (F.domRestrict S.ker).range) := by
  let R := F.domRestrict S.ker
  constructor
  · -- Encode the image of the restricted target, then extend to all of V.
    let e := (Module.finBasis K R.range).equivFun
    obtain ⟨T, hT⟩ := (e.toLinearMap.comp R.rangeRestrict).exists_extend
    refine ⟨T, (linearSplit S F T).mpr ?_⟩
    intro v hv
    have h0 : T v = 0 := LinearMap.mem_ker.mp hv
    have he : T v = e (R.rangeRestrict v) := LinearMap.congr_fun hT v
    have hr : R.rangeRestrict v = 0 := e.injective (by rw [← he, h0, map_zero])
    exact LinearMap.mem_ker.mpr (congrArg Subtype.val hr)
  · -- Rank-nullity on the common residual domain bounds every candidate.
    rintro n ⟨T, hT⟩
    have hk := Submodule.finrank_mono ((linearSplit S F T).mp hT)
    have ht := (T.domRestrict S.ker).range.finrank_le
    rw [Module.finrank_fin_fun] at ht
    have ht' := (T.domRestrict S.ker).finrank_range_add_finrank_ker
    have hf := (F.domRestrict S.ker).finrank_range_add_finrank_ker
    omega

end Linear

/-! ## P7 control pair

The Lean dependency audit is empty for both declarations. Their binders show
that the second still asks the caller to supply the target as a hypothesis. -/

theorem closedExample : True := True.intro

theorem premiseExample (P : Prop) (h : P) : P := h

end FiberUnidentifiability
