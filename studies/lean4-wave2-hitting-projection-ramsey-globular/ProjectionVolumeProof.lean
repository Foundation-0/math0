import Mathlib
import OAI.Geometry.ProjectionVolume.Arithmetic
import OAI.Geometry.ProjectionVolume.ProductBrightness
import OAI.Geometry.ProjectionVolume.ProductZonotope
import OAI.Geometry.ProjectionVolume.ProjectionReconstruction

/- uncompiled_source
   openai/math, ComparatorChallenges/ProjectionVolume.lean, lines 45-55.
   Model.lean supplies the definitions on lines 12-43. The geometry below
   uses the lower-level results of OAI/Geometry/ProjectionVolume.
   No dependency on ProductCounterexample.lean is needed. -/

namespace OAI

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace Paper092

private theorem witness_body_volume :
    (volume (projectionBody productWitness)).toReal =
      (121 : ℝ) / ((Nat.factorial 9 : ℝ) ^ 20 * (Nat.factorial 10 : ℝ) ^ 20) := by
  have hbody : projectionBody productWitness = productZonotope :=
    projectionBody_eq_of_brightness_eq_support productZonotope_isCompact
      productZonotope_nonempty productZonotope_convex fun u =>
        (productWitness_brightness u).trans (productZonotope_support u).symm
  rw [hbody]
  exact productZonotope_volume_real

set_option maxHeartbeats 800000 in
private theorem witness_exact_ratio :
    normalizedProjectionVolume productWitness / simplexConstant 20 =
      (22355476 : ℝ) / 22020096 := by
  unfold normalizedProjectionVolume
  rw [witness_body_volume, productWitness_volume_real]
  norm_num [simplexConstant, Nat.factorial]

theorem product_counterexample :
    (IsCompact productWitness ∧ Convex ℝ productWitness ∧
      (interior productWitness).Nonempty) ∧
    normalizedProjectionVolume productWitness / simplexConstant 20 =
      (121 * (Nat.choose 20 10 : ℝ)) / (21 * (2 : ℝ) ^ 20) ∧
    normalizedProjectionVolume productWitness / simplexConstant 20 =
      (22355476 : ℝ) / 22020096 ∧
    1 < normalizedProjectionVolume productWitness / simplexConstant 20 ∧
    (volume (projectionBody productWitness)).toReal >
      simplexConstant 20 * (volume productWitness).toReal ^ 19 := by
  have hchoose : Nat.choose 20 10 = 184756 := by
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num : 10 ≤ 20)]
    norm_num [Nat.factorial]
  have hstrict : 1 < normalizedProjectionVolume productWitness / simplexConstant 20 := by
    rw [witness_exact_ratio]
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 22020096)).mpr
    have hgap : (22355476 : ℝ) = 22020096 + 335380 := by norm_num
    rw [one_mul, hgap]
    exact lt_add_of_pos_right _ (by norm_num)
  refine ⟨productWitness_is_convex_body, ?_, witness_exact_ratio, hstrict, ?_⟩
  · rw [witness_exact_ratio, hchoose]
    norm_num
  · have hc : 0 < simplexConstant 20 := by norm_num [simplexConstant, Nat.factorial]
    have hv : 0 < (volume productWitness).toReal := by
      rw [productWitness_volume_real]
      norm_num [Nat.factorial]
    have hnorm := (lt_div_iff₀ hc).mp hstrict
    rw [one_mul] at hnorm
    change simplexConstant 20 <
      (volume (projectionBody productWitness)).toReal / (volume productWitness).toReal ^ 19
      at hnorm
    exact (lt_div_iff₀ (pow_pos hv 19)).mp hnorm

end Paper092

end

end OAI
