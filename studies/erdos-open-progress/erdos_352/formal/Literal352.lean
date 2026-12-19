/-
A bridge from Ziyang Qin's HumanFIA formalization to the literal quantifiers of
Erdős #352. Run from the Lean project with
  lake env lean ../../../formal/Literal352.lean
after building Erdos352.Geometry.Euclidean.Triangle.PrescribedArea.
-/
import Erdos352.Geometry.Euclidean.Triangle.PrescribedArea
import Erdos352.Analysis.GeometricMeasure.PlaneCoordinates

open MeasureTheory Erdos352 EuclideanGeometry

set_option autoImplicit false

/-- Product coordinates, completed Lebesgue measurability, a finite real
threshold with non-strict comparison, and the usual unsigned area. -/
theorem literal352 :
    ∃ c > (0 : ℝ), ∀ A : Set (ℝ × ℝ), NullMeasurableSet A volume →
      volume A ≥ ENNReal.ofReal c →
      ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
        |(y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)| / 2 = (1 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := volume_le_of_forall_abs_triangleArea_ne
  refine ⟨C + 1, by positivity, ?_⟩
  intro A hA hlarge
  let B := planeEquiv.symm ⁻¹' A
  have hpres := measurePreserving_planeEquiv.symm
  have hB : NullMeasurableSet B volume := hA.preimage hpres.quasiMeasurePreserving
  have hvol : volume B = volume A := hpres.measure_preimage hA
  by_contra hmiss
  have hav ⦃p q r⦄ (hp : p ∈ B) (hq : q ∈ B) (hr : r ∈ B) :
      |triangleArea p q r| ≠ 1 := by
    intro heq
    apply hmiss
    refine ⟨planeEquiv.symm p, hp, planeEquiv.symm q, hq, planeEquiv.symm r, hr, ?_⟩
    rw [triangleArea_eq_det, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at heq
    exact heq
  have hsmall := hbound 1 one_pos B hB hav
  rw [hvol, mul_one] at hsmall
  exact (not_lt_of_ge (hlarge.trans hsmall))
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < C + 1)).mpr (lt_add_one C))

#print axioms EuclideanGeometry.triangleArea_eq_det
#print axioms Erdos352.measurePreserving_planeEquiv
#print axioms EuclideanGeometry.volume_le_of_forall_abs_triangleArea_ne
#print axioms EuclideanGeometry.exists_triangle_of_volume_ge
#check literal352
#print axioms literal352
