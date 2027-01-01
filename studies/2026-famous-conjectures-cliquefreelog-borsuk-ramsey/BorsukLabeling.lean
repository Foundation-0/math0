import BorsukPartners
import BorsukProjectors

/- Passage from arbitrary pieces of a small cover to continuous weights.
   The remaining topological hypothesis is stated in terms of their open
   positive sets. It does not require a triangulation of the input cover. -/

namespace OAI.BorsukNine
open BorsukIncidence
noncomputable section

def OpenLabels (f : Vector4 → TenLabel → ℝ) : Prop :=
  (∀ i, Continuous fun u => f u i) ∧
  (∀ u, f (-u) = f u) ∧
  (∀ u i, 0 ≤ f u i) ∧
  (∀ u, ‖u‖ = 1 → ∃ i, 0 < f u i) ∧
  ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → (∑ j, u j * v j) = 0 →
    ∀ i, 0 < f u i → 0 < f v i → False

theorem open_labels_of_cover (hc : HasTenSmallCover) :
    ∃ f : Vector4 → TenLabel → ℝ, OpenLabels f := by
  classical
  obtain ⟨C, hsub, hcov, hdiam⟩ := hc
  let r (i : TenLabel) := (Real.sqrt 2 - Metric.diam (C i)) / 2
  let f (u : Vector4) (i : TenLabel) := if (C i).Nonempty then
    max 0 (r i - Metric.infDist (projector u) (C i)) else 0
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hp : Continuous projector := by
      unfold projector
      apply (PiLp.continuous_toLp 2 _).comp
      exact continuous_pi fun ij => (PiLp.continuous_apply 2 _ ij.1).mul
        (PiLp.continuous_apply 2 _ ij.2)
    by_cases hi : (C i).Nonempty
    · simp only [f, hi, ite_true]
      exact continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt _).comp hp))
    · simp only [f, hi, ite_false]
      exact continuous_const
  · intro u
    have he : projector (-u) = projector u := by
      ext ij
      change (-u ij.1) * (-u ij.2) = u ij.1 * u ij.2
      exact neg_mul_neg _ _
    simp [f, he]
  · intro u i
    unfold f
    split
    · exact le_max_left _ _
    · exact le_rfl
  · intro u hu
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcov ⟨u,hu,rfl⟩)
    refine ⟨i, ?_⟩
    simp only [f, (show (C i).Nonempty from ⟨_,hi⟩), ite_true]
    apply lt_of_lt_of_le _ (le_max_right _ _)
    have h := Metric.infDist_le_dist_of_mem (x := projector u) hi
    rw [dist_self] at h
    unfold r
    linarith [hdiam i]
  · intro u v hu hv ho i hi hj
    have close (x : Vector4) (hx : 0 < f x i) : ∃ y ∈ C i, dist (projector x) y < r i := by
      by_cases hn : (C i).Nonempty
      · apply (Metric.infDist_lt_iff hn).mp
        simpa [f, hn, lt_max_iff, sub_pos] using hx
      · simp [f, hn] at hx
    obtain ⟨y,hy,huy⟩ := close u hi
    obtain ⟨z,hz,hvz⟩ := close v hj
    have hbound := projector_geometry.1.isBounded.subset (hsub i)
    have hyz := Metric.dist_le_diam_of_mem hbound hy hz
    have h := dist_triangle4 (projector u) y z (projector v)
    rw [dist_comm z (projector v)] at h
    have he : dist (projector u) (projector v) = Real.sqrt 2 := by
      have he' := projector_sq_dist hu hv
      rw [ho] at he'
      apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      linarith
    unfold r at huy hvz
    linarith

/-- The only input left to the reduction is a topological assertion.
    Realization is subordinate, allowing labels to disappear on subdivision. -/
def FacetExistence : Prop :=
  ∀ f : Vector4 → TenLabel → ℝ, OpenLabels f →
    ∃ F : Finset Block, F.Nonempty ∧
      (∀ S ∈ F, S.card = 4) ∧
      (∀ S ∈ F, ∃ x : Vector4, ‖x‖ = 1 ∧ ∀ i ∈ S, 0 < f x i) ∧
      (∀ S ∈ F, ∀ t ⊆ S, t.card = 3 →
        ∃ x y : TenLabel, x ≠ y ∧ insert x t ∈ F ∧ insert y t ∈ F) ∧
      ∀ S ∈ F, ∀ x ∈ Sᶜ, ∀ y ∈ Sᶜ, x ≠ y →
        ∃ t u, t ≠ u ∧ Outside F S x y t ∧ Outside F S x y u

theorem borsuk_of_facets (h : FacetExistence) :
    IsCompact projectorSet ∧
    projectorSet ⊆ traceOneSymmetric ∧
    Metric.diam projectorSet = Real.sqrt 2 ∧
    ¬ HasTenSmallCover := by
  classical
  obtain ⟨hc,hs,hd⟩ := projector_geometry
  refine ⟨hc,hs,hd,fun cov => ?_⟩
  obtain ⟨f,hf⟩ := open_labels_of_cover cov
  obtain ⟨F,hF,h4,hr,he,hp⟩ := h f hf
  let g (x : Vector4) := Finset.univ.filter fun i => 0 < f x i
  have mem (x : Vector4) (i : TenLabel) : i ∈ g x ↔ 0 < f x i := by simp [g]
  obtain ⟨_,_,_,hn,ho⟩ := hf
  apply support_obstruction F
  refine ⟨hF,h4,he,hp,three_miss g ?_ ?_ ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hn x hx
    exact ⟨i, (mem x i).mpr hi⟩
  · intro x y hx hy hz
    exact Finset.disjoint_left.mpr fun {i} hi hj =>
      ho x y hx hy hz i ((mem x i).mp hi) ((mem y i).mp hj)
  · intro S hS
    obtain ⟨x,hx,hpos⟩ := hr S hS
    exact ⟨x,hx,fun i hi => (mem x i).mpr (hpos i hi)⟩

end
end OAI.BorsukNine
