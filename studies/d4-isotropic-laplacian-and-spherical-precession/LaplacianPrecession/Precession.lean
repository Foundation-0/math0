import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# The Landau–Lifshitz–Gilbert field: pointwise identities

`llg γ α s H = -γ (s × H) - α (s × (s × H))` on `ℝ³`, realised as `Fin 3 → ℝ` with Mathlib's cross
product and dot product. `s ⬝ᵥ s` is the squared Euclidean norm.
-/

namespace LaplacianPrecession

open Matrix

/-- Vectors in `ℝ³`. -/
abbrev Vec := Fin 3 → ℝ

theorem dot3 (a b : Vec) : a ⬝ᵥ b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [dotProduct, Fin.sum_univ_three]

theorem cross0 (a b : Vec) : (a ⨯₃ b) 0 = a 1 * b 2 - a 2 * b 1 := by simp [cross_apply]
theorem cross1 (a b : Vec) : (a ⨯₃ b) 1 = a 2 * b 0 - a 0 * b 2 := by simp [cross_apply]
theorem cross2 (a b : Vec) : (a ⨯₃ b) 2 = a 0 * b 1 - a 1 * b 0 := by simp [cross_apply]

theorem vec_ext {a b : Vec} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  funext i; fin_cases i <;> assumption

theorem dot_self_nonneg (a : Vec) : 0 ≤ a ⬝ᵥ a := by
  rw [dot3]; nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]

theorem dot_self_eq_zero {a : Vec} : a ⬝ᵥ a = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [dot3] at h
    have h0 := mul_self_nonneg (a 0)
    have h1 := mul_self_nonneg (a 1)
    have h2 := mul_self_nonneg (a 2)
    exact vec_ext (mul_self_eq_zero.1 (by linarith)) (mul_self_eq_zero.1 (by linarith))
      (mul_self_eq_zero.1 (by linarith))
  · rintro rfl; simp

/-- The Landau–Lifshitz–Gilbert vector field. -/
def llg (γ α : ℝ) (s H : Vec) : Vec := -(γ • (s ⨯₃ H)) - α • (s ⨯₃ (s ⨯₃ H))

/-- Expand cross products, dot products and `llg` into coordinates. -/
macro "coords" : tactic => `(tactic| simp only [llg, dot3, cross0, cross1, cross2, Pi.add_apply,
  Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul])

/-! ### Tangency and alignment -/

/-- **Tangency.** The field is orthogonal to `s`. -/
theorem llg_field_orthogonal_to_s (γ α : ℝ) (s H : Vec) : s ⬝ᵥ llg γ α s H = 0 := by
  coords; ring

/-- **Alignment rate.** `H · V = α |s × H|²`, with no contribution from `γ`. -/
theorem llg_energy_derivative (γ α : ℝ) (s H : Vec) :
    H ⬝ᵥ llg γ α s H = α * ((s ⨯₃ H) ⬝ᵥ (s ⨯₃ H)) := by
  coords; ring

/-- Lagrange's identity. -/
theorem cross_normSq (s H : Vec) :
    (s ⨯₃ H) ⬝ᵥ (s ⨯₃ H) = (s ⬝ᵥ s) * (H ⬝ᵥ H) - (s ⬝ᵥ H) ^ 2 := by
  coords; ring

/-- Without damping the field is linear in `s`. -/
theorem llg_zero_damping (γ : ℝ) (s H : Vec) : llg γ 0 s H = -(γ • (s ⨯₃ H)) := by
  simp [llg]

/-- The field in terms of `s × H`, `H` and `s`. -/
theorem llg_eq (γ α : ℝ) (s H : Vec) :
    llg γ α s H = -(γ • (s ⨯₃ H)) + α • ((s ⬝ᵥ s) • H - (s ⬝ᵥ H) • s) := by
  refine vec_ext ?_ ?_ ?_ <;> coords <;> ring

/-! ### No precession: the field stays in the meridian plane -/

/-- `V_{0,α}(s, H) = α (|s|² H - (s · H) s)`. -/
theorem zero_precession_field (α : ℝ) (s H : Vec) :
    llg 0 α s H = α • ((s ⬝ᵥ s) • H - (s ⬝ᵥ H) • s) := by
  rw [llg_eq]; simp

/-- A subspace that contains `s` and `H` contains `V_{0,α}(s, H)`. -/
theorem zero_precession_field_mem (α : ℝ) {s H : Vec} (P : Submodule ℝ Vec) (hs : s ∈ P)
    (hH : H ∈ P) : llg 0 α s H ∈ P := by
  rw [zero_precession_field]
  exact P.smul_mem _ (P.sub_mem (P.smul_mem _ hH) (P.smul_mem _ hs))

theorem zero_precession_field_mem_span (α : ℝ) (s H : Vec) :
    llg 0 α s H ∈ Submodule.span ℝ {s, H} :=
  zero_precession_field_mem α _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))

/-- For `n ⊥ H`, `n · V_{0,α}(s, H) = -α (s · H) (n · s)`. -/
theorem zero_precession_normal_rate (α : ℝ) (s : Vec) {n H : Vec} (hn : n ⬝ᵥ H = 0) :
    n ⬝ᵥ llg 0 α s H = -(α * (s ⬝ᵥ H)) * (n ⬝ᵥ s) := by
  rw [zero_precession_field, dotProduct_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, hn]
  simp only [smul_eq_mul]; ring

/-! ### Precession: transverse velocity -/

/-- **Transverse velocity.** Along the normal `s × H` of the meridian plane, `V` has component
`-γ |s × H|²`, whatever the damping. If `γ ≠ 0` and `s × H ≠ 0` this is nonzero, so `V` is not in the
plane. -/
theorem precession_breaks_meridian_trap (γ α : ℝ) (s H : Vec) :
    (s ⨯₃ H) ⬝ᵥ llg γ α s H = -γ * ((s ⨯₃ H) ⬝ᵥ (s ⨯₃ H)) ∧
      (γ ≠ 0 → s ⨯₃ H ≠ 0 →
        (s ⨯₃ H) ⬝ᵥ llg γ α s H ≠ 0 ∧ llg γ α s H ∉ Submodule.span ℝ {s, H}) := by
  have key : (s ⨯₃ H) ⬝ᵥ llg γ α s H = -γ * ((s ⨯₃ H) ⬝ᵥ (s ⨯₃ H)) := by coords; ring
  refine ⟨key, fun hγ hs => ?_⟩
  have hne : (s ⨯₃ H) ⬝ᵥ llg γ α s H ≠ 0 := by
    rw [key]
    exact mul_ne_zero (neg_ne_zero.2 hγ) fun h => hs (dot_self_eq_zero.1 h)
  refine ⟨hne, fun hmem => hne ?_⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hmem
  rw [← hab]
  coords; ring

/-! ### Area form -/

/-- The linearisation of `s ↦ llg γ α s H` at `s`, applied to `w`. -/
def llgLin (γ α : ℝ) (s H w : Vec) : Vec :=
  -(γ • (w ⨯₃ H)) - α • (w ⨯₃ (s ⨯₃ H) + s ⨯₃ (w ⨯₃ H))

/-- `llgLin` is the directional derivative of the field. -/
theorem llgLin_hasDerivAt (γ α : ℝ) (s H w : Vec) :
    HasDerivAt (fun ε : ℝ => llg γ α (s + ε • w) H) (llgLin γ α s H w) 0 := by
  have expand : (fun ε : ℝ => llg γ α (s + ε • w) H) = fun ε : ℝ =>
      llg γ α s H + (ε • llgLin γ α s H w + ε ^ 2 • (-(α • (w ⨯₃ (w ⨯₃ H))))) := by
    funext ε
    refine vec_ext ?_ ?_ ?_ <;> simp only [llgLin] <;> coords <;> ring
  rw [expand]
  have h1 : HasDerivAt (fun ε : ℝ => ε • llgLin γ α s H w) (llgLin γ α s H w) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (llgLin γ α s H w)
  have h2 : HasDerivAt (fun ε : ℝ => ε ^ 2 • (-(α • (w ⨯₃ (w ⨯₃ H))))) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (-(α • (w ⨯₃ (w ⨯₃ H))))
  have h3 := HasDerivAt.add (hasDerivAt_const (0 : ℝ) (llg γ α s H)) (HasDerivAt.add h1 h2)
  rw [add_zero, zero_add] at h3
  exact h3

/-- **Rate of the area form under the full linearised field.** For `u`, `v` tangent to the sphere at
`s`, `ω_s(u, v) = s · (u × v)` changes at the rate `-2 α (s · H) ω_s(u, v)`; `γ` does not enter. -/
theorem area_rate (γ α : ℝ) {s H u v : Vec} (hu : s ⬝ᵥ u = 0) (hv : s ⬝ᵥ v = 0) :
    llg γ α s H ⬝ᵥ (u ⨯₃ v) + s ⬝ᵥ (llgLin γ α s H u ⨯₃ v) + s ⬝ᵥ (u ⨯₃ llgLin γ α s H v) =
      -(2 * α * (s ⬝ᵥ H)) * (s ⬝ᵥ (u ⨯₃ v)) := by
  have id : llg γ α s H ⬝ᵥ (u ⨯₃ v) + s ⬝ᵥ (llgLin γ α s H u ⨯₃ v) +
      s ⬝ᵥ (u ⨯₃ llgLin γ α s H v) + (2 * α * (s ⬝ᵥ H)) * (s ⬝ᵥ (u ⨯₃ v)) =
      α * ((s ⬝ᵥ u) * (s ⬝ᵥ (H ⨯₃ v)) + (s ⬝ᵥ v) * (s ⬝ᵥ (u ⨯₃ H))) := by
    simp only [llgLin]; coords; ring
  rw [hu, hv] at id
  linarith

/-- The triple-product identity behind area preservation, for arbitrary `u`, `v`. -/
theorem precession_triple_product (γ : ℝ) (s H u v : Vec) :
    llg γ 0 s H ⬝ᵥ (u ⨯₃ v) + s ⬝ᵥ (llg γ 0 u H ⨯₃ v) + s ⬝ᵥ (u ⨯₃ llg γ 0 v H) = 0 := by
  coords; ring

end LaplacianPrecession
