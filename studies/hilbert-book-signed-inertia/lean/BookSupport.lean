import BookPath
noncomputable section
open scoped RealInnerProductSpace
namespace HilbertBook.Seam
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    (Q : Seam H)

def turn (x y p : H) := p - (dist y p / dist x p) • (x-p)

/-- Reflection of the short segment through the minimizing crossing, with no
assumption that the two endpoints have different distances to the seam. -/
theorem unfold_at {x y p : H} (hp : p ∈ Q.carrier)
    (hm : dist x p + dist y p = Q.gap x y) (hx : 0 < dist x p) :
    Q.Dominates (turn x y p) y ∧ Q.low x y = ⟪x,turn x y p⟫ := by
  have nr := Q.normal hp hm Q.zero
  have ns := Q.normal hp hm (Q.add hp hp)
  simp only [zero_sub, inner_neg_right] at nr
  rw [add_sub_cancel_left] at ns
  have h0 : dist y p * ⟪x-p,p⟫ + dist x p * ⟪y-p,p⟫ = 0 := by linarith
  have h (q : H) (hq : q ∈ Q.carrier) :
      dist y p * ⟪x-p,q⟫ + dist x p * ⟪y-p,q⟫ ≤ 0 := by
    have hh := Q.normal hp hm hq
    simp only [inner_sub_right] at hh
    linarith
  have hq : ⟪turn x y p,p⟫ = ⟪y,p⟫ := by
    rw [turn, inner_sub_left, real_inner_smul_left]
    rw [inner_sub_left y p] at h0
    field_simp
    linarith
  have hr : 0 ≤ dist y p / dist x p := by positivity
  have hd : dist (turn x y p) p = dist y p := by
    rw [dist_eq_norm, turn, sub_right_comm, sub_self, zero_sub, norm_neg, norm_smul,
      Real.norm_of_nonneg hr, ← dist_eq_norm, div_mul_cancel₀ _ hx.ne']
  have hn : ‖turn x y p‖ = ‖y‖ := by
    have he := congrArg (fun a : ℝ => a^2) hd
    simp only [dist_eq_norm, norm_sub_sq_real, hq] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  refine ⟨⟨hn, ?_⟩,?_⟩
  · intro q hq
    have hh := h q hq
    rw [inner_sub_left y p] at hh
    rw [turn, inner_sub_left, real_inner_smul_left]
    field_simp
    linarith
  · have he : dist x (turn x y p) = Q.gap x y := by
      rw [← hm, dist_eq_norm, turn, show x - (p - (dist y p / dist x p) • (x-p)) =
          (1+dist y p/dist x p) • (x-p) by module,
        norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
        add_mul, one_mul, div_mul_cancel₀ _ hx.ne']
    rw [low, ← he, dist_eq_norm, norm_sub_sq_real,hn]; ring

theorem support_at (x y : H) : ∃ t, Q.Dominates t y ∧ Q.low x y = ⟪x,t⟫ := by
  by_cases hx : x ∈ Q.carrier
  · exact ⟨y,⟨rfl,fun _ _ => le_rfl⟩,Q.low_on hx _⟩
  exact ⟨_,Q.unfold_at (Q.mem x y) rfl (dist_pos.mpr fun e => hx (e ▸ Q.mem x y))⟩

theorem low_add (x y z : H) : Q.low x z + Q.low y z ≤ Q.low (x+y) z := by
  obtain ⟨t,ht,he⟩ := Q.support_at (x+y) z
  rw [he, inner_add_left]
  exact add_le_add (Q.support _ ht) (Q.support _ ht)

theorem low_scale (x y : H) {a : ℝ} (ha : 0 ≤ a) :
    Q.low (a • x) y = a * Q.low x y := by
  obtain ⟨t,ht,he⟩ := Q.support_at x y
  obtain ⟨v,hv,hf⟩ := Q.support_at (a • x) y
  apply le_antisymm
  · rw [he, ← real_inner_smul_left]
    exact Q.support _ ht
  · rw [hf, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (Q.support _ hv) ha

/-- The opposite-sheet test, including every third sheet. -/
theorem low_turn {x y p : H} (hp : p ∈ Q.carrier)
    (hm : dist x p + dist y p = Q.gap x y) (hx : 0 < dist x p) (hy : 0 < dist y p)
    (hle : dist y p ≤ dist x p) (z : H) :
    Q.low x z + ⟪y,z⟫ ≤ Q.low (x+turn x y p) z := by
  have hm' : dist y p + dist x p = Q.gap y x := by rw [Q.symm,add_comm,hm]
  have hv := (Q.unfold_at hp hm' hy).1
  have h := Q.support z hv
  rw [Q.low_symm,real_inner_comm _ z,turn,inner_sub_left,real_inner_smul_left,
    inner_sub_left] at h
  let r := dist y p/dist x p
  have hr : 0 ≤ r := by unfold r; positivity
  have hl : r ≤ 1 := (div_le_one hx).mpr hle
  have e : x+turn x y p = (1-r) • x + (1+r) • p := by unfold turn r; module
  rw [e]
  apply le_trans _ (Q.low_add _ _ _)
  rw [Q.low_scale _ _ (sub_nonneg.mpr hl), Q.low_scale _ _ (by positivity), Q.low_on hp]
  have h' := mul_le_mul_of_nonneg_left h hr
  have hi : r * (dist x p / dist y p) = 1 := by unfold r; field_simp
  linarith only [h',congrArg (fun a => a * (⟪y,z⟫ - ⟪p,z⟫)) hi]

#print axioms low_turn
end HilbertBook.Seam
