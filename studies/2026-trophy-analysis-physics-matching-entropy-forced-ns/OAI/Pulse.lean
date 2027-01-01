import OAI.Spin
import OAI.Halt
import OAI.Comparison

namespace OAI.BalancedTransport
noncomputable section
open Set

def radial (r : ℝ) : ℝ := Real.exp 1 * expNegInvGlue (5-r)
def angle (h t : ℝ) : ℝ := (Real.pi/2+h)*Real.smoothTransition t
def driven (h : ℝ) := spin radial (deriv (angle h))
def paths (h : ℝ) := swirl radial (angle h)

theorem radial_regular : ContDiff ℝ (⊤ : ℕ∞) radial :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem radial_four : radial 4 = 1 := by
  norm_num [radial, expNegInvGlue, ← Real.exp_add]

theorem radial_far (x : Space) (hx : 5 < ‖x‖) : radial (q x) = 0 := by
  have h : 5 ≤ q x := by
    by_contra! hl
    apply hx.not_ge
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mpr
    intro i
    rw [Real.norm_eq_abs, abs_le]
    unfold q at hl
    fin_cases i <;> norm_num <;> constructor <;>
      nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1), sq_nonneg (x 2)]
  rw [radial, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h), mul_zero]

theorem angle_regular (h : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (angle h) :=
  contDiff_const.mul Real.smoothTransition.contDiff

theorem driven_local (h : ℝ) : Localized (driven h) := by
  have hd := contDiff_infty_iff_deriv.mp (angle_regular h)
  have stop (t : ℝ) (ht : t ≤ 0 ∨ 1 ≤ t) : deriv (angle h) t = 0 := by
    rcases ht with ht | ht
    · have he : EqOn (angle h) (fun _ => 0) (Iic 0) := by
        intro s hs
        simp [angle, Real.smoothTransition.zero_of_nonpos hs]
      rw [← (hd.1 t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic 0 t ht),
        derivWithin_congr he (he ht)]
      simp
    · have he : EqOn (angle h) (fun _ => Real.pi/2+h) (Ici 1) := by
        intro s hs
        simp [angle, Real.smoothTransition.one_of_one_le hs]
      rw [← (hd.1 t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 t ht),
        derivWithin_congr he (he ht)]
      simp
  refine ⟨spin_smooth _ _ radial_regular hd.2, ?_, ?_, ?_⟩
  · intro t ht x
    ext i
    fin_cases i <;> simp [driven, spin, stop t (.inl ht)]
  · intro t ht x
    ext i
    fin_cases i <;> simp [driven, spin, stop t (.inr ht)]
  · intro t x hx
    ext i
    fin_cases i <;> simp [driven, spin, radial_far x hx]

set_option maxHeartbeats 500000 in
theorem driven_comparison (h : ℝ) : ComparisonClass (driven h) (fun _ _ => 0) := by
  let V := spin radial (fun _ => 1) 0
  have eq : driven h = fun t x => deriv (angle h) t • V x := by
    funext t x i
    fin_cases i <;> simp [driven, V, spin] <;> ring
  rw [eq]
  refine tensor_comparison (deriv (angle h)) (contDiff_infty_iff_deriv.mp (angle_regular h)).2
    V ?_ ?_ ?_
  · have timeSlice : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space => ((0 : ℝ), x)) :=
      contDiff_const.prodMk contDiff_id
    have hs := spin_smooth radial (fun _ => 1) radial_regular contDiff_const
    have hslice := hs.comp timeSlice
    change ContDiff ℝ (⊤ : ℕ∞) (fun x : Space => spin radial (fun _ => 1) 0 x) at hslice
    exact hslice
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : Space) 5)
    intro x hx
    have hf : 5 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    ext i
    fin_cases i <;> simp [V, spin, radial_far x hf]
  · rw [← eq]
    exact driven_local h

theorem detection (M : FiniteMachine) (w : Input M) :
    (∃ t : ℝ, 0 ≤ t ∧ paths (signal M w) t fixedLabel ∈ observer) ↔ Halts M w := by
  rw [← signal_pos_iff M w]
  apply swirl_observer_iff _ _ _ radial_four (signal_nonneg M w) (signal_le_half M w)
  · intro t _
    have hp := add_nonneg (half_pos Real.pi_pos).le (signal_nonneg M w)
    exact ⟨mul_nonneg hp (Real.smoothTransition.nonneg t),
      mul_le_of_le_one_right hp (Real.smoothTransition.le_one t)⟩
  · simp [angle]

theorem driven_flow (h : ℝ) : IsMaterialFlow (driven h) (paths h) :=
  swirl_isMaterialFlow _ _ _ (by simp [angle]) fun t _ =>
    ((contDiff_infty_iff_deriv.mp (angle_regular h)).1 t).hasDerivAt

theorem driven_div (h : ℝ) (t : ℝ) (x : Space) : div (driven h) t x = 0 :=
  spin_div _ _ (contDiff_infty_iff_deriv.mp radial_regular).1 t x

end
end OAI.BalancedTransport
