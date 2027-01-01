import DazeCounting
import Mathlib
open Real Filter DazeCounting
open scoped Topology
noncomputable section
namespace HilbertBook

def phaseSum (ds : List ℝ) (u : ℝ) := (ds.map (fun d => phase d u)).sum
def speed (ds : List ℝ) (u : ℝ) := (ds.map (fun d => -2*d/(d^2+u^2))).sum

theorem phase_derivative (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) (u : ℝ) :
    HasDerivAt (phaseSum ds) (speed ds u) u ∧ (ds ≠ [] → speed ds u < 0) := by
  induction ds with
  | nil =>
    simp [speed]
    exact hasDerivAt_const _ _
  | cons d ds ih =>
    have hp := hd d List.mem_cons_self
    obtain ⟨h1,h2⟩ := ih fun b hb => hd b (List.mem_cons_of_mem d hb)
    refine ⟨(phase_velocity hp u).add h1, fun _ => ?_⟩
    change -2*d/(d^2+u^2) + speed ds u < 0
    apply add_neg_of_neg_of_nonpos (velocity_negative hp u)
    by_cases h : ds = []
    · simp [h,speed]
    exact (h2 h).le

theorem uniform_turn (ds : List ℝ) (hd : ∀ d ∈ ds, 0 < d) :
    Tendsto (fun T => phaseSum ds T - phaseSum ds (-T)) atTop (𝓝 (-2*π*ds.length)) := by
  induction ds with
  | nil => simp [phaseSum]
  | cons d ds ih =>
    have hp := hd d List.mem_cons_self
    have h := (full_turn hp).comp (tendsto_id.atTop_div_const hp)
    simp only [Function.comp_def, id, div_mul_cancel₀ _ hp.ne'] at h
    have he := h.add (ih fun b hb => hd b (List.mem_cons_of_mem d hb))
    convert he using 2
    · simp [phaseSum]; ring
    · rw [List.length_cons]; push_cast; ring

#print axioms phase_derivative
#print axioms uniform_turn
end HilbertBook
