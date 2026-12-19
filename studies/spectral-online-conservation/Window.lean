prelude
import Bands

namespace Window
open Lean.Grind Circle Bands

def leftArc : Mat Rat := word [0,0,0]
def rightArc : Mat Rat := word [0,-1/2,-9/2]
def traceAt (s : Rat) := tr (loop leftArc rightArc s)

theorem jacobi_example (s : Rat) :
    det (loop leftArc rightArc s) = 1 ∧ traceAt s = 1/4+4*s-s^2 := by
  refine ⟨det_loop (det_word _) (det_word _) s, ?_⟩
  unfold traceAt
  rw [trace_law]
  have h₁ : tr (mul leftArc rightArc) = 1/4 := by decide +kernel
  have h₂ : slope leftArc rightArc = 4 := by decide +kernel
  have h₃ : leftArc.b*rightArc.b = 1 := by decide +kernel
  rw [h₁,h₂,h₃]
  grind

theorem window_factors (R a : Rat) (hr : R ≠ 0) :
    let s := shift 4 R a
    4*(2-traceAt s)*(R^2+a^2)^2 = (R^2-7*a^2)*(7*R^2-a^2) ∧
    4*traceAt s*(R^2+a^2)^2 = (R^2+a^2)^2 + 64*R^2*a^2 := by
  have hs := shift_eq 4 R a hr
  dsimp only
  rw [(jacobi_example _).2]
  have : (1:Rat)/4*4 = 1 := by decide +kernel
  grind

theorem escape_window (R a : Rat) (hr : R ≠ 0) :
    ¬ PSD (traceAt (shift 4 R a)) ↔ R^2 < 7*a^2 ∧ a^2 < 7*R^2 := by
  obtain ⟨hp,hq⟩ := window_factors R a hr
  have hu := OrderedRing.sq_pos hr
  have hv := OrderedRing.sq_nonneg (a:=a)
  have hd := OrderedRing.sq_pos (show R^2+a^2 ≠ 0 by grind)
  have hw := Rat.mul_nonneg (show (0:Rat) ≤ 64*R^2 by grind) hv
  have ht : 0 ≤ 4*traceAt (shift 4 R a)*(R^2+a^2)^2 := by rw [hq]; grind
  rw [OrderedRing.mul_nonneg_iff] at ht
  have he := OrderedRing.mul_nonneg_iff (a:=4*(2-traceAt (shift 4 R a))) (b:=(R^2+a^2)^2)
  rw [hp, OrderedRing.mul_nonneg_iff] at he
  rw [psd_iff]
  grind

theorem stable_ends : PSD (traceAt 0) ∧ PSD (traceAt 4) ∧ ¬ Safe leftArc rightArc 4 := by
  rw [psd_iff, psd_iff]
  unfold Safe Test
  decide +kernel

theorem double_edges :
    Split (traceAt (1/2)) 2 0 2 0 ∧ Split (traceAt (7/2)) 2 0 2 0 := by
  have h₁ : traceAt (1/2) = 2 := by decide +kernel
  have h₂ : traceAt (7/2) = 2 := by decide +kernel
  rw [h₁,h₂]
  have h := elliptic_split (t:=(2:Rat)) (r:=0) (by decide +kernel)
  rw [show -(0:Rat) = 0 by decide +kernel] at h
  exact ⟨h,h⟩

theorem peak_pair :
    Split (traceAt (shift 4 2 2)) 8 0 (1/2) 0 ∧
    ¬ UnitRoot (8:Rat) 0 ∧ ¬ UnitRoot (1/2:Rat) 0 ∧
    (8:Rat)*(1-4/5) = 2*(4/5) ∧ (1/2:Rat)*(1-1/5) = 2*(1/5) := by
  constructor
  · have h := hyperbolic_split (t:=traceAt (shift 4 2 2)) (r:=15/4) (by decide +kernel)
    rw [show traceAt (shift 4 2 2) + 15/4 = 8 by decide +kernel,
        show traceAt (shift 4 2 2) - 15/4 = 1/2 by decide +kernel] at h
    exact h
  · unfold UnitRoot
    decide +kernel

theorem first_integer (n : Int) :
    ¬ PSD (n:Rat) ↔ n ≤ -3 ∨ 3 ≤ n := by
  rw [psd_iff]
  have hl : (-2:Rat) ≤ n ↔ (-2:Int) ≤ n := Rat.intCast_le_intCast
  have hu : (n:Rat) ≤ 2 ↔ n ≤ (2:Int) := Rat.intCast_le_intCast
  rw [hl,hu]
  omega

end Window

#print axioms Window.jacobi_example
#print axioms Window.window_factors
#print axioms Window.escape_window
#print axioms Window.stable_ends
#print axioms Window.double_edges
#print axioms Window.peak_pair
#print axioms Window.first_integer
