prelude
import Helicoid
import Window
import Radical

namespace Aperture
open Bands Helicoid Window Circle

/-- Change the aspect ratio in both arcs. -/
def scale (r : Rat) (m : Mat Rat) : Mat Rat :=
  ⟨m.a,r*m.b,m.c/r,m.d⟩

theorem preserve (r : Rat) (hr : r ≠ 0) (m : Mat Rat) :
    det (scale r m) = det m := by
  have : m.c/r*r = m.c := Rat.div_mul_cancel hr
  simp only [det,scale]
  grind

theorem rescale (r s : Rat) (hr : r ≠ 0) (m n : Mat Rat) :
    tr (loop (scale r m) (scale r n) s) = tr (loop m n (r*s)) := by
  have : m.c/r*r = m.c := Rat.div_mul_cancel hr
  have : n.c/r*r = n.c := Rat.div_mul_cancel hr
  rw [trace_law,trace_law]
  simp only [tr,mul,slope,scale]
  grind

/-- No positive bound on tilt alone protects all unimodular arcs. -/
theorem arbitrary_tilt (k : Rat) (hk : k ≠ 0) :
    ∃ m n : Mat Rat, det m = 1 ∧ det n = 1 ∧ ∀ R a : Rat, R ≠ 0 →
      tr (loop m n (shift k R a)) = traceAt (shift 4 R a) := by
  have h : 4/k*k = 4 := Rat.div_mul_cancel hk
  have hr : 4/k ≠ 0 := by
    intro he
    rw [he] at h
    grind
  refine ⟨scale (4/k) leftArc, scale (4/k) rightArc, ?_, ?_, ?_⟩
  · rw [preserve _ hr]; exact det_word _
  · rw [preserve _ hr]; exact det_word _
  intro R a _
  rw [rescale _ _ hr]
  have hs : 4/k*shift k R a = shift 4 R a := by
    simp only [shift,Rat.div_def] at *
    grind
  rw [hs]
  rfl

def first : Mat Rat := word [4,1/4,4,0]
def second : Mat Rat := word [6,-1/2,-21/8]

theorem seven_sites :
    first = scale 4 leftArc ∧ second = scale 4 rightArc := by
  have ext : ∀ m n : Mat Rat, m.a = n.a → m.b = n.b → m.c = n.c → m.d = n.d → m = n := by
    intro m n
    cases m
    cases n
    simp only [Mat.mk.injEq]
    grind
  constructor <;> apply ext <;> decide +kernel

def reading (a : Rat) := tr (loop first second (shift (tilt 4 2 2) 4 a))

theorem in_chart (a : Rat) :
    reading a = traceAt (shift 4 4 a) ∧
    ((∃ z, Radical.value (reading a) z = (0,0) ∧ ¬ Radical.On (reading a) z) ↔
      16 < 7*a^2 ∧ a^2 < 112) := by
  have hr : (4:Rat) ≠ 0 := by decide
  have he : reading a = traceAt (shift 4 4 a) := by
    unfold reading
    rw [seven_sites.1, seven_sites.2,rescale _ _ hr,show tilt 4 2 2 = 1 by decide +kernel]
    have : 4*shift 1 4 a = shift 4 4 a := by simp only [shift,Rat.div_def]; grind
    rw [this]
    rfl
  refine ⟨he,?_⟩
  have hx := escape_window 4 a hr
  rw [← he,show (4:Rat)^2 = 16 by decide +kernel,show (7:Rat)*16 = 112 by decide +kernel] at hx
  rw [← hx]
  constructor
  · rintro ⟨z,hz,hf⟩ hp
    exact hf ((Radical.unit_test hz).mpr hp)
  · intro hn
    have hz := (Radical.pair (reading a)).1
    exact ⟨_,hz,fun hu => hn ((Radical.unit_test hz).mp hu)⟩

theorem chart_peak :
    frame 4 2 2 4 1 (velocity 4 2 2 1 0) = 1/2 ∧
    Split (reading 4) 8 0 (1/2) 0 := by
  refine ⟨by decide +kernel, ?_⟩
  rw [(in_chart 4).1,show shift 4 4 4 = shift (4:Rat) 2 2 by decide +kernel]
  exact peak_pair.1

end Aperture

#print axioms Aperture.preserve
#print axioms Aperture.rescale
#print axioms Aperture.arbitrary_tilt
#print axioms Aperture.seven_sites
#print axioms Aperture.in_chart
#print axioms Aperture.chart_peak
