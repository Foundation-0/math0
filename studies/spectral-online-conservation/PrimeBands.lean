prelude
import Bands
import Flow
import Helicoid

namespace PrimeBands
open Lean.Grind Std Circle Bands Census Flow Helicoid

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]

/-- Cayley phase (p+i)/(p-i). -/
def phase (p : F) : C F := ((p^2-1)/(p^2+1),2*p/(p^2+1))

def turn (z : C F) : Mat F := ⟨z.1,-z.2,z.2,z.1⟩

theorem phase_eq (p : F) :
    (phase p).1*(p^2+1) = p^2-1 ∧ (phase p).2*(p^2+1) = 2*p := by
  have := OrderedRing.sq_nonneg (a:=p)
  have hd : p^2+1 ≠ 0 := by grind
  exact ⟨Field.div_mul_cancel hd,Field.div_mul_cancel hd⟩

theorem phase_unit (p : F) : norm (phase p) = 1 := by
  obtain ⟨hx,hy⟩ := phase_eq p
  have := OrderedRing.sq_nonneg (a:=p)
  have hp := OrderedRing.sq_pos (show p^2+1 ≠ 0 by grind)
  have hz := zero_product (show (norm (phase p)-1)*(p^2+1)^2 = 0 by unfold norm; grind)
  rcases hz with h|h
  · grind
  rw [h] at hp
  grind

theorem closed_turns (p q s : F) :
    det (loop (turn (phase p)) (turn (phase q)) s) = 1 := by
  have aux : ∀ t : F, det (turn (phase t)) = 1 := by
    intro t
    have := phase_unit t
    simp only [det,turn,norm] at *
    grind
  exact det_loop (aux p) (aux q) s

def readout (p q s : F) := tr (loop (turn (phase p)) (turn (phase q)) s)

theorem trace_gaps (p q s : F) :
    let D := (p^2+1)*(q^2+1)
    (2+readout p q s)*D = 4*((p*q-1)^2-p*q*s^2) ∧
    (2-readout p q s)*D = 4*((p+q)^2+p*q*s^2) := by
  obtain ⟨hx,hy⟩ := phase_eq p
  obtain ⟨hu,hv⟩ := phase_eq q
  have h₁ : (phase p).1*(phase q).1*((p^2+1)*(q^2+1)) = (p^2-1)*(q^2-1) := by
    rw [← hx,← hu]
    grind
  have h₂ : (phase p).2*(phase q).2*((p^2+1)*(q^2+1)) = 2*p*(2*q) := by
    rw [← hy,← hv]
    grind
  unfold readout
  rw [trace_law]
  simp only [tr, mul, slope, turn]
  grind

def Fits (r s : F) : Prop := r*s^2 ≤ (r-1)^2

theorem pair_test (p q s : F) (h : 1 ≤ p*q) :
    PSD (readout p q s) ↔ Fits (p*q) s := by
  have hd := OrderedRing.mul_pos
    (show 0 < p^2+1 by have := OrderedRing.sq_nonneg (a:=p); grind)
    (show 0 < q^2+1 by have := OrderedRing.sq_nonneg (a:=q); grind)
  have he := OrderedRing.mul_nonneg (show 0 ≤ p*q by grind) (OrderedRing.sq_nonneg (a:=s))
  have := OrderedRing.sq_nonneg (a:=p+q)
  obtain ⟨h₁,h₂⟩ := trace_gaps p q s
  have hlo := OrderedRing.mul_nonneg_iff (a:=2+readout p q s) (b:=(p^2+1)*(q^2+1))
  have hhi := OrderedRing.mul_nonneg_iff (a:=2-readout p q s) (b:=(p^2+1)*(q^2+1))
  rw [h₁] at hlo
  rw [h₂] at hhi
  rw [psd_iff]
  unfold Fits
  grind

theorem monotone {x y s : F} (hx : 1 ≤ x) (hy : x ≤ y) (hf : Fits x s) : Fits y s := by
  have hxy : 0 ≤ x*y-1 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ y-1 by grind)
    have : x*(y-1) = x*y-x := by grind
    grind
  have h := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind) hxy
  have id : (y-x)*(x*y-1) = x*(y-1)^2 - y*(x-1)^2 := by grind
  rw [id] at h
  have hi := OrderedRing.mul_le_mul_of_nonneg_left hf (show 0 ≤ y by grind)
  rw [show y*(x*s^2) = x*(y*s^2) by grind] at hi
  have hn : 0 ≤ x*((y-1)^2-y*s^2) := by
    rw [show x*((y-1)^2-y*s^2) = x*(y-1)^2 - x*(y*s^2) by grind]
    grind
  rw [OrderedRing.mul_nonneg_iff] at hn
  unfold Fits
  grind

theorem bottleneck (pairs : List (F × F)) (p q s : F)
    (mem : (p,q) ∈ pairs) (hp : 1 ≤ p*q) (least : ∀ w ∈ pairs, p*q ≤ w.1*w.2) :
    (∀ w ∈ pairs, PSD (readout w.1 w.2 s)) ↔ Fits (p*q) s := by
  constructor
  · intro h
    exact (pair_test p q s hp).mp (h (p,q) mem)
  · intro h w hw
    have := least w hw
    exact (pair_test w.1 w.2 s (Std.le_trans hp this)).mpr (monotone hp this h)

/-- For rotations of the same orientation the limiting endpoint suffices.
This conclusion fails for general Jacobi arcs. -/
theorem all_turns (rad : HasRadicals F) (p q k R : F) (h : 1 ≤ p*q) (hr : R ≠ 0) :
    (∀ a x y, Root (readout p q (shift k R a)) x y → UnitRoot x y) ↔ Fits (p*q) k := by
  constructor
  · intro ha
    have hs := (every_pitch rad (turn (phase p)) (turn (phase q)) k R hr).mp ha
    have hd := (all_shears _ _ k (fun u v hn => ⟨k*v/(u+v),Field.div_mul_cancel hn⟩)).mpr hs
    exact (pair_test p q k h).mp (hd 0 1 k (by grind) (by grind) (by grind) (by grind))
  · intro hk a
    apply (all_roots rad _).mpr
    apply (pair_test _ _ _ h).mpr
    have hu := OrderedRing.sq_pos hr
    have hv := OrderedRing.sq_nonneg (a:=a)
    have hs := shift_eq k R a hr
    have hn := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=k))
      (OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=R)) (show 0 ≤ R^2+2*a^2 by grind))
    have he : (k^2-(shift k R a)^2)*(R^2+a^2)^2 = k^2*(R^2*(R^2+2*a^2)) := by grind
    rw [← he,OrderedRing.mul_nonneg_iff] at hn
    have := OrderedRing.sq_pos (show R^2+a^2 ≠ 0 by grind)
    have hh := OrderedRing.mul_le_mul_of_nonneg_left
      (show (shift k R a)^2 ≤ k^2 by grind) (show 0 ≤ p*q by grind)
    unfold Fits at *
    grind

/-- Sample m = p at the label of each cell. A rotation acts in the
orthonormal frame at the actual pitch. -/
def sample (R ρ y a : Rat) (p : Nat) : C Rat :=
  (fib (p+1),frame R ρ y a (fib (p+1)) (velocity R ρ y (fib (p+1)) (fib p)))

def total (f : Nat → Rat) : List (Cell Rat) → Rat
  | [] => 0
  | c::cs => (1-c.r^2)*f c.p + total f cs

def correction (R ρ y a : Rat) (p : Nat) : Rat :=
  let b := tilt R ρ y * fib (p+1)
  2*fib p*b*(R^2+a^2) + a^2*b^2

theorem weighted_limit (R ρ y : Rat) (hρ : ρ ≠ 0) (cs : List (Cell Rat)) (n : Nat) :
    mass (sample R ρ y 0) n cs = total (fun p => fib (2*p+1)) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [mass, total, norm_times, norm_orbit c.unit, ih]
    have he : norm (sample R ρ y 0 c.p) = fib (2*c.p+1) := pascal_limit R ρ y hρ c.p
    rw [he]
    grind

theorem weighted_defect (R ρ y a : Rat) (hr : R ≠ 0) (hρ : ρ ≠ 0)
    (cs : List (Cell Rat)) (n : Nat) :
    (mass (sample R ρ y a) n cs - total (fun p => fib (2*p+1)) cs)*(R^2+a^2)^2 =
      a^2 * total (correction R ρ y a) cs := by
  induction cs with
  | nil => simp only [mass, total]; grind
  | cons c cs ih =>
    rw [mass,total,total,norm_times,norm_orbit c.unit]
    have hw : (norm (sample R ρ y a c.p) - fib (2*c.p+1))*(R^2+a^2)^2 =
        a^2 * correction R ρ y a c.p := pascal_warp R ρ y a hr hρ c.p
    grind

/-- A rational example with Euler radius 1/2. -/
def two : Cell Rat where
  p := 2
  prime := by
    refine ⟨by decide,?_⟩
    intro d hd
    have := Nat.le_of_dvd (show 0 < 2 by decide) hd
    by_cases he : d = 0
    · subst d
      exact False.elim ((show ¬ (0:Nat) ∣ 2 by decide) hd)
    omega
  j := 2
  exponent := by decide
  r := 1/2
  weight := by decide +kernel
  small := by decide +kernel
  z := phase 2
  unit := phase_unit 2

theorem strict_step :
    norm (euler 0 [two]) < norm (euler 1 [two]) := by
  obtain ⟨_,hl,he⟩ := rigidity [two] 1
  have hn : orbit two.z 1 ≠ (1,0) := by decide +kernel
  have h : norm (euler 1 [two]) ≠ norm (euler 0 [two]) := by
    intro h
    exact hn (he.mp h two (by simp))
  exact Rat.lt_of_le_of_ne hl (Ne.symm h)

end PrimeBands

#print axioms PrimeBands.phase_eq
#print axioms PrimeBands.phase_unit
#print axioms PrimeBands.closed_turns
#print axioms PrimeBands.trace_gaps
#print axioms PrimeBands.pair_test
#print axioms PrimeBands.monotone
#print axioms PrimeBands.bottleneck
#print axioms PrimeBands.all_turns
#print axioms PrimeBands.weighted_limit
#print axioms PrimeBands.weighted_defect
#print axioms PrimeBands.strict_step
