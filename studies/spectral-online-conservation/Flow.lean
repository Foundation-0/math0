prelude
import Census

namespace Flow
open Lean.Grind Std Census
attribute [local instance] Semiring.natCast

variable {K : Type} [CommRing K]

def norm (z : C K) := z.1^2 + z.2^2

theorem norm_times (z w : C K) : norm (times z w) = norm z * norm w := by
  simp only [norm,times]
  grind

def orbit (z : C K) : Nat → C K
  | 0 => (1,0)
  | n+1 => times z (orbit z n)

theorem translation (z : C K) (m n : Nat) :
    orbit z (m+n) = times (orbit z m) (orbit z n) := by
  induction n with
  | zero =>
    rw [Nat.add_zero, orbit]
    generalize orbit z m = w
    cases w
    simp only [times,Prod.mk.injEq]
    grind
  | succ n ih =>
    rw [Nat.add_succ, orbit, ih, orbit]
    simp only [times,Prod.mk.injEq]
    grind

theorem norm_orbit {z : C K} (hz : norm z = 1) (n : Nat) : norm (orbit z n) = 1 := by
  induction n with
  | zero => simp only [orbit,norm]; grind
  | succ n ih => rw [orbit,norm_times,hz,ih]; grind

def den (r : K) (z : C K) : C K := (1-r*z.1,-r*z.2)
def num (r : K) (z : C K) : C K := (z.1-r,z.2)

theorem schur (r : K) (z : C K) :
    norm (den r z) - norm (num r z) = (1-r^2)*(1-norm z) := by
  simp only [norm,den,num]
  grind

theorem chord (r : K) {z : C K} (hz : norm z = 1) :
    norm (den r z) = (1-r)^2 + r*norm (sub z (1,0)) := by
  simp only [norm,den,sub] at *
  grind

/-- An arithmetic label and a one-step torus translation. Exponent j = 1
gives the centred radius, j = 2 the rational Euler radius. -/
structure Cell (K : Type) [CommRing K] [LT K] where
  p : Nat
  prime : 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p
  j : Nat
  exponent : 0 < j
  r : K
  weight : (p:K)^j*r^2 = 1
  small : 0 < r ∧ r < 1
  z : C K
  unit : norm z = 1

variable [LT K]

theorem prime_chord (c : Cell K) (n : Nat) :
    (c.p:K)^c.j * norm (den c.r (orbit c.z n)) =
      (c.p:K)^c.j + 1 - 2*(c.p:K)^c.j*c.r*(orbit c.z n).1 := by
  have hu := norm_orbit c.unit n
  have hw := c.weight
  simp only [norm,den] at *
  grind

def mass (f : Nat → C K) (n : Nat) : List (Cell K) → K
  | [] => 0
  | c::cs => (1-c.r^2)*norm (times (orbit c.z n) (f c.p)) + mass f n cs

theorem isometry (f : Nat → C K) (cs : List (Cell K)) (n : Nat) :
    mass f n cs = mass f 0 cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [mass,mass,ih,norm_times,norm_times,norm_orbit c.unit,norm_orbit c.unit]

def euler (n : Nat) : List (Cell K) → C K
  | [] => (1,0)
  | c::cs => times (den c.r (orbit c.z n)) (euler n cs)

def reflected (n : Nat) : List (Cell K) → C K
  | [] => (1,0)
  | c::cs => times (num c.r (orbit c.z n)) (reflected n cs)

theorem lossless (cs : List (Cell K)) (n : Nat) :
    norm (euler n cs) = norm (reflected n cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [euler,reflected,norm_times,norm_times,ih]
    have h := schur c.r (orbit c.z n)
    rw [norm_orbit c.unit] at h
    grind

variable [LE K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem distance (z : C K) : 0 ≤ norm z ∧ (norm z = 0 ↔ z = (0,0)) := by
  obtain ⟨x,y⟩ := z
  simp only [norm,Prod.mk.injEq]
  have := OrderedRing.sq_nonneg (a:=x)
  have := OrderedRing.sq_nonneg (a:=y)
  refine ⟨by grind, ?_⟩
  constructor
  · intro h
    have := Circle.square_fibre (show x^2 = (0:K)^2 by grind)
    have := Circle.square_fibre (show y^2 = (0:K)^2 by grind)
    grind
  · grind

theorem local_minimum (c : Cell K) (n : Nat) :
    let lo := norm (den c.r (orbit c.z 0))
    let val := norm (den c.r (orbit c.z n))
    0 < lo ∧ lo ≤ val ∧ (val = lo ↔ orbit c.z n = (1,0)) := by
  have hr := c.small
  have h₀ : norm (den c.r (orbit c.z 0)) = (1-c.r)^2 := by
    simp only [norm,den,orbit]
    grind
  have hn := chord c.r (norm_orbit c.unit n)
  have hp := OrderedRing.sq_pos (show 1-c.r ≠ 0 by grind)
  have hd := distance (sub (orbit c.z n) (1,0))
  have ht := OrderedRing.mul_nonneg (show 0 ≤ c.r by grind) hd.1
  dsimp only
  rw [h₀,hn]
  refine ⟨hp,by grind,?_⟩
  constructor
  · intro h
    have hz := Circle.zero_product (show c.r*norm (sub (orbit c.z n) (1,0)) = 0 by grind)
    have hs := hd.2.mp (hz.resolve_left (by grind))
    generalize orbit c.z n = w at hs ⊢
    cases w
    simp only [sub,Prod.mk.injEq] at *
    grind
  · intro h
    rw [h]
    simp only [norm,sub]
    grind

theorem strict_product {a b x y : K} (ha : 0 < a) (hb : 0 < b) (hx : a ≤ x) (hy : b ≤ y) :
    0 < a*b ∧ a*b ≤ x*y ∧ (x*y = a*b ↔ x = a ∧ y = b) := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hx (show 0 ≤ b by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hy (show 0 ≤ x by grind)
  refine ⟨OrderedRing.mul_pos ha hb, by grind, ?_⟩
  constructor
  · intro h
    have := Circle.zero_product (show (x-a)*b = 0 by
      have : x*b = a*b := by grind
      grind)
    have := Circle.zero_product (show x*(y-b) = 0 by
      have : x*b = x*y := by grind
      grind)
    grind
  · grind

theorem rigidity (cs : List (Cell K)) (n : Nat) :
    0 < norm (euler 0 cs) ∧ norm (euler 0 cs) ≤ norm (euler n cs) ∧
    (norm (euler n cs) = norm (euler 0 cs) ↔ ∀ c ∈ cs, orbit c.z n = (1,0)) := by
  induction cs with
  | nil =>
    simp only [euler,norm,List.not_mem_nil]
    grind
  | cons c cs ih =>
    obtain ⟨ha,hx,he⟩ := local_minimum c n
    obtain ⟨hb,hy,hf⟩ := ih
    rw [euler,euler,norm_times,norm_times,List.forall_mem_cons,← he,← hf]
    exact strict_product ha hb hx hy

theorem nonvanishing (cs : List (Cell K)) (n : Nat) : euler n cs ≠ (0,0) := by
  obtain ⟨hp,hl,_⟩ := rigidity cs n
  intro h
  have := (distance (euler n cs)).2.mpr h
  grind

end Flow

#print axioms Flow.norm_times
#print axioms Flow.translation
#print axioms Flow.norm_orbit
#print axioms Flow.schur
#print axioms Flow.chord
#print axioms Flow.prime_chord
#print axioms Flow.isometry
#print axioms Flow.lossless
#print axioms Flow.distance
#print axioms Flow.local_minimum
#print axioms Flow.strict_product
#print axioms Flow.rigidity
#print axioms Flow.nonvanishing
