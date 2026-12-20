import Cancellation.Dual

namespace Cancellation.Quadratic
open Simplex

abbrev V (n : Nat) := Vec Rat n
variable {n : Nat}

def zero : V n := fun _ => 0
def add (x y : V n) : V n := fun i => x i + y i
def sub (x y : V n) : V n := fun i => x i - y i
def scale (a : Rat) (x : V n) : V n := fun i => a * x i

def law (q : V n → Rat) := ∀ x y, q (add x y) + q (sub x y) = 2 * (q x + q y)
def polar (q : V n → Rat) (x y : V n) := (q (add x y) - q x - q y) / 2
def additive (f : V n → Rat) := ∀ x y, f (add x y) = f x + f y

/-- Symmetry supplies the corresponding laws in the other variable. -/
structure Represents (q : V n → Rat) (B : V n → V n → Rat) : Prop where
  symm : ∀ x y, B x y = B y x
  addLeft : ∀ y, additive (fun x => B x y)
  scaleLeft : ∀ x y a, B (scale a x) y = a * B x y
  diag : ∀ x, B x x = q x

theorem homogeneous (f : V n → Rat) (hf : additive f) (x : V n) (a : Rat) :
    f (scale a x) = a * f x := by
  have hz : f zero = 0 := by
    have h := hf zero zero
    rw [show add (zero : V n) zero = zero by funext i; unfold add zero; grind] at h
    grind
  have nat (m : Nat) (v : V n) : f (scale m v) = (m : Rat) * f v := by
    induction m with
    | zero =>
      rw [show scale (↑(0 : Nat)) v = zero by funext i; simp [scale, zero], hz]
      simp
    | succ m ih =>
      have he : scale (↑(m+1 : Nat)) v = add (scale m v) v := by
        funext i
        simp only [scale, add, Rat.natCast_add, show (↑(1 : Nat) : Rat) = 1 by rfl]
        grind
      rw [he, hf, ih, Rat.natCast_add, show (↑(1 : Nat) : Rat) = 1 by rfl]
      grind
  have integer (m : Int) : f (scale m x) = (m : Rat) * f x := by
    cases m with
    | ofNat m =>
      change f (scale (↑(↑m : Int) : Rat) x) = (↑(↑m : Int) : Rat) * f x
      rw [Rat.intCast_natCast, nat]
    | negSucc m =>
      have e : Int.negSucc m = -((m+1 : Nat) : Int) := rfl
      rw [e, Rat.intCast_neg, Rat.intCast_natCast]
      have h := hf (scale (-(↑(m+1 : Nat) : Rat)) x) (scale (↑(m+1 : Nat)) x)
      rw [show add (scale (-(↑(m+1 : Nat) : Rat)) x) (scale (↑(m+1 : Nat)) x) = zero by
            funext i; unfold add scale zero; grind, hz, nat] at h
      grind
  have hd : (a.den : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr a.den_pos; grind
  have he := Rat.num_divInt_den a
  rw [Rat.divInt_eq_div, Rat.intCast_natCast] at he
  have hn : (a.den : Rat) * a = a.num := by
    have h : (a.num : Rat) / a.den * a.den = a.num := Rat.div_mul_cancel hd
    rw [he] at h
    grind
  have hv : scale a.den (scale a x) = scale a.num x := by
    funext i
    unfold scale
    rw [← Rat.mul_assoc, hn]
  have h := nat a.den (scale a x)
  rw [hv, integer] at h
  grind

theorem jensen (q : V n → Rat) (h : law q) (x y z : V n) :
    polar q (add x z) y + polar q (sub x z) y = 2 * polar q x y := by
  have h₁ := h (add x y) z
  have h₂ := h x z
  unfold polar
  rw [show add (add x z) y = add (add x y) z by funext i; unfold add; grind,
      show add (sub x z) y = sub (add x y) z by funext i; unfold add sub; grind]
  grind

theorem polarization (q : V n → Rat) (h : law q) : Represents q (polar q) := by
  have hz : q zero = 0 := by
    have e := h zero zero
    rw [show add (zero : V n) zero = zero by funext i; unfold add zero; grind,
        show sub (zero : V n) zero = zero by funext i; unfold sub zero; grind] at e
    grind
  have h₀ (y : V n) : polar q zero y = 0 := by
    unfold polar
    rw [show add zero y = y by funext i; unfold add zero; grind, hz]
    grind
  have ha (y : V n) : additive (fun x => polar q x y) := by
    intro u v
    let x := scale (1/2) (add u v)
    let z := scale (1/2) (sub u v)
    have hl := jensen q h x y z
    have hr := jensen q h x y x
    rw [show add x z = u by funext i; unfold x z scale add sub; grind,
        show sub x z = v by funext i; unfold x z scale sub add; grind] at hl
    rw [show add x x = add u v by funext i; unfold x scale add; grind,
        show sub x x = zero by funext i; unfold sub zero; grind, h₀] at hr
    grind
  refine ⟨?_, ha, fun x y a => homogeneous _ (ha y) x a, ?_⟩
  · intro x y
    unfold polar
    rw [show add x y = add y x by funext i; unfold add; grind]
    grind
  · intro x
    have e := h x x
    rw [show sub x x = zero by funext i; unfold sub zero; grind, hz] at e
    unfold polar
    grind

theorem expand (q : V n → Rat) (B : V n → V n → Rat) (h : Represents q B) (x y : V n) :
    q (add x y) = q x + q y + 2 * B x y := by
  have e (v a b : V n) : B (add a b) v = B a v + B b v := h.addLeft v a b
  rw [← h.diag, e, h.symm x (add x y), h.symm y (add x y), e, e, h.symm y x,
    h.diag, h.diag]
  grind

theorem characterize (q : V n → Rat) :
    law q ↔ ∃ B, Represents q B ∧ ∀ C, Represents q C → C = B := by
  constructor
  · intro h
    refine ⟨_, polarization q h, ?_⟩
    intro C hc
    funext x y
    unfold polar
    rw [expand q C hc]
    grind
  · rintro ⟨B,h,_⟩ x y
    have e : sub x y = add x (scale (-1) y) := by funext i; unfold sub add scale; grind
    have hd : q (scale (-1) y) = q y := by
      rw [← h.diag, h.scaleLeft, h.symm y, h.scaleLeft, h.diag]
      grind
    rw [e, expand q B h, expand q B h, hd, h.symm x (scale (-1) y), h.scaleLeft, h.symm y]
    grind

def variance (w x : V n) := pair w (square x) - pair w x * pair w x

theorem centered (w x : V n) (hw : total w = 1) :
    pair w (fun i => (x i - pair w x)^2) = variance w x := by
  let m := pair w x
  have e : (fun i => w i * (x i - pair w x)^2) =
      fun i => 1*(w i*square x i) + (-m)*(2*(w i*x i) + (-m)*w i) := by
    funext i
    unfold square m
    grind
  unfold variance pair
  change total (fun i => w i * (x i - pair w x)^2) = _
  rw [e, linear, linear, hw]
  unfold m pair
  grind

theorem varianceLaw (w : V n) : law (variance w) := by
  intro x y
  have e : pair w (add x y) = pair w x + pair w y := by
    have h : (fun i => w i * add x y i) = fun i => 1*(w i*x i) + 1*(w i*y i) := by
      funext i; unfold add; grind
    unfold pair
    rw [h, linear]
    grind
  have d : pair w (sub x y) = pair w x - pair w y := by
    have h : (fun i => w i * sub x y i) = fun i => 1*(w i*x i) + (-1)*(w i*y i) := by
      funext i; unfold sub; grind
    unfold pair
    rw [h, linear]
    grind
  have s : pair w (square (add x y)) + pair w (square (sub x y)) =
      2*(pair w (square x) + pair w (square y)) := by
    have h : (fun i => 1*(w i*square (add x y) i) + 1*(w i*square (sub x y) i)) =
        fun i => 2*(w i*square x i) + 2*(w i*square y i) := by
      funext i; unfold square add sub; grind
    have hl := congrArg total h
    rw [linear, linear] at hl
    unfold pair
    grind
  unfold variance
  rw [e,d]
  grind

end Cancellation.Quadratic
