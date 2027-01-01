import FmmRigidity.Ring

/-!
# The rational numbers without the axiom of choice

Core `Rat` uses `Classical.choice` in Lean 4.37.1, so we build `ℚ` as the quotient of pairs
`(num, den)` with `den > 0` by `a * d' = a' * d`. Only `propext` and `Quot.sound` are used.
We show it is a commutative ring, that the integers embed injectively, and that every element
has the form `a / d`.
-/

set_option linter.unusedSimpArgs false

namespace FmmRigidity

/-- A fraction `num / den` with positive denominator. -/
structure Frac where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Frac

def Rel (x y : Frac) : Prop := x.num * (y.den : Int) = y.num * (x.den : Int)

theorem den_ne_zero (x : Frac) : (x.den : Int) ≠ 0 := by
  intro h
  have : x.den = 0 := Int.ofNat.inj h
  exact Nat.lt_irrefl 0 (this ▸ x.den_pos)

theorem rel_trans {x y z : Frac} (h1 : Rel x y) (h2 : Rel y z) : Rel x z := by
  unfold Rel at *
  apply Int.eq_of_mul_eq_mul_left (den_ne_zero y)
  calc (y.den : Int) * (x.num * z.den) = (x.num * y.den) * z.den := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = (y.num * x.den) * z.den := by rw [h1]
    _ = (y.num * z.den) * x.den := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = (z.num * y.den) * x.den := by rw [h2]
    _ = (y.den : Int) * (z.num * x.den) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

instance setoid : Setoid Frac where
  r := Rel
  iseqv := ⟨fun _ => rfl, fun h => h.symm, rel_trans⟩

def add (x y : Frac) : Frac :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def mul (x y : Frac) : Frac := ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def neg (x : Frac) : Frac := ⟨-x.num, x.den, x.den_pos⟩

end Frac

/-- The rational numbers. -/
def Q : Type := Quotient Frac.setoid

namespace Q

open Frac

/-- The fraction `a / d` (for `d = 0` this is `a / 1`). -/
def mk (a : Int) (d : Nat) : Q :=
  Quotient.mk _ ⟨a, if d = 0 then 1 else d, by
    by_cases h : d = 0
    · simp only [h, ↓reduceIte]; exact Nat.one_pos
    · simp only [h, ↓reduceIte]; exact Nat.pos_of_ne_zero h⟩

def ofFrac (x : Frac) : Q := Quotient.mk _ x

theorem sound {x y : Frac} (h : x.num * (y.den : Int) = y.num * (x.den : Int)) :
    ofFrac x = ofFrac y := Quotient.sound h

theorem exact {x y : Frac} (h : ofFrac x = ofFrac y) :
    x.num * (y.den : Int) = y.num * (x.den : Int) := Quotient.exact h

theorem ind {p : Q → Prop} (h : ∀ x : Frac, p (ofFrac x)) (q : Q) : p q := Quotient.ind h q

/-! ### Operations -/

theorem add_resp (a b c d : Frac) (h1 : Rel a c) (h2 : Rel b d) :
    ofFrac (Frac.add a b) = ofFrac (Frac.add c d) := by
  apply sound
  unfold Rel at h1 h2
  simp only [Frac.add, Int.natCast_mul, Int.add_mul]
  calc a.num * b.den * (c.den * d.den) + b.num * a.den * (c.den * d.den)
      = (a.num * c.den) * (b.den * d.den) + (b.num * d.den) * (a.den * c.den) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = (c.num * a.den) * (b.den * d.den) + (d.num * b.den) * (a.den * c.den) := by rw [h1, h2]
    _ = c.num * d.den * (a.den * b.den) + d.num * c.den * (a.den * b.den) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem mul_resp (a b c d : Frac) (h1 : Rel a c) (h2 : Rel b d) :
    ofFrac (Frac.mul a b) = ofFrac (Frac.mul c d) := by
  apply sound
  unfold Rel at h1 h2
  simp only [Frac.mul, Int.natCast_mul]
  calc a.num * b.num * (c.den * d.den) = (a.num * c.den) * (b.num * d.den) := by
        simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = (c.num * a.den) * (d.num * b.den) := by rw [h1, h2]
    _ = c.num * d.num * (a.den * b.den) := by simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem neg_resp (a c : Frac) (h : Rel a c) : ofFrac (Frac.neg a) = ofFrac (Frac.neg c) := by
  apply sound
  unfold Rel at h
  simp only [Frac.neg, Int.neg_mul, h]

def add : Q → Q → Q :=
  Quotient.lift₂ (fun x y => ofFrac (Frac.add x y)) fun a b c d h1 h2 => add_resp a b c d h1 h2

def mul : Q → Q → Q :=
  Quotient.lift₂ (fun x y => ofFrac (Frac.mul x y)) fun a b c d h1 h2 => mul_resp a b c d h1 h2

def neg : Q → Q := Quotient.lift (fun x => ofFrac (Frac.neg x)) fun a c h => neg_resp a c h

def zero : Q := ofFrac ⟨0, 1, Nat.one_pos⟩
def one : Q := ofFrac ⟨1, 1, Nat.one_pos⟩

theorem add_mk (x y : Frac) : add (ofFrac x) (ofFrac y) = ofFrac (Frac.add x y) := rfl
theorem mul_mk (x y : Frac) : mul (ofFrac x) (ofFrac y) = ofFrac (Frac.mul x y) := rfl
theorem neg_mk (x : Frac) : neg (ofFrac x) = ofFrac (Frac.neg x) := rfl

theorem den_eq (x : Frac) : ((x.den : Nat) : Int) = (x.den : Int) := rfl

instance : CRing Q where
  add := add
  mul := mul
  neg := neg
  zero := zero
  one := one
  add_assoc := by
    intro a b c
    induction a using ind; induction b using ind; induction c using ind
    rename_i x y z
    show add (add (ofFrac x) (ofFrac y)) (ofFrac z) = add (ofFrac x) (add (ofFrac y) (ofFrac z))
    simp only [add_mk]
    apply sound
    simp only [Frac.add, Int.natCast_mul, Int.add_mul, Int.mul_add, Int.add_assoc]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  add_comm := by
    intro a b
    induction a using ind; induction b using ind
    rename_i x y
    show add (ofFrac x) (ofFrac y) = add (ofFrac y) (ofFrac x)
    simp only [add_mk]
    apply sound
    simp only [Frac.add, Int.natCast_mul, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_comm]
  zero_add := by
    intro a
    induction a using ind
    rename_i x
    show add zero (ofFrac x) = ofFrac x
    apply sound
    simp only [Frac.add, Int.natCast_mul, Int.natCast_one, Int.zero_mul, Int.zero_add, Int.mul_one,
      Int.one_mul]
  neg_add := by
    intro a
    induction a using ind
    rename_i x
    show add (neg (ofFrac x)) (ofFrac x) = zero
    apply sound
    simp only [Frac.add, Frac.neg, Int.neg_mul, Int.add_left_neg, Int.zero_mul]
  mul_assoc := by
    intro a b c
    induction a using ind; induction b using ind; induction c using ind
    rename_i x y z
    show mul (mul (ofFrac x) (ofFrac y)) (ofFrac z) = mul (ofFrac x) (mul (ofFrac y) (ofFrac z))
    simp only [mul_mk]
    apply sound
    simp only [Frac.mul, Int.natCast_mul]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  mul_comm := by
    intro a b
    induction a using ind; induction b using ind
    rename_i x y
    show mul (ofFrac x) (ofFrac y) = mul (ofFrac y) (ofFrac x)
    simp only [mul_mk]
    apply sound
    simp only [Frac.mul, Int.natCast_mul]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  one_mul := by
    intro a
    induction a using ind
    rename_i x
    show mul one (ofFrac x) = ofFrac x
    apply sound
    simp only [Frac.mul, Int.natCast_mul, Int.natCast_one, Int.one_mul]
  mul_add := by
    intro a b c
    induction a using ind; induction b using ind; induction c using ind
    rename_i x y z
    show mul (ofFrac x) (add (ofFrac y) (ofFrac z)) =
      add (mul (ofFrac x) (ofFrac y)) (mul (ofFrac x) (ofFrac z))
    simp only [mul_mk, add_mk]
    apply sound
    simp only [Frac.add, Frac.mul, Int.natCast_mul, Int.add_mul, Int.mul_add]
    simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem add_def (a b : Q) : a + b = add a b := rfl
theorem mul_def (a b : Q) : a * b = mul a b := rfl
theorem neg_def (a : Q) : -a = neg a := rfl
theorem zero_eq : (0 : Q) = ofFrac ⟨0, 1, Nat.one_pos⟩ := rfl
theorem one_eq : (1 : Q) = ofFrac ⟨1, 1, Nat.one_pos⟩ := rfl

/-! ### The integers inside `Q` -/

/-- The embedding of the integers. -/
def ofInt (z : Int) : Q := ofFrac ⟨z, 1, Nat.one_pos⟩

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply sound; simp only [Frac.add, Int.natCast_mul, Int.natCast_one, Int.mul_one]

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply sound; simp only [Frac.mul, Int.natCast_mul, Int.natCast_one, Int.mul_one]

theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := rfl

theorem ofInt_zero : ofInt 0 = 0 := rfl
theorem ofInt_one : ofInt 1 = 1 := rfl

theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := by
  have := exact h
  simp only [Int.natCast_one, Int.mul_one] at this
  exact this

/-- `q` is an integer. -/
def IsInt (q : Q) : Prop := ∃ z : Int, q = ofInt z

/-- The integers form a subring of `Q`. -/
def intSub : SubSemiring Q where
  mem := IsInt
  zero_mem := ⟨0, rfl⟩
  add_mem := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, ofInt_add]⟩
  mul_mem := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by rw [ha, hb, ofInt_mul]⟩

theorem isInt_neg {q : Q} (h : IsInt q) : IsInt (-q) :=
  let ⟨a, ha⟩ := h; ⟨-a, by rw [ha, ofInt_neg]⟩

theorem isInt_ofInt (z : Int) : IsInt (ofInt z) := ⟨z, rfl⟩

/-- The inverse of a positive integer. -/
def inv (d : Nat) : Q := ofFrac ⟨1, d + 1, Nat.succ_pos d⟩

theorem ofInt_mul_inv (d : Nat) : ofInt ((d + 1 : Nat) : Int) * inv d = 1 := by
  apply sound
  simp only [Frac.mul, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]

/-- If `k * q` is an odd integer for an even `k`, then `q` is not an integer. -/
theorem not_isInt_of_mul {k a : Int} {q : Q} (hk : k % 2 = 0) (ha : a % 2 = 1)
    (h : ofInt k * q = ofInt a) : ¬ IsInt q := by
  intro ⟨z, hz⟩
  rw [hz, ← ofInt_mul] at h
  have e := ofInt_inj h
  have : (k * z) % 2 = 0 := by
    rw [Int.mul_emod, hk, Int.zero_mul]; rfl
  rw [e, ha] at this
  exact absurd this (by decide)

/-- If `k * q = a` with `m ∣ k` and `m ∤ a`, then `q` is not an integer. -/
theorem not_isInt_of_mul_mod {m k a : Int} {q : Q} (hk : k % m = 0) (ha : a % m ≠ 0)
    (h : ofInt k * q = ofInt a) : ¬ IsInt q := by
  intro ⟨z, hz⟩
  rw [hz, ← ofInt_mul] at h
  have e := ofInt_inj h
  apply ha
  rw [← e, Int.mul_emod, hk, Int.zero_mul, Int.zero_emod]

theorem zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  have := ofInt_inj h
  exact absurd this (by decide)

end Q

end FmmRigidity
