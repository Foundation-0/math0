import OQP6.Matrix

/-!
# Computable coefficient rings `ℤ[i]` and `ℤ[ζ₅]` and their evaluation in `F`
-/

set_option linter.unusedSectionVars false

namespace OQP6
open Lean.Grind PDStarRing
attribute [local instance] Semiring.natCast Ring.intCast

universe u

/-- Numerals of a ring presented by `0`, `1`, `+`. -/
def natOf {R : Type u} [Add R] (z o : R) : Nat → R
  | 0 => z
  | n + 1 => natOf z o n + o

/-- Build a `Lean.Grind.CommRing` from the usual minimal axioms. -/
@[reducible] def mkCommRing (R : Type u) [Add R] [Mul R] [Neg R] (z o : R)
    (add_zero : ∀ a : R, a + z = a) (add_comm : ∀ a b : R, a + b = b + a)
    (add_assoc : ∀ a b c : R, a + b + c = a + (b + c))
    (mul_assoc : ∀ a b c : R, a * b * c = a * (b * c))
    (mul_comm : ∀ a b : R, a * b = b * a) (mul_one : ∀ a : R, a * o = a)
    (left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c)
    (neg_add : ∀ a : R, -a + a = z) : CommRing R :=
  have mul_zero : ∀ a : R, a * z = z := by
    intro a
    have h : a * z + a * z = a * z := by rw [← left_distrib, add_zero]
    have h2 : -(a * z) + (a * z + a * z) = -(a * z) + a * z := by rw [h]
    rw [← add_assoc, neg_add, add_comm, add_zero] at h2
    exact h2
  have neg_unique : ∀ a b : R, a + b = z → a = -b := by
    intro a b h
    have : a + b + -b = z + -b := by rw [h]
    rw [add_assoc, add_comm b, neg_add, add_zero, add_comm, add_zero] at this
    exact this
  have neg_neg : ∀ a : R, - -a = a := fun a =>
    (neg_unique a (-a) (by rw [add_comm, neg_add])).symm
  have neg_mul : ∀ a b : R, -a * b = -(a * b) := by
    intro a b
    apply neg_unique
    rw [mul_comm (-a), mul_comm a, ← left_distrib, neg_add, mul_zero]
  have neg_z : -z = z := (neg_unique z z (add_zero z)).symm
  let ic : Int → R := fun i => match i with
    | Int.ofNat n => natOf z o n
    | Int.negSucc n => -(natOf z o (n + 1))
  have ic_neg : ∀ i, ic (-i) = -(ic i) := by
    intro i
    match i with
    | Int.ofNat 0 => exact neg_z.symm
    | Int.ofNat (n + 1) => rfl
    | Int.negSucc n => exact (neg_neg _).symm
  { natCast := ⟨natOf z o⟩
    ofNat := fun n => ⟨natOf z o n⟩
    nsmul := ⟨fun n a => natOf z o n * a⟩
    npow := ⟨fun a n => Nat.rec o (fun _ r => r * a) n⟩
    sub := fun a b => a + -b
    intCast := ⟨ic⟩
    zsmul := ⟨fun i a => ic i * a⟩
    add_zero := add_zero
    add_comm := add_comm
    add_assoc := add_assoc
    mul_assoc := mul_assoc
    mul_comm := mul_comm
    mul_one := fun a => by
      show a * (z + o) = a
      rw [add_comm, add_zero, mul_one]
    left_distrib := left_distrib
    one_mul := fun a => by
      show (z + o) * a = a
      rw [mul_comm, add_comm, add_zero, mul_one]
    right_distrib := fun a b c => by rw [mul_comm, left_distrib, mul_comm c, mul_comm c]
    zero_mul := fun a => by rw [mul_comm]; exact mul_zero a
    mul_zero := mul_zero
    pow_zero := fun a => by show o = z + o; rw [add_comm, add_zero]
    pow_succ := fun a n => rfl
    neg_add_cancel := neg_add
    sub_eq_add_neg := fun a b => rfl
    ofNat_succ := fun n => by show natOf z o n + o = natOf z o n + (z + o); rw [add_comm z, add_zero]
    neg_zsmul := fun i a => by show ic (-i) * a = -(ic i * a); rw [ic_neg, neg_mul]
    intCast_neg := ic_neg }

/-- `ℤ[i]`. -/
@[ext] structure Z4 where
  a : Int
  b : Int
deriving DecidableEq

namespace Z4
instance : Add Z4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg Z4 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul Z4 := ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
theorem add_def (x y : Z4) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
theorem neg_def (x : Z4) : -x = ⟨-x.a, -x.b⟩ := rfl
theorem mul_def (x y : Z4) : x * y = ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a⟩ := rfl

instance : CommRing Z4 := mkCommRing Z4 ⟨0, 0⟩ ⟨1, 0⟩
  (by intro a; ext <;> simp only [add_def] <;> grind)
  (by intro a b; ext <;> simp only [add_def] <;> grind)
  (by intro a b c; ext <;> simp only [add_def] <;> grind)
  (by intro a b c; ext <;> simp only [mul_def] <;> grind)
  (by intro a b; ext <;> simp only [mul_def] <;> grind)
  (by intro a; ext <;> simp only [mul_def] <;> grind)
  (by intro a b c; ext <;> simp only [mul_def, add_def] <;> grind)
  (by intro a; ext <;> simp only [neg_def, add_def] <;> grind)

/-- Complex conjugation. -/
def cj (x : Z4) : Z4 := ⟨x.a, -x.b⟩
end Z4

/-- `ℤ[ζ₅]` on the basis `1, ζ, ζ², ζ³`. -/
@[ext] structure Z5 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

namespace Z5
instance : Add Z5 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg Z5 := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Mul Z5 := ⟨fun x y =>
  ⟨x.a * y.a + x.c * y.d + x.d * y.c - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.b + x.b * y.a + x.d * y.d - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.c + x.b * y.b + x.c * y.a - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a - (x.b * y.d + x.c * y.c + x.d * y.b)⟩⟩
theorem add_def (x y : Z5) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := rfl
theorem neg_def (x : Z5) : -x = ⟨-x.a, -x.b, -x.c, -x.d⟩ := rfl
theorem mul_def (x y : Z5) : x * y =
  ⟨x.a * y.a + x.c * y.d + x.d * y.c - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.b + x.b * y.a + x.d * y.d - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.c + x.b * y.b + x.c * y.a - (x.b * y.d + x.c * y.c + x.d * y.b),
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a - (x.b * y.d + x.c * y.c + x.d * y.b)⟩ := rfl

instance : CommRing Z5 := mkCommRing Z5 ⟨0, 0, 0, 0⟩ ⟨1, 0, 0, 0⟩
  (by intro a; ext <;> simp only [add_def] <;> grind)
  (by intro a b; ext <;> simp only [add_def] <;> grind)
  (by intro a b c; ext <;> simp only [add_def] <;> grind)
  (by intro a b c; ext <;> simp only [mul_def] <;> grind)
  (by intro a b; ext <;> simp only [mul_def] <;> grind)
  (by intro a; ext <;> simp only [mul_def] <;> grind)
  (by intro a b c; ext <;> simp only [mul_def, add_def] <;> grind)
  (by intro a; ext <;> simp only [neg_def, add_def] <;> grind)

/-- Complex conjugation `ζ ↦ ζ⁴ = -1-ζ-ζ²-ζ³`. -/
def cj (x : Z5) : Z5 := ⟨x.a - x.b, -x.b, x.d - x.b, x.c - x.b⟩
end Z5

/-- A ring homomorphism into `F` compatible with conjugation. -/
structure Ev (R : Type) [CommRing R] (F : Type u) [PDStarRing F] where
  ev : R → F
  cj : R → R
  map_zero : ev 0 = 0
  map_one : ev 1 = 1
  map_add : ∀ x y, ev (x + y) = ev x + ev y
  map_mul : ∀ x y, ev (x * y) = ev x * ev y
  map_cj : ∀ x, ev (cj x) = conj (ev x)

theorem conj_intCast {F : Type u} [PDStarRing F] (n : Int) : conj ((n : Int) : F) = (n : F) := by
  have key : ∀ m : Nat, conj (((m : Nat) : Int) : F) = (((m : Nat) : Int) : F) := by
    intro m
    rw [Ring.intCast_natCast, conj_natCast]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact key m
  · rw [Ring.intCast_neg, conj_neg, key]

/-- Evaluation `ℤ[i] → F` at a square root `i` of `-1` with `i * conj i = 1`. -/
def evZ4 {F : Type u} [PDStarRing F] (i : F) (h : i * i = -1) (hc : i * conj i = 1) :
    Ev Z4 F where
  ev x := (x.a : F) + (x.b : F) * i
  cj := Z4.cj
  map_zero := by
    show ((0 : Int) : F) + ((0 : Int) : F) * i = 0
    rw [Ring.intCast_zero]; grind
  map_one := by
    show ((0 + 1 : Int) : F) + ((0 + 0 : Int) : F) * i = 1
    simp only [Ring.intCast_add, Ring.intCast_zero, Ring.intCast_one]; grind
  map_add x y := by
    simp only [Z4.add_def, Ring.intCast_add]; grind
  map_mul x y := by
    simp only [Z4.mul_def, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_sub]; grind
  map_cj x := by
    have e : conj i = -i := by grind
    simp only [Z4.cj, conj_add, conj_mul, conj_intCast, Ring.intCast_neg, e]; grind

/-- Evaluation `ℤ[ζ₅] → F` at a primitive fifth root of unity. -/
def evZ5 {F : Type u} [PDStarRing F] (z : F) (h : 1 + z + z * z + z * z * z + z * z * z * z = 0)
    (hc : z * conj z = 1) : Ev Z5 F where
  ev x := (x.a : F) + (x.b : F) * z + (x.c : F) * (z * z) + (x.d : F) * (z * z * z)
  cj := Z5.cj
  map_zero := by
    show ((0 : Int) : F) + ((0 : Int) : F) * z + ((0 : Int) : F) * (z * z) +
      ((0 : Int) : F) * (z * z * z) = 0
    rw [Ring.intCast_zero]; grind
  map_one := by
    show ((0 + 1 : Int) : F) + ((0 + 0 : Int) : F) * z + ((0 + 0 : Int) : F) * (z * z) +
      ((0 + 0 : Int) : F) * (z * z * z) = 1
    simp only [Ring.intCast_add, Ring.intCast_zero, Ring.intCast_one]; grind
  map_add x y := by
    simp only [Z5.add_def, Ring.intCast_add]; grind
  map_mul x y := by
    simp only [Z5.mul_def, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_sub]; grind
  map_cj x := by
    have e : conj z = -1 - z - z * z - z * z * z := by grind
    have e2 : conj z * conj z = z * z * z := by grind
    have e3 : conj z * conj z * conj z = z * z := by grind
    simp only [Z5.cj, conj_add, conj_mul, conj_intCast, Ring.intCast_neg, Ring.intCast_sub, e3]
    rw [e2, e]; grind

end OQP6
