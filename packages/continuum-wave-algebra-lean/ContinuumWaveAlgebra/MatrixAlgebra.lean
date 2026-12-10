/-
SPDX-License-Identifier: Apache-2.0

Pure-Init zero-axiom 2x2 and 3x3 integer matrix & 3D vector algebra,
generic associative Z-algebra interface `AssocIntAlg`, and universal
3x3 determinant multiplicativity `det(M X) = det(M) * det(X)`.

Every theorem depends on literally [] axioms.
-/

import ContinuumWaveAlgebra.ZeroAxiomArith

namespace ContinuumWaveAlgebra

open RingExpr

private def env4 (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | _ => 0

private def env6 (x0 x1 x2 x3 x4 x5 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | _ => 0

private def env8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7 | _ => 0

private def env9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4
  | 5 => x5 | 6 => x6 | 7 => x7 | 8 => x8 | _ => 0

private def env12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5
  | 6 => x6 | 7 => x7 | 8 => x8 | 9 => x9 | 10 => x10 | 11 => x11 | _ => 0

/-! ## Part 1: Generic Associative `Int`-Algebra Interface -/

/-- Constructive associative unital `Int`-algebra (zero axioms). -/
structure AssocIntAlg (M : Type) where
  zero : M
  one : M
  add : M → M → M
  neg : M → M
  smul : Int → M → M
  mul : M → M → M
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (c + d) a = add (smul c a) (smul d a)
  smul_mul_left : ∀ c a b, mul (smul c a) b = smul c (mul a b)
  smul_mul_right : ∀ c a b, mul a (smul c b) = smul c (mul a b)
  smul_smul : ∀ c d a, smul c (smul d a) = smul (c * d) a
  one_smul : ∀ a, smul 1 a = a
  zero_smul : ∀ a, smul 0 a = zero

namespace AssocIntAlg

variable {M : Type} (A : AssocIntAlg M)

def sub (a b : M) : M := A.add a (A.neg b)

def comm (a b : M) : M := A.sub (A.mul a b) (A.mul b a)

theorem zero_add (a : M) : A.add A.zero a = a := by
  rw [A.add_comm, A.add_zero]

theorem neg_add (a : M) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

theorem add_left_cancel {a b c : M} (h : A.add a b = A.add a c) : b = c := by
  have h1 : A.add (A.neg a) (A.add a b) = A.add (A.neg a) (A.add a c) := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h1
  exact h1

theorem neg_eq_neg_one_smul (a : M) : A.neg a = A.smul (-1) a := by
  apply A.add_left_cancel (a := a)
  rw [A.add_neg]
  have h : A.add a (A.smul (-1) a) = A.add (A.smul 1 a) (A.smul (-1) a) := by
    rw [A.one_smul]
  rw [h, ← A.add_smul]
  have h0 : (1 : Int) + (-1) = 0 := rfl
  rw [h0, A.zero_smul]

theorem neg_smul (c : Int) (a : M) : A.neg (A.smul c a) = A.smul (-c) a := by
  rw [A.neg_eq_neg_one_smul, A.smul_smul, ineg_one_mul]

theorem neg_add_dist (a b : M) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  rw [A.neg_eq_neg_one_smul, A.smul_add, ← A.neg_eq_neg_one_smul, ← A.neg_eq_neg_one_smul]

theorem neg_zero : A.neg A.zero = A.zero := by
  apply A.add_left_cancel (a := A.zero)
  rw [A.add_neg, A.add_zero]

theorem mul_zero (a : M) : A.mul a A.zero = A.zero := by
  have h : A.mul a (A.smul 0 a) = A.smul 0 (A.mul a a) := A.smul_mul_right 0 a a
  rw [A.zero_smul, A.zero_smul] at h
  exact h

theorem zero_mul (a : M) : A.mul A.zero a = A.zero := by
  have h : A.mul (A.smul 0 a) a = A.smul 0 (A.mul a a) := A.smul_mul_left 0 a a
  rw [A.zero_smul, A.zero_smul] at h
  exact h

theorem smul_zero (c : Int) : A.smul c A.zero = A.zero := by
  have h : A.smul c (A.smul 0 A.one) = A.smul (c * 0) A.one := A.smul_smul c 0 A.one
  rw [A.zero_smul, imul_zero, A.zero_smul] at h
  exact h

end AssocIntAlg

/-! ## Part 2: Exact 2x2 Integer Matrices `Mat2` -/

structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int

namespace Mat2

theorem ext {A B : Mat2}
    (h00 : A.a00 = B.a00) (h01 : A.a01 = B.a01)
    (h10 : A.a10 = B.a10) (h11 : A.a11 = B.a11) : A = B := by
  cases A; cases B
  cases h00; cases h01; cases h10; cases h11
  rfl

def zero : Mat2 := ⟨0, 0, 0, 0⟩
def one : Mat2 := ⟨1, 0, 0, 1⟩
def diag (d0 d1 : Int) : Mat2 := ⟨d0, 0, 0, d1⟩

def add (A B : Mat2) : Mat2 :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a10 + B.a10, A.a11 + B.a11⟩

def neg (A : Mat2) : Mat2 :=
  ⟨-A.a00, -A.a01, -A.a10, -A.a11⟩

def sub (A B : Mat2) : Mat2 := add A (neg B)

def smul (c : Int) (A : Mat2) : Mat2 :=
  ⟨c * A.a00, c * A.a01, c * A.a10, c * A.a11⟩

def mul (A B : Mat2) : Mat2 :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10, A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10, A.a10 * B.a01 + A.a11 * B.a11⟩

def transpose (A : Mat2) : Mat2 := ⟨A.a00, A.a10, A.a01, A.a11⟩

def det (A : Mat2) : Int := A.a00 * A.a11 - A.a01 * A.a10

def trace (A : Mat2) : Int := A.a00 + A.a11

def comm (A B : Mat2) : Mat2 := sub (mul A B) (mul B A)

private theorem dot2_assoc (a0 a1 b00 b01 b10 b11 c0 c1 : Int) :
    (a0 * b00 + a1 * b10) * c0 + (a0 * b01 + a1 * b11) * c1 =
    a0 * (b00 * c0 + b01 * c1) + a1 * (b10 * c0 + b11 * c1) :=
  ring_eq (env8 a0 a1 b00 b01 b10 b11 c0 c1)
    (.add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 4))) (.var 6))
          (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 5))) (.var 7)))
    (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.mul (.var 3) (.var 7))))
          (.mul (.var 1) (.add (.mul (.var 4) (.var 6)) (.mul (.var 5) (.var 7)))))
    rfl

private theorem dot2_mul_add (a0 a1 b0 b1 c0 c1 : Int) :
    a0 * (b0 + c0) + a1 * (b1 + c1) = (a0 * b0 + a1 * b1) + (a0 * c0 + a1 * c1) :=
  ring_eq (env6 a0 a1 b0 b1 c0 c1)
    (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.mul (.var 1) (.add (.var 3) (.var 5))))
    (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
          (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))))
    rfl

private theorem dot2_add_mul (a0 a1 b0 b1 c0 c1 : Int) :
    (a0 + b0) * c0 + (a1 + b1) * c1 = (a0 * c0 + a1 * c1) + (b0 * c0 + b1 * c1) :=
  ring_eq (env6 a0 a1 b0 b1 c0 c1)
    (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.mul (.add (.var 1) (.var 3)) (.var 5)))
    (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
          (.add (.mul (.var 2) (.var 4)) (.mul (.var 3) (.var 5))))
    rfl

private theorem dot2_smul_left (c a0 a1 b0 b1 : Int) :
    (c * a0) * b0 + (c * a1) * b1 = c * (a0 * b0 + a1 * b1) :=
  ring_eq (env6 c a0 a1 b0 b1 0)
    (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.mul (.var 0) (.var 2)) (.var 4)))
    (.mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4))))
    rfl

private theorem dot2_smul_right (c a0 a1 b0 b1 : Int) :
    a0 * (c * b0) + a1 * (c * b1) = c * (a0 * b0 + a1 * b1) :=
  ring_eq (env6 c a0 a1 b0 b1 0)
    (.add (.mul (.var 1) (.mul (.var 0) (.var 3))) (.mul (.var 2) (.mul (.var 0) (.var 4))))
    (.mul (.var 0) (.add (.mul (.var 1) (.var 3)) (.mul (.var 2) (.var 4))))
    rfl

theorem add_comm (A B : Mat2) : add A B = add B A :=
  ext (iadd_comm _ _) (iadd_comm _ _) (iadd_comm _ _) (iadd_comm _ _)

theorem add_assoc (A B C : Mat2) : add (add A B) C = add A (add B C) :=
  ext (iadd_assoc _ _ _) (iadd_assoc _ _ _) (iadd_assoc _ _ _) (iadd_assoc _ _ _)

theorem add_zero (A : Mat2) : add A zero = A :=
  ext (iadd_zero _) (iadd_zero _) (iadd_zero _) (iadd_zero _)

theorem add_neg (A : Mat2) : add A (neg A) = zero :=
  ext (iadd_neg _) (iadd_neg _) (iadd_neg _) (iadd_neg _)

theorem mul_assoc (A B C : Mat2) : mul (mul A B) C = mul A (mul B C) :=
  ext (dot2_assoc _ _ _ _ _ _ _ _) (dot2_assoc _ _ _ _ _ _ _ _)
      (dot2_assoc _ _ _ _ _ _ _ _) (dot2_assoc _ _ _ _ _ _ _ _)

theorem mul_one (A : Mat2) : mul A one = A := by
  apply ext <;> dsimp only [mul, one]
  · rw [imul_one, imul_zero, iadd_zero]
  · rw [imul_zero, imul_one, izero_add]
  · rw [imul_one, imul_zero, iadd_zero]
  · rw [imul_zero, imul_one, izero_add]

theorem one_mul (A : Mat2) : mul one A = A := by
  apply ext <;> dsimp only [mul, one]
  · rw [ione_mul, izero_mul, iadd_zero]
  · rw [ione_mul, izero_mul, iadd_zero]
  · rw [izero_mul, ione_mul, izero_add]
  · rw [izero_mul, ione_mul, izero_add]

theorem mul_add (A B C : Mat2) : mul A (add B C) = add (mul A B) (mul A C) :=
  ext (dot2_mul_add _ _ _ _ _ _) (dot2_mul_add _ _ _ _ _ _)
      (dot2_mul_add _ _ _ _ _ _) (dot2_mul_add _ _ _ _ _ _)

theorem add_mul (A B C : Mat2) : mul (add A B) C = add (mul A C) (mul B C) :=
  ext (dot2_add_mul _ _ _ _ _ _) (dot2_add_mul _ _ _ _ _ _)
      (dot2_add_mul _ _ _ _ _ _) (dot2_add_mul _ _ _ _ _ _)

theorem smul_add (c : Int) (A B : Mat2) : smul c (add A B) = add (smul c A) (smul c B) :=
  ext (imul_add _ _ _) (imul_add _ _ _) (imul_add _ _ _) (imul_add _ _ _)

theorem add_smul (c d : Int) (A : Mat2) : smul (c + d) A = add (smul c A) (smul d A) :=
  ext (iadd_mul _ _ _) (iadd_mul _ _ _) (iadd_mul _ _ _) (iadd_mul _ _ _)

theorem smul_mul_left (c : Int) (A B : Mat2) : mul (smul c A) B = smul c (mul A B) :=
  ext (dot2_smul_left _ _ _ _ _) (dot2_smul_left _ _ _ _ _)
      (dot2_smul_left _ _ _ _ _) (dot2_smul_left _ _ _ _ _)

theorem smul_mul_right (c : Int) (A B : Mat2) : mul A (smul c B) = smul c (mul A B) :=
  ext (dot2_smul_right _ _ _ _ _) (dot2_smul_right _ _ _ _ _)
      (dot2_smul_right _ _ _ _ _) (dot2_smul_right _ _ _ _ _)

theorem smul_smul (c d : Int) (A : Mat2) : smul c (smul d A) = smul (c * d) A :=
  ext (imul_assoc _ _ _).symm (imul_assoc _ _ _).symm
      (imul_assoc _ _ _).symm (imul_assoc _ _ _).symm

theorem one_smul (A : Mat2) : smul 1 A = A :=
  ext (ione_mul _) (ione_mul _) (ione_mul _) (ione_mul _)

theorem zero_smul (A : Mat2) : smul 0 A = zero :=
  ext (izero_mul _) (izero_mul _) (izero_mul _) (izero_mul _)

/-- Verified `AssocIntAlg` instance for 2x2 integer matrices. -/
def alg : AssocIntAlg Mat2 where
  zero := zero
  one := one
  add := add
  neg := neg
  smul := smul
  mul := mul
  add_comm := add_comm
  add_assoc := add_assoc
  add_zero := add_zero
  add_neg := add_neg
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  mul_add := mul_add
  add_mul := add_mul
  smul_add := smul_add
  add_smul := add_smul
  smul_mul_left := smul_mul_left
  smul_mul_right := smul_mul_right
  smul_smul := smul_smul
  one_smul := one_smul
  zero_smul := zero_smul

end Mat2

/-! ## Part 3: Exact 3D Integer Vectors `Vec3` and 3x3 Integer Matrices `Mat3` -/

structure Vec3 where
  x : Int
  y : Int
  z : Int

namespace Vec3

theorem ext {u v : Vec3} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; cases hx; cases hy; cases hz; rfl

def zero : Vec3 := ⟨0, 0, 0⟩
def add (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def neg (u : Vec3) : Vec3 := ⟨-u.x, -u.y, -u.z⟩
def sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def smul (c : Int) (u : Vec3) : Vec3 := ⟨c * u.x, c * u.y, c * u.z⟩

def dot (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def normSq (u : Vec3) : Int := dot u u
def sqDist (u v : Vec3) : Int := normSq (sub u v)

def cross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Exact 3x3 oriented volume / triple product `det[u, v, w] = u · (v × w)`. -/
def tripleDet (u v w : Vec3) : Int := dot u (cross v w)

theorem dot_comm (u v : Vec3) : dot u v = dot v u := by
  unfold dot
  rw [imul_comm u.x v.x, imul_comm u.y v.y, imul_comm u.z v.z]

theorem normSq_nonneg (u : Vec3) : (0 : Int) ≤ normSq u := by
  unfold normSq dot
  exact iadd_le_add (iadd_le_add (isq_nonneg u.x) (isq_nonneg u.y)) (isq_nonneg u.z)

theorem dot_smul_left (c : Int) (u v : Vec3) : dot (smul c u) v = c * dot u v :=
  ring_eq (env8 c u.x u.y u.z v.x v.y v.z 0)
    (.add (.add (.mul (.mul (.var 0) (.var 1)) (.var 4))
                (.mul (.mul (.var 0) (.var 2)) (.var 5)))
          (.mul (.mul (.var 0) (.var 3)) (.var 6)))
    (.mul (.var 0)
      (.add (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5)))
            (.mul (.var 3) (.var 6))))
    rfl

theorem dot_smul_right (c : Int) (u v : Vec3) : dot u (smul c v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_add_left (u v w : Vec3) : dot (add u v) w = dot u w + dot v w :=
  ring_eq (env9 u.x u.y u.z v.x v.y v.z w.x w.y w.z)
    (.add (.add (.mul (.add (.var 0) (.var 3)) (.var 6))
                (.mul (.add (.var 1) (.var 4)) (.var 7)))
          (.mul (.add (.var 2) (.var 5)) (.var 8)))
    (.add (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))
          (.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 8))))
    rfl

theorem dot_add_right (u v w : Vec3) : dot u (add v w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

theorem dot_sub_left (u v w : Vec3) : dot (sub u v) w = dot u w - dot v w :=
  ring_eq (env9 u.x u.y u.z v.x v.y v.z w.x w.y w.z)
    (.add (.add (.mul (.sub (.var 0) (.var 3)) (.var 6))
                (.mul (.sub (.var 1) (.var 4)) (.var 7)))
          (.mul (.sub (.var 2) (.var 5)) (.var 8)))
    (.sub (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))
          (.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 8))))
    rfl

theorem normSq_smul (c : Int) (u : Vec3) : normSq (smul c u) = (c * c) * normSq u := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right, imul_assoc]

/-! ### Trilinearity and Alternating Laws of `tripleDet` -/

theorem tripleDet_add_1 (u1 u2 v w : Vec3) :
    tripleDet (add u1 u2) v w = tripleDet u1 v w + tripleDet u2 v w :=
  dot_add_left u1 u2 (cross v w)

theorem tripleDet_smul_1 (c : Int) (u v w : Vec3) :
    tripleDet (smul c u) v w = c * tripleDet u v w :=
  dot_smul_left c u (cross v w)

theorem tripleDet_swap_12 (u v w : Vec3) : tripleDet u v w = -tripleDet v u w :=
  ring_eq (env9 u.x u.y u.z v.x v.y v.z w.x w.y w.z)
    (.add (.add (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 7))))
                (.mul (.var 1) (.sub (.mul (.var 5) (.var 6)) (.mul (.var 3) (.var 8)))))
          (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 6)))))
    (.neg (.add (.add (.mul (.var 3) (.sub (.mul (.var 1) (.var 8)) (.mul (.var 2) (.var 7))))
                      (.mul (.var 4) (.sub (.mul (.var 2) (.var 6)) (.mul (.var 0) (.var 8)))))
                (.mul (.var 5) (.sub (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))))
    rfl

theorem tripleDet_swap_23 (u v w : Vec3) : tripleDet u v w = -tripleDet u w v :=
  ring_eq (env9 u.x u.y u.z v.x v.y v.z w.x w.y w.z)
    (.add (.add (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 7))))
                (.mul (.var 1) (.sub (.mul (.var 5) (.var 6)) (.mul (.var 3) (.var 8)))))
          (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 6)))))
    (.neg (.add (.add (.mul (.var 0) (.sub (.mul (.var 7) (.var 5)) (.mul (.var 8) (.var 4))))
                      (.mul (.var 1) (.sub (.mul (.var 8) (.var 3)) (.mul (.var 6) (.var 5)))))
                (.mul (.var 2) (.sub (.mul (.var 6) (.var 4)) (.mul (.var 7) (.var 3))))))
    rfl

theorem tripleDet_swap_13 (u v w : Vec3) : tripleDet u v w = -tripleDet w v u := by
  rw [tripleDet_swap_12 u v w, tripleDet_swap_23 v u w, tripleDet_swap_12 v w u, ineg_neg]

theorem tripleDet_self_12 (u w : Vec3) : tripleDet u u w = 0 :=
  ring_eq (env6 u.x u.y u.z w.x w.y w.z)
    (.add (.add (.mul (.var 0) (.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))))
                (.mul (.var 1) (.sub (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 5)))))
          (.mul (.var 2) (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3)))))
    (.const 0)
    rfl

theorem tripleDet_self_23 (u v : Vec3) : tripleDet u v v = 0 := by
  rw [tripleDet_swap_12, tripleDet_swap_23, tripleDet_self_12]
  rfl

theorem tripleDet_self_13 (u v : Vec3) : tripleDet u v u = 0 := by
  rw [tripleDet_swap_23, tripleDet_self_12]
  rfl

theorem tripleDet_add_2 (u v1 v2 w : Vec3) :
    tripleDet u (add v1 v2) w = tripleDet u v1 w + tripleDet u v2 w := by
  rw [tripleDet_swap_12 u (add v1 v2) w, tripleDet_add_1, ineg_add,
      ← tripleDet_swap_12 u v1 w, ← tripleDet_swap_12 u v2 w]

theorem tripleDet_smul_2 (c : Int) (u v w : Vec3) :
    tripleDet u (smul c v) w = c * tripleDet u v w := by
  rw [tripleDet_swap_12 u (smul c v) w, tripleDet_smul_1, ← imul_neg, ← tripleDet_swap_12 u v w]

theorem tripleDet_add_3 (u v w1 w2 : Vec3) :
    tripleDet u v (add w1 w2) = tripleDet u v w1 + tripleDet u v w2 := by
  rw [tripleDet_swap_13 u v (add w1 w2), tripleDet_add_1, ineg_add,
      ← tripleDet_swap_13 u v w1, ← tripleDet_swap_13 u v w2]

theorem tripleDet_smul_3 (c : Int) (u v w : Vec3) :
    tripleDet u v (smul c w) = c * tripleDet u v w := by
  rw [tripleDet_swap_13 u v (smul c w), tripleDet_smul_1, ← imul_neg, ← tripleDet_swap_13 u v w]

/-- Universal trilinear-alternating expansion of `tripleDet` in any 3-vector basis `(c0, c1, c2)`. -/
theorem tripleDet_lincomb (c0 c1 c2 a b d : Vec3) :
    tripleDet
      (add (add (smul a.x c0) (smul a.y c1)) (smul a.z c2))
      (add (add (smul b.x c0) (smul b.y c1)) (smul b.z c2))
      (add (add (smul d.x c0) (smul d.y c1)) (smul d.z c2)) =
    tripleDet c0 c1 c2 * tripleDet a b d := by
  let lin3 (u v : Vec3) :
      tripleDet u v (add (add (smul d.x c0) (smul d.y c1)) (smul d.z c2)) =
      d.x * tripleDet u v c0 + d.y * tripleDet u v c1 + d.z * tripleDet u v c2 := by
    rw [tripleDet_add_3, tripleDet_add_3, tripleDet_smul_3, tripleDet_smul_3, tripleDet_smul_3]
  let lin23 (u : Vec3) :
      tripleDet u
        (add (add (smul b.x c0) (smul b.y c1)) (smul b.z c2))
        (add (add (smul d.x c0) (smul d.y c1)) (smul d.z c2)) =
      b.x * (d.x * tripleDet u c0 c0 + d.y * tripleDet u c0 c1 + d.z * tripleDet u c0 c2) +
      b.y * (d.x * tripleDet u c1 c0 + d.y * tripleDet u c1 c1 + d.z * tripleDet u c1 c2) +
      b.z * (d.x * tripleDet u c2 c0 + d.y * tripleDet u c2 c1 + d.z * tripleDet u c2 c2) := by
    rw [tripleDet_add_2, tripleDet_add_2, tripleDet_smul_2, tripleDet_smul_2, tripleDet_smul_2,
        lin3, lin3, lin3]
  rw [tripleDet_add_1, tripleDet_add_1, tripleDet_smul_1, tripleDet_smul_1, tripleDet_smul_1,
      lin23, lin23, lin23]
  -- Reduce every repeated-column tripleDet to 0 and every permutation to ±D
  have h021 : tripleDet c0 c2 c1 = -tripleDet c0 c1 c2 := by
    rw [tripleDet_swap_23 c0 c2 c1]
  have h102 : tripleDet c1 c0 c2 = -tripleDet c0 c1 c2 := by
    rw [tripleDet_swap_12 c1 c0 c2]
  have h120 : tripleDet c1 c2 c0 = tripleDet c0 c1 c2 := by
    rw [tripleDet_swap_13 c1 c2 c0, tripleDet_swap_23 c0 c2 c1, ineg_neg]
  have h201 : tripleDet c2 c0 c1 = tripleDet c0 c1 c2 := by
    rw [tripleDet_swap_13 c2 c0 c1, tripleDet_swap_12 c1 c0 c2, ineg_neg]
  have h210 : tripleDet c2 c1 c0 = -tripleDet c0 c1 c2 := by
    rw [tripleDet_swap_13 c2 c1 c0]
  rw [tripleDet_self_12 c0 c0, tripleDet_self_12 c0 c1, tripleDet_self_12 c0 c2,
      tripleDet_self_13 c0 c1, tripleDet_self_23 c0 c1,
      tripleDet_self_13 c0 c2, tripleDet_self_23 c0 c2,
      tripleDet_self_23 c1 c0, tripleDet_self_13 c1 c0,
      tripleDet_self_12 c1 c0, tripleDet_self_12 c1 c1, tripleDet_self_12 c1 c2,
      tripleDet_self_13 c1 c2, tripleDet_self_23 c1 c2,
      tripleDet_self_23 c2 c0, tripleDet_self_13 c2 c0,
      tripleDet_self_23 c2 c1, tripleDet_self_13 c2 c1,
      tripleDet_self_12 c2 c0, tripleDet_self_12 c2 c1, tripleDet_self_12 c2 c2,
      h021, h102, h120, h201, h210]
  -- Now pure 10-variable polynomial identity in (D, a.x..d.z)
  let D := tripleDet c0 c1 c2
  exact ring_eq (env12 D a.x a.y a.z b.x b.y b.z d.x d.y d.z 0 0)
    (.add
      (.add
        (.mul (.var 1)
          (.add
            (.add (.mul (.var 4) (.add (.add (.mul (.var 7) (.const 0)) (.mul (.var 8) (.const 0))) (.mul (.var 9) (.const 0))))
                  (.mul (.var 5) (.add (.add (.mul (.var 7) (.const 0)) (.mul (.var 8) (.const 0))) (.mul (.var 9) (.var 0)))))
            (.mul (.var 6) (.add (.add (.mul (.var 7) (.const 0)) (.mul (.var 8) (.neg (.var 0)))) (.mul (.var 9) (.const 0))))))
        (.mul (.var 2)
          (.add
            (.add (.mul (.var 4) (.add (.add (.mul (.var 7) (.const 0)) (.mul (.var 8) (.const 0))) (.mul (.var 9) (.neg (.var 0)))))
                  (.mul (.var 5) (.add (.add (.mul (.var 7) (.const 0)) (.mul (.var 8) (.const 0))) (.mul (.var 9) (.const 0)))))
            (.mul (.var 6) (.add (.add (.mul (.var 7) (.var 0)) (.mul (.var 8) (.const 0))) (.mul (.var 9) (.const 0)))))))
      (.mul (.var 3)
        (.add
          (.add (.mul (.var 4) (.add (.add (.mul (.var 7) (.const 0)) (.mul (.var 8) (.var 0))) (.mul (.var 9) (.const 0))))
                (.mul (.var 5) (.add (.add (.mul (.var 7) (.neg (.var 0))) (.mul (.var 8) (.const 0))) (.mul (.var 9) (.const 0)))))
          (.mul (.var 6) (.add (.add (.mul (.var 7) (.const 0)) (.mul (.var 8) (.const 0))) (.mul (.var 9) (.const 0)))))))
    (.mul (.var 0)
      (.add (.add (.mul (.var 1) (.sub (.mul (.var 5) (.var 9)) (.mul (.var 6) (.var 8))))
                  (.mul (.var 2) (.sub (.mul (.var 6) (.var 7)) (.mul (.var 4) (.var 9)))))
            (.mul (.var 3) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 7))))))
    rfl

end Vec3

structure Mat3 where
  m00 : Int
  m01 : Int
  m02 : Int
  m10 : Int
  m11 : Int
  m12 : Int
  m20 : Int
  m21 : Int
  m22 : Int

namespace Mat3

theorem ext {A B : Mat3}
    (h00 : A.m00 = B.m00) (h01 : A.m01 = B.m01) (h02 : A.m02 = B.m02)
    (h10 : A.m10 = B.m10) (h11 : A.m11 = B.m11) (h12 : A.m12 = B.m12)
    (h20 : A.m20 = B.m20) (h21 : A.m21 = B.m21) (h22 : A.m22 = B.m22) : A = B := by
  cases A; cases B
  cases h00; cases h01; cases h02
  cases h10; cases h11; cases h12
  cases h20; cases h21; cases h22
  rfl

def zero : Mat3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def one : Mat3 := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩
def diag (d0 d1 d2 : Int) : Mat3 := ⟨d0, 0, 0, 0, d1, 0, 0, 0, d2⟩

def col0 (M : Mat3) : Vec3 := ⟨M.m00, M.m10, M.m20⟩
def col1 (M : Mat3) : Vec3 := ⟨M.m01, M.m11, M.m21⟩
def col2 (M : Mat3) : Vec3 := ⟨M.m02, M.m12, M.m22⟩

def ofCols (c0 c1 c2 : Vec3) : Mat3 :=
  ⟨c0.x, c1.x, c2.x, c0.y, c1.y, c2.y, c0.z, c1.z, c2.z⟩

def outer (u v : Vec3) : Mat3 :=
  ⟨u.x * v.x, u.x * v.y, u.x * v.z,
   u.y * v.x, u.y * v.y, u.y * v.z,
   u.z * v.x, u.z * v.y, u.z * v.z⟩

def add (A B : Mat3) : Mat3 :=
  ⟨A.m00 + B.m00, A.m01 + B.m01, A.m02 + B.m02,
   A.m10 + B.m10, A.m11 + B.m11, A.m12 + B.m12,
   A.m20 + B.m20, A.m21 + B.m21, A.m22 + B.m22⟩

def neg (A : Mat3) : Mat3 :=
  ⟨-A.m00, -A.m01, -A.m02, -A.m10, -A.m11, -A.m12, -A.m20, -A.m21, -A.m22⟩

def sub (A B : Mat3) : Mat3 := add A (neg B)

def smul (c : Int) (A : Mat3) : Mat3 :=
  ⟨c * A.m00, c * A.m01, c * A.m02,
   c * A.m10, c * A.m11, c * A.m12,
   c * A.m20, c * A.m21, c * A.m22⟩

def transpose (A : Mat3) : Mat3 :=
  ⟨A.m00, A.m10, A.m20, A.m01, A.m11, A.m21, A.m02, A.m12, A.m22⟩

def mulVec (M : Mat3) (v : Vec3) : Vec3 :=
  ⟨M.m00 * v.x + M.m01 * v.y + M.m02 * v.z,
   M.m10 * v.x + M.m11 * v.y + M.m12 * v.z,
   M.m20 * v.x + M.m21 * v.y + M.m22 * v.z⟩

def mul (A B : Mat3) : Mat3 :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10 + A.m02 * B.m20,
   A.m00 * B.m01 + A.m01 * B.m11 + A.m02 * B.m21,
   A.m00 * B.m02 + A.m01 * B.m12 + A.m02 * B.m22,
   A.m10 * B.m00 + A.m11 * B.m10 + A.m12 * B.m20,
   A.m10 * B.m01 + A.m11 * B.m11 + A.m12 * B.m21,
   A.m10 * B.m02 + A.m11 * B.m12 + A.m12 * B.m22,
   A.m20 * B.m00 + A.m21 * B.m10 + A.m22 * B.m20,
   A.m20 * B.m01 + A.m21 * B.m11 + A.m22 * B.m21,
   A.m20 * B.m02 + A.m21 * B.m12 + A.m22 * B.m22⟩

def det (M : Mat3) : Int :=
  M.m00 * (M.m11 * M.m22 - M.m12 * M.m21) -
  M.m01 * (M.m10 * M.m22 - M.m12 * M.m20) +
  M.m02 * (M.m10 * M.m21 - M.m11 * M.m20)

def trace (M : Mat3) : Int := M.m00 + M.m11 + M.m22

def comm (A B : Mat3) : Mat3 := sub (mul A B) (mul B A)

private theorem sum3_transpose (x00 x01 x02 x10 x11 x12 x20 x21 x22 : Int) :
    (x00 + x10 + x20) + (x01 + x11 + x21) + (x02 + x12 + x22) =
    (x00 + x01 + x02) + (x10 + x11 + x12) + (x20 + x21 + x22) :=
  ring_eq (env9 x00 x01 x02 x10 x11 x12 x20 x21 x22)
    (.add (.add (.add (.add (.var 0) (.var 3)) (.var 6))
                (.add (.add (.var 1) (.var 4)) (.var 7)))
          (.add (.add (.var 2) (.var 5)) (.var 8)))
    (.add (.add (.add (.add (.var 0) (.var 1)) (.var 2))
                (.add (.add (.var 3) (.var 4)) (.var 5)))
          (.add (.add (.var 6) (.var 7)) (.var 8)))
    rfl

private theorem dot3_assoc
    (a0 a1 a2 b00 b01 b02 b10 b11 b12 b20 b21 b22 c0 c1 c2 : Int) :
    (a0 * b00 + a1 * b10 + a2 * b20) * c0 +
    (a0 * b01 + a1 * b11 + a2 * b21) * c1 +
    (a0 * b02 + a1 * b12 + a2 * b22) * c2 =
    a0 * (b00 * c0 + b01 * c1 + b02 * c2) +
    a1 * (b10 * c0 + b11 * c1 + b12 * c2) +
    a2 * (b20 * c0 + b21 * c1 + b22 * c2) := by
  rw [iadd_mul, iadd_mul, iadd_mul, iadd_mul, iadd_mul, iadd_mul,
      imul_add, imul_add, imul_add, imul_add, imul_add, imul_add,
      imul_assoc, imul_assoc, imul_assoc, imul_assoc, imul_assoc,
      imul_assoc, imul_assoc, imul_assoc, imul_assoc]
  exact sum3_transpose _ _ _ _ _ _ _ _ _

private theorem dot3_mul_add (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) :
    a0 * (b0 + c0) + a1 * (b1 + c1) + a2 * (b2 + c2) =
    (a0 * b0 + a1 * b1 + a2 * b2) + (a0 * c0 + a1 * c1 + a2 * c2) :=
  ring_eq (env9 a0 a1 a2 b0 b1 b2 c0 c1 c2)
    (.add (.add (.mul (.var 0) (.add (.var 3) (.var 6)))
                (.mul (.var 1) (.add (.var 4) (.var 7))))
          (.mul (.var 2) (.add (.var 5) (.var 8))))
    (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
          (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8))))
    rfl

private theorem dot3_add_mul (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) :
    (a0 + b0) * c0 + (a1 + b1) * c1 + (a2 + b2) * c2 =
    (a0 * c0 + a1 * c1 + a2 * c2) + (b0 * c0 + b1 * c1 + b2 * c2) :=
  ring_eq (env9 a0 a1 a2 b0 b1 b2 c0 c1 c2)
    (.add (.add (.mul (.add (.var 0) (.var 3)) (.var 6))
                (.mul (.add (.var 1) (.var 4)) (.var 7)))
          (.mul (.add (.var 2) (.var 5)) (.var 8)))
    (.add (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))
          (.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 8))))
    rfl

private theorem dot3_smul_left (c a0 a1 a2 b0 b1 b2 : Int) :
    (c * a0) * b0 + (c * a1) * b1 + (c * a2) * b2 = c * (a0 * b0 + a1 * b1 + a2 * b2) :=
  ring_eq (env8 c a0 a1 a2 b0 b1 b2 0)
    (.add (.add (.mul (.mul (.var 0) (.var 1)) (.var 4))
                (.mul (.mul (.var 0) (.var 2)) (.var 5)))
          (.mul (.mul (.var 0) (.var 3)) (.var 6)))
    (.mul (.var 0)
      (.add (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5)))
            (.mul (.var 3) (.var 6))))
    rfl

private theorem dot3_smul_right (c a0 a1 a2 b0 b1 b2 : Int) :
    a0 * (c * b0) + a1 * (c * b1) + a2 * (c * b2) = c * (a0 * b0 + a1 * b1 + a2 * b2) :=
  ring_eq (env8 c a0 a1 a2 b0 b1 b2 0)
    (.add (.add (.mul (.var 1) (.mul (.var 0) (.var 4)))
                (.mul (.var 2) (.mul (.var 0) (.var 5))))
          (.mul (.var 3) (.mul (.var 0) (.var 6))))
    (.mul (.var 0)
      (.add (.add (.mul (.var 1) (.var 4)) (.mul (.var 2) (.var 5)))
            (.mul (.var 3) (.var 6))))
    rfl

theorem add_comm (A B : Mat3) : add A B = add B A :=
  ext (iadd_comm _ _) (iadd_comm _ _) (iadd_comm _ _)
      (iadd_comm _ _) (iadd_comm _ _) (iadd_comm _ _)
      (iadd_comm _ _) (iadd_comm _ _) (iadd_comm _ _)

theorem add_assoc (A B C : Mat3) : add (add A B) C = add A (add B C) :=
  ext (iadd_assoc _ _ _) (iadd_assoc _ _ _) (iadd_assoc _ _ _)
      (iadd_assoc _ _ _) (iadd_assoc _ _ _) (iadd_assoc _ _ _)
      (iadd_assoc _ _ _) (iadd_assoc _ _ _) (iadd_assoc _ _ _)

theorem add_zero (A : Mat3) : add A zero = A :=
  ext (iadd_zero _) (iadd_zero _) (iadd_zero _)
      (iadd_zero _) (iadd_zero _) (iadd_zero _)
      (iadd_zero _) (iadd_zero _) (iadd_zero _)

theorem add_neg (A : Mat3) : add A (neg A) = zero :=
  ext (iadd_neg _) (iadd_neg _) (iadd_neg _)
      (iadd_neg _) (iadd_neg _) (iadd_neg _)
      (iadd_neg _) (iadd_neg _) (iadd_neg _)

theorem mul_assoc (A B C : Mat3) : mul (mul A B) C = mul A (mul B C) :=
  ext (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem mul_one (A : Mat3) : mul A one = A := by
  apply ext <;> dsimp only [mul, one]
  · rw [imul_one, imul_zero, imul_zero, iadd_zero, iadd_zero]
  · rw [imul_zero, imul_one, imul_zero, izero_add, iadd_zero]
  · rw [imul_zero, imul_zero, imul_one, iadd_zero, izero_add]
  · rw [imul_one, imul_zero, imul_zero, iadd_zero, iadd_zero]
  · rw [imul_zero, imul_one, imul_zero, izero_add, iadd_zero]
  · rw [imul_zero, imul_zero, imul_one, iadd_zero, izero_add]
  · rw [imul_one, imul_zero, imul_zero, iadd_zero, iadd_zero]
  · rw [imul_zero, imul_one, imul_zero, izero_add, iadd_zero]
  · rw [imul_zero, imul_zero, imul_one, iadd_zero, izero_add]

theorem one_mul (A : Mat3) : mul one A = A := by
  apply ext <;> dsimp only [mul, one]
  · rw [ione_mul, izero_mul, izero_mul, iadd_zero, iadd_zero]
  · rw [ione_mul, izero_mul, izero_mul, iadd_zero, iadd_zero]
  · rw [ione_mul, izero_mul, izero_mul, iadd_zero, iadd_zero]
  · rw [izero_mul, ione_mul, izero_mul, izero_add, iadd_zero]
  · rw [izero_mul, ione_mul, izero_mul, izero_add, iadd_zero]
  · rw [izero_mul, ione_mul, izero_mul, izero_add, iadd_zero]
  · rw [izero_mul, izero_mul, ione_mul, iadd_zero, izero_add]
  · rw [izero_mul, izero_mul, ione_mul, iadd_zero, izero_add]
  · rw [izero_mul, izero_mul, ione_mul, iadd_zero, izero_add]

theorem mul_add (A B C : Mat3) : mul A (add B C) = add (mul A B) (mul A C) :=
  ext (dot3_mul_add _ _ _ _ _ _ _ _ _) (dot3_mul_add _ _ _ _ _ _ _ _ _) (dot3_mul_add _ _ _ _ _ _ _ _ _)
      (dot3_mul_add _ _ _ _ _ _ _ _ _) (dot3_mul_add _ _ _ _ _ _ _ _ _) (dot3_mul_add _ _ _ _ _ _ _ _ _)
      (dot3_mul_add _ _ _ _ _ _ _ _ _) (dot3_mul_add _ _ _ _ _ _ _ _ _) (dot3_mul_add _ _ _ _ _ _ _ _ _)

theorem add_mul (A B C : Mat3) : mul (add A B) C = add (mul A C) (mul B C) :=
  ext (dot3_add_mul _ _ _ _ _ _ _ _ _) (dot3_add_mul _ _ _ _ _ _ _ _ _) (dot3_add_mul _ _ _ _ _ _ _ _ _)
      (dot3_add_mul _ _ _ _ _ _ _ _ _) (dot3_add_mul _ _ _ _ _ _ _ _ _) (dot3_add_mul _ _ _ _ _ _ _ _ _)
      (dot3_add_mul _ _ _ _ _ _ _ _ _) (dot3_add_mul _ _ _ _ _ _ _ _ _) (dot3_add_mul _ _ _ _ _ _ _ _ _)

theorem smul_add (c : Int) (A B : Mat3) : smul c (add A B) = add (smul c A) (smul c B) :=
  ext (imul_add _ _ _) (imul_add _ _ _) (imul_add _ _ _)
      (imul_add _ _ _) (imul_add _ _ _) (imul_add _ _ _)
      (imul_add _ _ _) (imul_add _ _ _) (imul_add _ _ _)

theorem add_smul (c d : Int) (A : Mat3) : smul (c + d) A = add (smul c A) (smul d A) :=
  ext (iadd_mul _ _ _) (iadd_mul _ _ _) (iadd_mul _ _ _)
      (iadd_mul _ _ _) (iadd_mul _ _ _) (iadd_mul _ _ _)
      (iadd_mul _ _ _) (iadd_mul _ _ _) (iadd_mul _ _ _)

theorem smul_mul_left (c : Int) (A B : Mat3) : mul (smul c A) B = smul c (mul A B) :=
  ext (dot3_smul_left _ _ _ _ _ _ _) (dot3_smul_left _ _ _ _ _ _ _) (dot3_smul_left _ _ _ _ _ _ _)
      (dot3_smul_left _ _ _ _ _ _ _) (dot3_smul_left _ _ _ _ _ _ _) (dot3_smul_left _ _ _ _ _ _ _)
      (dot3_smul_left _ _ _ _ _ _ _) (dot3_smul_left _ _ _ _ _ _ _) (dot3_smul_left _ _ _ _ _ _ _)

theorem smul_mul_right (c : Int) (A B : Mat3) : mul A (smul c B) = smul c (mul A B) :=
  ext (dot3_smul_right _ _ _ _ _ _ _) (dot3_smul_right _ _ _ _ _ _ _) (dot3_smul_right _ _ _ _ _ _ _)
      (dot3_smul_right _ _ _ _ _ _ _) (dot3_smul_right _ _ _ _ _ _ _) (dot3_smul_right _ _ _ _ _ _ _)
      (dot3_smul_right _ _ _ _ _ _ _) (dot3_smul_right _ _ _ _ _ _ _) (dot3_smul_right _ _ _ _ _ _ _)

theorem smul_smul (c d : Int) (A : Mat3) : smul c (smul d A) = smul (c * d) A :=
  ext (imul_assoc _ _ _).symm (imul_assoc _ _ _).symm (imul_assoc _ _ _).symm
      (imul_assoc _ _ _).symm (imul_assoc _ _ _).symm (imul_assoc _ _ _).symm
      (imul_assoc _ _ _).symm (imul_assoc _ _ _).symm (imul_assoc _ _ _).symm

theorem one_smul (A : Mat3) : smul 1 A = A :=
  ext (ione_mul _) (ione_mul _) (ione_mul _)
      (ione_mul _) (ione_mul _) (ione_mul _)
      (ione_mul _) (ione_mul _) (ione_mul _)

theorem zero_smul (A : Mat3) : smul 0 A = zero :=
  ext (izero_mul _) (izero_mul _) (izero_mul _)
      (izero_mul _) (izero_mul _) (izero_mul _)
      (izero_mul _) (izero_mul _) (izero_mul _)

/-- Verified `AssocIntAlg` instance for 3x3 integer matrices. -/
def alg : AssocIntAlg Mat3 where
  zero := zero
  one := one
  add := add
  neg := neg
  smul := smul
  mul := mul
  add_comm := add_comm
  add_assoc := add_assoc
  add_zero := add_zero
  add_neg := add_neg
  mul_assoc := mul_assoc
  mul_one := mul_one
  one_mul := one_mul
  mul_add := mul_add
  add_mul := add_mul
  smul_add := smul_add
  add_smul := add_smul
  smul_mul_left := smul_mul_left
  smul_mul_right := smul_mul_right
  smul_smul := smul_smul
  one_smul := one_smul
  zero_smul := zero_smul

/-! ### Vector Action, Adjointness, and Universal 3x3 Determinant Multiplicativity -/

theorem mulVec_eq_col_comb (M : Mat3) (v : Vec3) :
    mulVec M v = Vec3.add (Vec3.add (Vec3.smul v.x (col0 M)) (Vec3.smul v.y (col1 M)))
      (Vec3.smul v.z (col2 M)) := by
  apply Vec3.ext
  · change M.m00 * v.x + M.m01 * v.y + M.m02 * v.z = v.x * M.m00 + v.y * M.m01 + v.z * M.m02
    rw [imul_comm M.m00 v.x, imul_comm M.m01 v.y, imul_comm M.m02 v.z]
  · change M.m10 * v.x + M.m11 * v.y + M.m12 * v.z = v.x * M.m10 + v.y * M.m11 + v.z * M.m12
    rw [imul_comm M.m10 v.x, imul_comm M.m11 v.y, imul_comm M.m12 v.z]
  · change M.m20 * v.x + M.m21 * v.y + M.m22 * v.z = v.x * M.m20 + v.y * M.m21 + v.z * M.m22
    rw [imul_comm M.m20 v.x, imul_comm M.m21 v.y, imul_comm M.m22 v.z]

theorem mulVec_sub (M : Mat3) (u v : Vec3) :
    mulVec M (Vec3.sub u v) = Vec3.sub (mulVec M u) (mulVec M v) := by
  apply Vec3.ext <;>
    exact ring_eq (env9 _ _ _ _ _ _ _ _ _)
      (.add (.add (.mul (.var 0) (.sub (.var 3) (.var 6)))
                  (.mul (.var 1) (.sub (.var 4) (.var 7))))
            (.mul (.var 2) (.sub (.var 5) (.var 8))))
      (.sub (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
            (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8))))
      rfl

theorem mulVec_smul (M : Mat3) (c : Int) (v : Vec3) :
    mulVec M (Vec3.smul c v) = Vec3.smul c (mulVec M v) :=
  Vec3.ext (dot3_smul_right _ _ _ _ _ _ _)
           (dot3_smul_right _ _ _ _ _ _ _)
           (dot3_smul_right _ _ _ _ _ _ _)

theorem mulVec_mul (A B : Mat3) (v : Vec3) :
    mulVec (mul A B) v = mulVec A (mulVec B v) :=
  Vec3.ext (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
           (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
           (dot3_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem mulVec_smul_one (s : Int) (v : Vec3) :
    mulVec (smul s one) v = Vec3.smul s v := by
  apply Vec3.ext
  · change (s * 1) * v.x + (s * 0) * v.y + (s * 0) * v.z = s * v.x
    rw [imul_one, imul_zero, izero_mul, izero_mul, iadd_zero, iadd_zero]
  · change (s * 0) * v.x + (s * 1) * v.y + (s * 0) * v.z = s * v.y
    rw [imul_one, imul_zero, izero_mul, izero_mul, izero_add, iadd_zero]
  · change (s * 0) * v.x + (s * 0) * v.y + (s * 1) * v.z = s * v.z
    rw [imul_one, imul_zero, izero_mul, izero_mul, iadd_zero, izero_add]

/-- Adjoint identity `(M u) · v = u · (M^T v)` for all `M : Mat3` and `u, v : Vec3`. -/
theorem dot_mulVec_left (M : Mat3) (u v : Vec3) :
    Vec3.dot (mulVec M u) v = Vec3.dot u (mulVec (transpose M) v) := by
  unfold Vec3.dot mulVec transpose
  rw [imul_comm M.m00 u.x, imul_comm M.m01 u.y, imul_comm M.m02 u.z,
      imul_comm M.m10 u.x, imul_comm M.m11 u.y, imul_comm M.m12 u.z,
      imul_comm M.m20 u.x, imul_comm M.m21 u.y, imul_comm M.m22 u.z]
  exact dot3_assoc u.x u.y u.z M.m00 M.m10 M.m20 M.m01 M.m11 M.m21 M.m02 M.m12 M.m22 v.x v.y v.z

/-- Exact bilinear pullback `(M u) · (M v) = u · ((M^T M) v)`. -/
theorem dot_mulVec_both (M : Mat3) (u v : Vec3) :
    Vec3.dot (mulVec M u) (mulVec M v) = Vec3.dot u (mulVec (mul (transpose M) M) v) := by
  rw [dot_mulVec_left, mulVec_mul]

/-- Column triple product equals matrix determinant: `det[col0 M, col1 M, col2 M] = det M`. -/
theorem tripleDet_cols (M : Mat3) :
    Vec3.tripleDet (col0 M) (col1 M) (col2 M) = det M :=
  ring_eq (env9 M.m00 M.m01 M.m02 M.m10 M.m11 M.m12 M.m20 M.m21 M.m22)
    (.add (.add (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 7) (.var 5))))
                (.mul (.var 3) (.sub (.mul (.var 7) (.var 2)) (.mul (.var 1) (.var 8)))))
          (.mul (.var 6) (.sub (.mul (.var 1) (.var 5)) (.mul (.var 4) (.var 2)))))
    (.add (.sub (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 7))))
                (.mul (.var 1) (.sub (.mul (.var 3) (.var 8)) (.mul (.var 5) (.var 6)))))
          (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 6)))))
    rfl

/-- Universal Triple-Product Transformation Law:
    for ALL `M : Mat3` and ALL `x1, x2, x3 : Vec3`,
    `det[M x1, M x2, M x3] = det(M) * det[x1, x2, x3]`. -/
theorem tripleDet_mulVec (M : Mat3) (x1 x2 x3 : Vec3) :
    Vec3.tripleDet (mulVec M x1) (mulVec M x2) (mulVec M x3) =
    det M * Vec3.tripleDet x1 x2 x3 := by
  rw [mulVec_eq_col_comb M x1, mulVec_eq_col_comb M x2, mulVec_eq_col_comb M x3,
      Vec3.tripleDet_lincomb, tripleDet_cols]

/-- Universal 3x3 Determinant Multiplicativity: `det(A B) = det(A) * det(B)`. -/
theorem det_mul (A B : Mat3) : det (mul A B) = det A * det B := by
  have hc0 : col0 (mul A B) = mulVec A (col0 B) := rfl
  have hc1 : col1 (mul A B) = mulVec A (col1 B) := rfl
  have hc2 : col2 (mul A B) = mulVec A (col2 B) := rfl
  rw [← tripleDet_cols (mul A B), hc0, hc1, hc2, tripleDet_mulVec, tripleDet_cols]

theorem det_transpose (M : Mat3) : det (transpose M) = det M :=
  ring_eq (env9 M.m00 M.m01 M.m02 M.m10 M.m11 M.m12 M.m20 M.m21 M.m22)
    (.add (.sub (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 7) (.var 5))))
                (.mul (.var 3) (.sub (.mul (.var 1) (.var 8)) (.mul (.var 7) (.var 2)))))
          (.mul (.var 6) (.sub (.mul (.var 1) (.var 5)) (.mul (.var 4) (.var 2)))))
    (.add (.sub (.mul (.var 0) (.sub (.mul (.var 4) (.var 8)) (.mul (.var 5) (.var 7))))
                (.mul (.var 1) (.sub (.mul (.var 3) (.var 8)) (.mul (.var 5) (.var 6)))))
          (.mul (.var 2) (.sub (.mul (.var 3) (.var 7)) (.mul (.var 4) (.var 6)))))
    rfl

theorem det_smul_one (c : Int) : det (smul c one) = c * c * c :=
  ring_eq (env4 c 0 0 0)
    (.add (.sub (.mul (.mul (.var 0) (.const 1))
                      (.sub (.mul (.mul (.var 0) (.const 1)) (.mul (.var 0) (.const 1)))
                            (.mul (.mul (.var 0) (.const 0)) (.mul (.var 0) (.const 0)))))
                (.mul (.mul (.var 0) (.const 0))
                      (.sub (.mul (.mul (.var 0) (.const 0)) (.mul (.var 0) (.const 1)))
                            (.mul (.mul (.var 0) (.const 0)) (.mul (.var 0) (.const 0))))))
          (.mul (.mul (.var 0) (.const 0))
                (.sub (.mul (.mul (.var 0) (.const 0)) (.mul (.var 0) (.const 0)))
                      (.mul (.mul (.var 0) (.const 1)) (.mul (.var 0) (.const 0))))))
    (.mul (.mul (.var 0) (.var 0)) (.var 0))
    rfl

theorem det_one : det one = 1 := rfl

end Mat3

end ContinuumWaveAlgebra
