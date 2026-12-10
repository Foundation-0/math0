/-
SPDX-License-Identifier: Apache-2.0

Levi-Civita parallel transport on spheres S^2 (denominator-cleared over Int),
universal tangency/isometry/reversibility laws, orthogonal dynamical morphisms
vs non-isometric GL(3) lax defects, and exact rational witnesses.

Every theorem in this module depends on literally [] axioms.
-/

import GeodesicInterp.ZeroAxiomArith

namespace GeodesicInterp

/-! ## Part 1: 3D Integer Vector & Matrix Primitives -/

structure Vec3 where
  x : Int
  y : Int
  z : Int

namespace Vec3

def zero : Vec3 := ⟨0, 0, 0⟩

def add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

def sub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

def neg (a : Vec3) : Vec3 := ⟨-a.x, -a.y, -a.z⟩

def smul (k : Int) (a : Vec3) : Vec3 := ⟨k * a.x, k * a.y, k * a.z⟩

def dot (a b : Vec3) : Int := a.x * b.x + a.y * b.y + a.z * b.z

def normSq (a : Vec3) : Int := dot a a

def cross (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

theorem ext {a b : Vec3} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  cases hx
  cases hy
  cases hz
  rfl

theorem add_comm (a b : Vec3) : add a b = add b a :=
  ext (int_add_comm a.x b.x) (int_add_comm a.y b.y) (int_add_comm a.z b.z)

theorem sub_self (a : Vec3) : sub a a = zero :=
  ext (int_sub_self a.x) (int_sub_self a.y) (int_sub_self a.z)

theorem smul_smul (k l : Int) (a : Vec3) : smul k (smul l a) = smul (k * l) a :=
  ext (int_mul_assoc k l a.x).symm (int_mul_assoc k l a.y).symm (int_mul_assoc k l a.z).symm

theorem smul_add (k : Int) (a b : Vec3) : smul k (add a b) = add (smul k a) (smul k b) :=
  ext (int_mul_add k a.x b.x) (int_mul_add k a.y b.y) (int_mul_add k a.z b.z)

theorem smul_sub (k : Int) (a b : Vec3) : smul k (sub a b) = sub (smul k a) (smul k b) :=
  ext (int_mul_sub k a.x b.x) (int_mul_sub k a.y b.y) (int_mul_sub k a.z b.z)

theorem dot_comm (a b : Vec3) : dot a b = dot b a := by
  unfold dot
  rw [int_mul_comm a.x b.x, int_mul_comm a.y b.y, int_mul_comm a.z b.z]

theorem dot_add_left (a b c : Vec3) : dot (add a b) c = dot a c + dot b c := by
  unfold dot add
  let env : Nat → Int
    | 0 => a.x | 1 => a.y | 2 => a.z
    | 3 => b.x | 4 => b.y | 5 => b.z
    | 6 => c.x | 7 => c.y | _ => c.z
  exact poly_eq (env := env)
    (e₁ := PExpr.add (PExpr.add (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.var 3)) (PExpr.var 6))
                                (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 4)) (PExpr.var 7)))
                     (PExpr.mul (PExpr.add (PExpr.var 2) (PExpr.var 5)) (PExpr.var 8)))
    (e₂ := PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 6))
                                           (PExpr.mul (PExpr.var 1) (PExpr.var 7)))
                                (PExpr.mul (PExpr.var 2) (PExpr.var 8)))
                     (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.var 6))
                                           (PExpr.mul (PExpr.var 4) (PExpr.var 7)))
                                (PExpr.mul (PExpr.var 5) (PExpr.var 8))))
    rfl

theorem dot_add_right (a b c : Vec3) : dot a (add b c) = dot a b + dot a c := by
  rw [dot_comm, dot_add_left, dot_comm b a, dot_comm c a]

theorem dot_sub_left (a b c : Vec3) : dot (sub a b) c = dot a c - dot b c := by
  unfold dot sub
  let env : Nat → Int
    | 0 => a.x | 1 => a.y | 2 => a.z
    | 3 => b.x | 4 => b.y | 5 => b.z
    | 6 => c.x | 7 => c.y | _ => c.z
  exact poly_eq (env := env)
    (e₁ := PExpr.add (PExpr.add (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 3)) (PExpr.var 6))
                                (PExpr.mul (PExpr.sub (PExpr.var 1) (PExpr.var 4)) (PExpr.var 7)))
                     (PExpr.mul (PExpr.sub (PExpr.var 2) (PExpr.var 5)) (PExpr.var 8)))
    (e₂ := PExpr.sub (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 6))
                                           (PExpr.mul (PExpr.var 1) (PExpr.var 7)))
                                (PExpr.mul (PExpr.var 2) (PExpr.var 8)))
                     (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.var 6))
                                           (PExpr.mul (PExpr.var 4) (PExpr.var 7)))
                                (PExpr.mul (PExpr.var 5) (PExpr.var 8))))
    rfl

theorem dot_sub_right (a b c : Vec3) : dot a (sub b c) = dot a b - dot a c := by
  rw [dot_comm, dot_sub_left, dot_comm b a, dot_comm c a]

theorem dot_smul_left (k : Int) (a b : Vec3) : dot (smul k a) b = k * dot a b := by
  unfold dot smul
  rw [int_mul_assoc k a.x b.x, int_mul_assoc k a.y b.y, int_mul_assoc k a.z b.z,
    ← int_mul_add, ← int_mul_add]

theorem dot_smul_right (k : Int) (a b : Vec3) : dot a (smul k b) = k * dot a b := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem normSq_nonneg (a : Vec3) : 0 ≤ normSq a := by
  unfold normSq dot
  exact int_nonneg_of_add (int_nonneg_of_add (int_sq_nonneg a.x) (int_sq_nonneg a.y))
    (int_sq_nonneg a.z)

theorem normSq_smul (k : Int) (a : Vec3) : normSq (smul k a) = (k * k) * normSq a := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right, ← int_mul_assoc]

theorem normSq_add (a b : Vec3) : normSq (add a b) = normSq a + 2 * dot a b + normSq b := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm b a]
  let env : Nat → Int
    | 0 => dot a a | 1 => dot a b | _ => dot b b
  exact poly_eq (env := env)
    (e₁ := PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 1) (PExpr.var 2)))
    (e₂ := PExpr.add (PExpr.add (PExpr.var 0) (PExpr.mul (PExpr.const 2) (PExpr.var 1))) (PExpr.var 2))
    rfl

end Vec3

structure Mat3 where
  r1 : Vec3
  r2 : Vec3
  r3 : Vec3

namespace Mat3

def mulVec (m : Mat3) (v : Vec3) : Vec3 :=
  ⟨Vec3.dot m.r1 v, Vec3.dot m.r2 v, Vec3.dot m.r3 v⟩

theorem mulVec_add (m : Mat3) (a b : Vec3) :
    mulVec m (Vec3.add a b) = Vec3.add (mulVec m a) (mulVec m b) :=
  Vec3.ext (Vec3.dot_add_right m.r1 a b) (Vec3.dot_add_right m.r2 a b) (Vec3.dot_add_right m.r3 a b)

theorem mulVec_sub (m : Mat3) (a b : Vec3) :
    mulVec m (Vec3.sub a b) = Vec3.sub (mulVec m a) (mulVec m b) :=
  Vec3.ext (Vec3.dot_sub_right m.r1 a b) (Vec3.dot_sub_right m.r2 a b) (Vec3.dot_sub_right m.r3 a b)

theorem mulVec_smul (m : Mat3) (k : Int) (a : Vec3) :
    mulVec m (Vec3.smul k a) = Vec3.smul k (mulVec m a) :=
  Vec3.ext (Vec3.dot_smul_right k m.r1 a) (Vec3.dot_smul_right k m.r2 a) (Vec3.dot_smul_right k m.r3 a)

def det (m : Mat3) : Int :=
  m.r1.x * (m.r2.y * m.r3.z - m.r2.z * m.r3.y)
  - m.r1.y * (m.r2.x * m.r3.z - m.r2.z * m.r3.x)
  + m.r1.z * (m.r2.x * m.r3.y - m.r2.y * m.r3.x)

end Mat3

/-! ## Part 2: Denominator-Cleared Levi-Civita Parallel Transport on `S^2` -/

/-- Denominator-cleared Levi-Civita parallel transport of `w` from `u` to `v`
on the sphere of radius `r`:
`pt3Cleared r u v w = (r^2 + <u, v>) w - <v, w> (u + v)`.
When `||u||^2 = ||v||^2 = r^2` and `<u, w> = 0`, dividing by `r^2 + <u, v>` recovers
the exact spherical Levi-Civita parallel transport `Pi_{u -> v}(w)`. -/
def pt3Cleared (r : Int) (u v w : Vec3) : Vec3 :=
  Vec3.sub (Vec3.smul (r * r + Vec3.dot u v) w) (Vec3.smul (Vec3.dot v w) (Vec3.add u v))

/-- Universal tangency theorem: for any `u, v, w : Vec3` with `||v||^2 = r^2`,
the denominator-cleared parallel transport `pt3Cleared r u v w` is identically
orthogonal to `v`. -/
theorem pt3Cleared_tangent (r : Int) (u v w : Vec3) (hv : Vec3.normSq v = r * r) :
    Vec3.dot (pt3Cleared r u v w) v = 0 := by
  unfold pt3Cleared
  rw [Vec3.dot_sub_left, Vec3.dot_smul_left, Vec3.dot_smul_left, Vec3.dot_add_left,
    Vec3.dot_comm w v]
  have hvv : Vec3.dot v v = r * r := hv
  rw [hvv]
  let env : Nat → Int
    | 0 => r * r | 1 => Vec3.dot u v | _ => Vec3.dot v w
  exact poly_eq (env := env)
    (e₁ := PExpr.sub (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
                     (PExpr.mul (PExpr.var 2) (PExpr.add (PExpr.var 1) (PExpr.var 0))))
    (e₂ := PExpr.const 0)
    rfl

/-- Universal inner-product preservation: on the sphere `||u||^2 = ||v||^2 = r^2`,
`pt3Cleared r u v` scales inner products of tangent vectors `w1, w2` (`<u, w1> = <u, w2> = 0`)
by the exact factor `(r^2 + <u, v>)^2`. -/
theorem pt3Cleared_dot_preserve (r : Int) (u v w1 w2 : Vec3)
    (hu : Vec3.normSq u = r * r) (hv : Vec3.normSq v = r * r)
    (hw1 : Vec3.dot u w1 = 0) (hw2 : Vec3.dot u w2 = 0) :
    Vec3.dot (pt3Cleared r u v w1) (pt3Cleared r u v w2) =
      (r * r + Vec3.dot u v) * (r * r + Vec3.dot u v) * Vec3.dot w1 w2 := by
  unfold pt3Cleared
  rw [Vec3.dot_sub_left, Vec3.dot_sub_right, Vec3.dot_sub_right,
    Vec3.dot_smul_left, Vec3.dot_smul_right,
    Vec3.dot_smul_left, Vec3.dot_smul_right,
    Vec3.dot_smul_left, Vec3.dot_smul_right,
    Vec3.dot_smul_left, Vec3.dot_smul_right,
    Vec3.dot_add_right w1 u v, Vec3.dot_add_left u v w2,
    Vec3.dot_comm w1 u, hw1, hw2, Vec3.dot_comm w1 v]
  have huv_sq : Vec3.dot (Vec3.add u v) (Vec3.add u v) = 2 * (r * r + Vec3.dot u v) := by
    change Vec3.normSq (Vec3.add u v) = 2 * (r * r + Vec3.dot u v)
    rw [Vec3.normSq_add, hu, hv]
    let env : Nat → Int | 0 => r * r | _ => Vec3.dot u v
    exact poly_eq (env := env)
      (e₁ := PExpr.add (PExpr.add (PExpr.var 0) (PExpr.mul (PExpr.const 2) (PExpr.var 1))) (PExpr.var 0))
      (e₂ := PExpr.mul (PExpr.const 2) (PExpr.add (PExpr.var 0) (PExpr.var 1)))
      rfl
  rw [huv_sq]
  let env : Nat → Int
    | 0 => r * r + Vec3.dot u v | 1 => Vec3.dot v w1 | 2 => Vec3.dot v w2 | _ => Vec3.dot w1 w2
  exact poly_eq (env := env)
    (e₁ := PExpr.sub
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 0) (PExpr.var 3)))
                 (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 2) (PExpr.add (PExpr.const 0) (PExpr.var 1)))))
      (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.const 0) (PExpr.var 2))))
                 (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.const 2) (PExpr.var 0))))))
    (e₂ := PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 3))
    rfl

/-- Universal norm-preservation theorem: for any `u, v, w : Vec3` with
`||u||^2 = ||v||^2 = r^2` and `<u, w> = 0`,
`||pt3Cleared r u v w||^2 = (r^2 + <u, v>)^2 * ||w||^2` identically. -/
theorem pt3Cleared_normSq (r : Int) (u v w : Vec3)
    (hu : Vec3.normSq u = r * r) (hv : Vec3.normSq v = r * r)
    (hw : Vec3.dot u w = 0) :
    Vec3.normSq (pt3Cleared r u v w) =
      (r * r + Vec3.dot u v) * (r * r + Vec3.dot u v) * Vec3.normSq w :=
  pt3Cleared_dot_preserve r u v w w hu hv hw hw

/-- Universal reversibility of Levi-Civita parallel transport:
transporting `u -> v` and immediately back `v -> u` recovers `(r^2 + <u, v>)^2 * w`. -/
theorem pt3Cleared_reverse (r : Int) (u v w : Vec3)
    (hu : Vec3.normSq u = r * r) (hw : Vec3.dot u w = 0) :
    pt3Cleared r v u (pt3Cleared r u v w) =
      Vec3.smul ((r * r + Vec3.dot u v) * (r * r + Vec3.dot u v)) w := by
  have hudot : Vec3.dot u (pt3Cleared r u v w) = -(Vec3.dot v w * (r * r + Vec3.dot u v)) := by
    unfold pt3Cleared
    rw [Vec3.dot_sub_right, Vec3.dot_smul_right, Vec3.dot_smul_right, Vec3.dot_add_right, hw]
    have huu : Vec3.dot u u = r * r := hu
    rw [huu]
    let env : Nat → Int | 0 => r * r + Vec3.dot u v | _ => Vec3.dot v w
    exact poly_eq (env := env)
      (e₁ := PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.const 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 0)))
      (e₂ := PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 0)))
      rfl
  unfold pt3Cleared
  rw [Vec3.dot_comm v u]
  have hdot_u : Vec3.dot u (Vec3.sub (Vec3.smul (r * r + Vec3.dot u v) w)
      (Vec3.smul (Vec3.dot v w) (Vec3.add u v))) =
      -(Vec3.dot v w * (r * r + Vec3.dot u v)) := hudot
  rw [hdot_u, Vec3.add_comm v u]
  apply Vec3.ext
  · change (r * r + Vec3.dot u v) * ((r * r + Vec3.dot u v) * w.x - Vec3.dot v w * (u.x + v.x))
      - (-(Vec3.dot v w * (r * r + Vec3.dot u v))) * (u.x + v.x) =
      (r * r + Vec3.dot u v) * (r * r + Vec3.dot u v) * w.x
    let env : Nat → Int | 0 => r * r + Vec3.dot u v | 1 => Vec3.dot v w | 2 => w.x | _ => u.x + v.x
    exact poly_eq (env := env)
      (e₁ := PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
                       (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 0))) (PExpr.var 3)))
      (e₂ := PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 2)) rfl
  · change (r * r + Vec3.dot u v) * ((r * r + Vec3.dot u v) * w.y - Vec3.dot v w * (u.y + v.y))
      - (-(Vec3.dot v w * (r * r + Vec3.dot u v))) * (u.y + v.y) =
      (r * r + Vec3.dot u v) * (r * r + Vec3.dot u v) * w.y
    let env : Nat → Int | 0 => r * r + Vec3.dot u v | 1 => Vec3.dot v w | 2 => w.y | _ => u.y + v.y
    exact poly_eq (env := env)
      (e₁ := PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
                       (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 0))) (PExpr.var 3)))
      (e₂ := PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 2)) rfl
  · change (r * r + Vec3.dot u v) * ((r * r + Vec3.dot u v) * w.z - Vec3.dot v w * (u.z + v.z))
      - (-(Vec3.dot v w * (r * r + Vec3.dot u v))) * (u.z + v.z) =
      (r * r + Vec3.dot u v) * (r * r + Vec3.dot u v) * w.z
    let env : Nat → Int | 0 => r * r + Vec3.dot u v | 1 => Vec3.dot v w | 2 => w.z | _ => u.z + v.z
    exact poly_eq (env := env)
      (e₁ := PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
                       (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 0))) (PExpr.var 3)))
      (e₂ := PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 2)) rfl

/-- Universal flat-chord tangent-energy split: projecting flat `w` onto `T_v S^2`
(`w_tan = r^2 w - <v, w> v`) retains squared norm `r^2 (r^2 ||w||^2 - <v, w>^2)`,
losing `<v, w>^2 / (r^2 ||w||^2)` of tangent energy into the radial direction. -/
theorem flat_chord_energy_split (r : Int) (v w : Vec3) (hv : Vec3.normSq v = r * r) :
    Vec3.normSq (Vec3.sub (Vec3.smul (r * r) w) (Vec3.smul (Vec3.dot v w) v)) =
      (r * r) * ((r * r) * Vec3.normSq w - Vec3.dot v w * Vec3.dot v w) := by
  unfold Vec3.normSq
  rw [Vec3.dot_sub_left, Vec3.dot_sub_right, Vec3.dot_sub_right,
    Vec3.dot_smul_left, Vec3.dot_smul_right,
    Vec3.dot_smul_left, Vec3.dot_smul_right,
    Vec3.dot_smul_left, Vec3.dot_smul_right,
    Vec3.dot_smul_left, Vec3.dot_smul_right,
    Vec3.dot_comm w v]
  have hvv : Vec3.dot v v = r * r := hv
  rw [hvv]
  let env : Nat → Int | 0 => r * r | 1 => Vec3.dot v w | _ => Vec3.dot w w
  exact poly_eq (env := env)
    (e₁ := PExpr.sub
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
                 (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 1) (PExpr.var 1))))
      (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
                 (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 1) (PExpr.var 0)))))
    (e₂ := PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2))
                                              (PExpr.mul (PExpr.var 1) (PExpr.var 1))))
    rfl

/-! ## Part 3: Orthogonal Invariance (`DynMor`) vs Non-Isometric `GL(3)` Defect (`LaxDynMor`) -/

/-- Universal orthogonal commutation theorem: any linear map `Q : Vec3 -> Vec3`
preserving inner products commutes identically with `pt3Cleared`. -/
theorem pt3Cleared_isometry_commute (Q : Vec3 → Vec3)
    (hadd : ∀ a b, Q (Vec3.add a b) = Vec3.add (Q a) (Q b))
    (hsub : ∀ a b, Q (Vec3.sub a b) = Vec3.sub (Q a) (Q b))
    (hsmul : ∀ k a, Q (Vec3.smul k a) = Vec3.smul k (Q a))
    (hdot : ∀ a b, Vec3.dot (Q a) (Q b) = Vec3.dot a b)
    (r : Int) (u v w : Vec3) :
    pt3Cleared r (Q u) (Q v) (Q w) = Q (pt3Cleared r u v w) := by
  unfold pt3Cleared
  rw [hdot u v, hdot v w, hsub, hsmul, hsmul, hadd]

/-- Universal scaled integer orthogonal matrix commutation (`M^T M = s^2 I_3`):
if `<M a, M b> = s^2 <a, b>` for all `a, b`, then `pt3Cleared (s * r)` commutes
with `M` up to the exact positive scale factor `s^2` (zero normalized defect). -/
theorem pt3Cleared_scaled_orth_commute (M : Mat3) (s : Int)
    (horth : ∀ a b, Vec3.dot (M.mulVec a) (M.mulVec b) = (s * s) * Vec3.dot a b)
    (r : Int) (u v w : Vec3) :
    pt3Cleared (s * r) (M.mulVec u) (M.mulVec v) (M.mulVec w) =
      Vec3.smul (s * s) (M.mulVec (pt3Cleared r u v w)) := by
  unfold pt3Cleared
  rw [horth u v, horth v w, M.mulVec_sub, M.mulVec_smul, M.mulVec_smul, M.mulVec_add,
    Vec3.smul_sub, Vec3.smul_smul, Vec3.smul_smul]
  have hfactor : (s * r) * (s * r) + (s * s) * Vec3.dot u v = (s * s) * (r * r + Vec3.dot u v) := by
    let env : Nat → Int | 0 => s | 1 => r | _ => Vec3.dot u v
    exact poly_eq (env := env)
      (e₁ := PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
                       (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 2)))
      (e₂ := PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0))
                       (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 2)))
      rfl
  rw [hfactor]

/-- Dynamical object: state space `X`, tangent action `step : X -> X -> Vec3 -> Vec3`
(parallel-transport or flow operator), and validity predicate `dom : X -> Prop`. -/
structure DynObj (X : Type) where
  dom : X → Prop
  transport : X → X → Vec3 → Vec3

/-- Strict dynamical morphism (`DynMorC`): maps states while preserving domains and
commuting identically with tangent transport (zero conjugacy defect). -/
structure DynMor {X Y : Type} (S : DynObj X) (T : DynObj Y) where
  stateMap : X → Y
  tangentMap : X → Vec3 → Vec3
  dom_pres : ∀ x, S.dom x → T.dom (stateMap x)
  conjugacy : ∀ u v w, S.dom u → S.dom v →
    T.transport (stateMap u) (stateMap v) (tangentMap u w) =
      tangentMap v (S.transport u v w)

/-- Lax dynamical morphism (`LaxDynMorQ`): replaces strict tangent conjugacy with
an explicit squared-norm defect bound `defectBound : RatZ` (measured at scale `scale > 0`). -/
structure LaxDynMor {X Y : Type} (S : DynObj X) (T : DynObj Y) where
  stateMap : X → Y
  tangentMap : X → Vec3 → Vec3
  dom_pres : ∀ x, S.dom x → T.dom (stateMap x)
  scale : Int
  scale_pos : 0 < scale
  defectBound : RatZ
  lax_bound : ∀ u v w, S.dom u → S.dom v →
    RatZ.le
      ⟨Vec3.normSq (Vec3.sub (T.transport (stateMap u) (stateMap v) (tangentMap u w))
                             (tangentMap v (S.transport u v w))),
       scale * scale, int_pos_mul_pos scale_pos scale_pos⟩
      defectBound

/-- Every strict `DynMor` embeds into `LaxDynMor` with exact `0/1` defect. -/
def DynMor.toLax {X Y : Type} {S : DynObj X} {T : DynObj Y} (f : DynMor S T) :
    LaxDynMor S T where
  stateMap := f.stateMap
  tangentMap := f.tangentMap
  dom_pres := f.dom_pres
  scale := 1
  scale_pos := int_pos_of_nat_succ 0
  defectBound := RatZ.ofInt 0
  lax_bound := by
    intro u v w hu hv
    rw [f.conjugacy u v w hu hv, Vec3.sub_self]
    exact int_le_refl 0

/-- Composition of strict dynamical morphisms preserves exact tangent conjugacy. -/
def DynMor.comp {X Y Z : Type} {S : DynObj X} {T : DynObj Y} {U : DynObj Z}
    (g : DynMor T U) (f : DynMor S T) : DynMor S U where
  stateMap := fun x => g.stateMap (f.stateMap x)
  tangentMap := fun x w => g.tangentMap (f.stateMap x) (f.tangentMap x w)
  dom_pres := fun x hx => g.dom_pres (f.stateMap x) (f.dom_pres x hx)
  conjugacy := by
    intro u v w hu hv
    rw [g.conjugacy (f.stateMap u) (f.stateMap v) (f.tangentMap u w)
          (f.dom_pres u hu) (f.dom_pres v hv),
        f.conjugacy u v w hu hv]

/-- Spherical parallel-transport dynamical object at fixed integer radius `r`. -/
def sphereDynObj (r : Int) : DynObj Vec3 where
  dom := fun x => Vec3.normSq x = r * r
  transport := fun u v w => pt3Cleared r u v w

/-- Any exact linear isometry `Q` induces a strict `DynMor` on `sphereDynObj r`. -/
def isometryDynMor (r : Int) (Q : Vec3 → Vec3)
    (hadd : ∀ a b, Q (Vec3.add a b) = Vec3.add (Q a) (Q b))
    (hsub : ∀ a b, Q (Vec3.sub a b) = Vec3.sub (Q a) (Q b))
    (hsmul : ∀ k a, Q (Vec3.smul k a) = Vec3.smul k (Q a))
    (hdot : ∀ a b, Vec3.dot (Q a) (Q b) = Vec3.dot a b) :
    DynMor (sphereDynObj r) (sphereDynObj r) where
  stateMap := Q
  tangentMap := fun _ w => Q w
  dom_pres := fun x hx => by
    change Vec3.dot (Q x) (Q x) = r * r
    rw [hdot x x]
    exact hx
  conjugacy := fun u v w _ _ => pt3Cleared_isometry_commute Q hadd hsub hsmul hdot r u v w

/-! ## Part 4: Exact Rational Witnesses (`S^2` Cayley-Sphere, `SO(3)` `0/1`, `GL(3)` `53361/15625`) -/

/-- Exact rational sphere witness:
`u = (1, 0, 0) = (5, 0, 0)/5`, `v = (3/5, 4/5, 0) = (3, 4, 0)/5`,
`w = (0, 5/13, 12/13) = (0, 5, 12)/13`. -/
def witU : Vec3 := ⟨5, 0, 0⟩
def witV : Vec3 := ⟨3, 4, 0⟩
def witW : Vec3 := ⟨0, 5, 12⟩
def witWptNum : Vec3 := ⟨-4, 3, 12⟩

theorem witness_gi1_inputs :
    Vec3.normSq witU = 25 ∧ Vec3.normSq witV = 25 ∧
    Vec3.normSq witW = 169 ∧ Vec3.dot witU witW = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact Levi-Civita transport gives `(-4/13, 3/13, 12/13)` (cleared by `40 = r^2 + <u, v>`). -/
theorem witness_gi1_exact_pt :
    pt3Cleared 5 witU witV witW = Vec3.smul 40 witWptNum ∧
    Vec3.dot witWptNum witV = 0 ∧
    Vec3.normSq witWptNum = 169 :=
  ⟨rfl, rfl, rfl⟩

/-- Exact rational coordinates `(-4/13, 3/13, 12/13)` as `RatZ`. -/
theorem witness_gi1_exact_pt_rat :
    RatZ.equiv (RatZ.mkPos (pt3Cleared 5 witU witV witW).x 519) (RatZ.mkPos (-4) 12) ∧
    RatZ.equiv (RatZ.mkPos (pt3Cleared 5 witU witV witW).y 519) (RatZ.mkPos 3 12) ∧
    RatZ.equiv (RatZ.mkPos (pt3Cleared 5 witU witV witW).z 519) (RatZ.mkPos 12 12) :=
  ⟨rfl, rfl, rfl⟩

/-- Flat Euclidean transport at `v` leaks radial component `4/13` and retains
only `153/169` of tangent energy (`1 - (4/13)^2 = 153/169`). -/
theorem witness_gi1_flat_leak_and_energy :
    RatZ.equiv (RatZ.mkPos (Vec3.dot witV witW) 64) (RatZ.mkPos 4 12) ∧
    RatZ.equiv
      (RatZ.mkPos (Vec3.normSq (Vec3.sub (Vec3.smul 25 witW) (Vec3.smul (Vec3.dot witV witW) witV)))
                  (25 * 25 * 169 - 1))
      (RatZ.mkPos 153 168) :=
  ⟨rfl, rfl⟩

/-- Companion exact integer Pythagorean witness `u' = (3, 4, 0), v' = (0, 3, 4), w' = (-4, 3, 0)` at `r = 5`. -/
theorem witness_gi1_pythagorean_pair :
    let u' : Vec3 := ⟨3, 4, 0⟩
    let v' : Vec3 := ⟨0, 3, 4⟩
    let w' : Vec3 := ⟨-4, 3, 0⟩
    Vec3.normSq u' = 25 ∧ Vec3.normSq v' = 25 ∧ Vec3.dot u' w' = 0 ∧
    Vec3.dot (pt3Cleared 5 u' v' w') v' = 0 ∧
    Vec3.normSq (pt3Cleared 5 u' v' w') = 37 * 37 * 25 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `SO(3)` rotation matrix `M_Q = [[3, -4, 0], [4, 3, 0], [0, 0, 5]]` (`Q = M_Q / 5`). -/
def matSO3 : Mat3 := ⟨⟨3, -4, 0⟩, ⟨4, 3, 0⟩, ⟨0, 0, 5⟩⟩

theorem matSO3_orth (a b : Vec3) :
    Vec3.dot (matSO3.mulVec a) (matSO3.mulVec b) = 25 * Vec3.dot a b := by
  unfold matSO3 Mat3.mulVec Vec3.dot
  let env : Nat → Int
    | 0 => a.x | 1 => a.y | 2 => a.z | 3 => b.x | 4 => b.y | _ => b.z
  exact poly_eq (env := env)
    (e₁ := PExpr.add
      (PExpr.add
        (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.const 3) (PExpr.var 0))
                                         (PExpr.mul (PExpr.const (-4)) (PExpr.var 1)))
                              (PExpr.mul (PExpr.const 0) (PExpr.var 2)))
                   (PExpr.add (PExpr.add (PExpr.mul (PExpr.const 3) (PExpr.var 3))
                                         (PExpr.mul (PExpr.const (-4)) (PExpr.var 4)))
                              (PExpr.mul (PExpr.const 0) (PExpr.var 5))))
        (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.const 4) (PExpr.var 0))
                                         (PExpr.mul (PExpr.const 3) (PExpr.var 1)))
                              (PExpr.mul (PExpr.const 0) (PExpr.var 2)))
                   (PExpr.add (PExpr.add (PExpr.mul (PExpr.const 4) (PExpr.var 3))
                                         (PExpr.mul (PExpr.const 3) (PExpr.var 4)))
                              (PExpr.mul (PExpr.const 0) (PExpr.var 5)))))
      (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.const 0) (PExpr.var 0))
                                       (PExpr.mul (PExpr.const 0) (PExpr.var 1)))
                            (PExpr.mul (PExpr.const 5) (PExpr.var 2)))
                 (PExpr.add (PExpr.add (PExpr.mul (PExpr.const 0) (PExpr.var 3))
                                       (PExpr.mul (PExpr.const 0) (PExpr.var 4)))
                            (PExpr.mul (PExpr.const 5) (PExpr.var 5)))))
    (e₂ := PExpr.mul (PExpr.const 25)
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3))
                            (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
                 (PExpr.mul (PExpr.var 2) (PExpr.var 5))))
    rfl

theorem witness_gi1_so3_dynmor_zero_defect :
    matSO3.det = 125 ∧
    Vec3.sub (pt3Cleared 25 (matSO3.mulVec witU) (matSO3.mulVec witV) (matSO3.mulVec witW))
             (Vec3.smul 25 (matSO3.mulVec (pt3Cleared 5 witU witV witW))) = Vec3.zero :=
  ⟨rfl, rfl⟩

/-- Exact `GL(3)` diagonal gauge `D = diag(5, 16, 1)` on `u_g = (1, 0, 0)`,
`v_g = (12/13, 5/13, 0)`, `w_g = (0, 1, 0)`:
`D u_g = (5, 0, 0) -> u_D = (1, 0, 0)` (norm `5`),
`D v_g = (60/13, 80/13, 0) -> v_D = (3/5, 4/5, 0)` (norm `100/13`).
Comparing `Pi_{u_D -> v_D}(d alpha_{u_g}(w_g))` vs `d alpha_{v_g}(Pi_{u_g -> v_g}(w_g))`
at common denominator `625`:
- `lhs = (-1600/625, 1200/625, 0) = (-64/25, 48/25, 0)`
- `rhs = (-676/625, 507/625, 0)`
- `diff = (-924/625, 693/625, 0)`
- `||diff||^2 = 53361 / 15625 > 0`! -/
def matGL3 : Mat3 := ⟨⟨5, 0, 0⟩, ⟨0, 16, 0⟩, ⟨0, 0, 1⟩⟩

def glUg : Vec3 := ⟨13, 0, 0⟩
def glVg : Vec3 := ⟨12, 5, 0⟩
def glWg : Vec3 := ⟨0, 1, 0⟩
def glUd : Vec3 := ⟨5, 0, 0⟩
def glVd : Vec3 := ⟨3, 4, 0⟩

/-- Verification of exact rational sphere normalization under `D = diag(5, 16, 1)`. -/
theorem witness_gl3_normalization :
    Vec3.normSq glUg = 169 ∧ Vec3.normSq glVg = 169 ∧
    Vec3.normSq glUd = 25 ∧ Vec3.normSq glVd = 25 ∧
    matGL3.mulVec glUg = Vec3.smul 13 glUd ∧
    matGL3.mulVec glVg = Vec3.smul 20 glVd :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact `GL(3)` lax conjugacy defect computation:
1. `lhs`: `d alpha_u(w_g) = (0, 16/5, 0)` transported `u_D -> v_D` yields `(-1600, 1200, 0) / 625`.
2. `rhs`: `Pi_{u_g -> v_g}(w_g) = (-5/13, 12/13, 0)` pushed forward by `d alpha_v`
   yields `(-676, 507, 0) / 625`.
3. Squared norm of difference equals `53361 / 15625` strictly positive, refuting exact `DynMor`. -/
theorem witness_gl3_lax_defect_53361_15625 :
    let dAlphaU_num : Vec3 := Vec3.sub (Vec3.smul 25 (matGL3.mulVec glWg))
                                       (Vec3.smul (Vec3.dot (matGL3.mulVec glWg) glUd) glUd)
    -- dAlphaU = dAlphaU_num / (25 * 5) = (0, 400, 0) / 125 = (0, 16, 0) / 5
    let lhs_pt := pt3Cleared 5 glUd glVd ⟨0, 16, 0⟩
    -- lhs = lhs_pt / (5 * 40) = (-512, 384, 0) / 200 = (-1600, 1200, 0) / 625
    let pt_g := pt3Cleared 13 glUg glVg glWg
    -- pt_g = (-125, 300, 0) at denominator 325 => (-5, 12, 0) / 13
    let dPt := matGL3.mulVec ⟨-5, 12, 0⟩
    -- dPt = (-25, 192, 0) at denominator 13
    let proj_dPt := Vec3.sub (Vec3.smul 25 dPt) (Vec3.smul (Vec3.dot dPt glVd) glVd)
    -- proj_dPt / (25 * 13) divided by ||D v_g|| = 100/13 equals proj_dPt / 2500 = (-676, 507, 0) / 625
    let lhs625 : Vec3 := ⟨-1600, 1200, 0⟩
    let rhs625 : Vec3 := ⟨-676, 507, 0⟩
    let diff625 : Vec3 := Vec3.sub lhs625 rhs625
    dAlphaU_num = Vec3.smul 25 ⟨0, 16, 0⟩ ∧
    Vec3.smul 25 lhs_pt = Vec3.smul 8 lhs625 ∧
    pt_g = Vec3.smul 25 ⟨-5, 12, 0⟩ ∧
    proj_dPt = Vec3.smul 4 rhs625 ∧
    RatZ.equiv (RatZ.mkPos (Vec3.normSq diff625) (625 * 625 - 1)) (RatZ.mkPos 53361 15624) ∧
    RatZ.lt (RatZ.ofInt 0) (RatZ.mkPos 53361 15624) :=
  ⟨rfl, rfl, rfl, rfl, rfl, int_pos_of_nat_succ 53360⟩

/-- Constructive refutation: `diff625 ≠ Vec3.zero`, proving `D = diag(5, 16, 1)` fails
strict `DynMor` tangent conjugacy on `S^2`. -/
theorem witness_gl3_refutes_strict_conjugacy :
    Vec3.sub (⟨-1600, 1200, 0⟩ : Vec3) ⟨-676, 507, 0⟩ ≠ Vec3.zero := by
  intro h
  have hx : (-924 : Int) = 0 := congrArg Vec3.x h
  exact Int.noConfusion hx

end GeodesicInterp
