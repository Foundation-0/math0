/-
SPDX-License-Identifier: Apache-2.0

Spherical triangle loop holonomy, 3x3 Gram determinant (= squared scalar triple
product), universal coplanar zero-holonomy on great circles, exact octant and
rational triangle holonomy witnesses, and the 1D radial / 2D coplanar
non-commutativity walls.

Every theorem in this module depends on literally [] axioms.
-/

import GeodesicInterp.ParallelTransport

namespace GeodesicInterp

/-! ## Part 1: 3D Vector Calculus & 3x3 Gram Determinant Identity -/

/-- Exact 3x3 Gram determinant `det [<v_i, v_j>]` for three vectors in `Int^3`. -/
def gram3Det (u v p : Vec3) : Int :=
  let g11 := Vec3.dot u u
  let g12 := Vec3.dot u v
  let g13 := Vec3.dot u p
  let g22 := Vec3.dot v v
  let g23 := Vec3.dot v p
  let g33 := Vec3.dot p p
  g11 * (g22 * g33 - g23 * g23)
  - g12 * (g12 * g33 - g23 * g13)
  + g13 * (g12 * g23 - g22 * g13)

/-- Scalar triple product `det [u, v, p] = <u, v x p>`. -/
def tripleProd (u v p : Vec3) : Int :=
  Vec3.dot u (Vec3.cross v p)

/-- Universal 3D Lagrange identity: `||u x v||^2 = ||u||^2 * ||v||^2 - <u, v>^2`. -/
theorem vec3_normSq_cross (u v : Vec3) :
    Vec3.normSq (Vec3.cross u v) = Vec3.normSq u * Vec3.normSq v - Vec3.dot u v * Vec3.dot u v := by
  unfold Vec3.normSq Vec3.cross Vec3.dot
  let env : Nat → Int
    | 0 => u.x | 1 => u.y | 2 => u.z | 3 => v.x | 4 => v.y | _ => v.z
  exact poly_eq (env := env)
    (e₁ := PExpr.add
      (PExpr.add
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 5)) (PExpr.mul (PExpr.var 2) (PExpr.var 4)))
                   (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 5)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))))
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 3)) (PExpr.mul (PExpr.var 0) (PExpr.var 5)))
                   (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 3)) (PExpr.mul (PExpr.var 0) (PExpr.var 5)))))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
                 (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))))
    (e₂ := PExpr.sub
      (PExpr.mul
        (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1))) (PExpr.mul (PExpr.var 2) (PExpr.var 2)))
        (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.var 3)) (PExpr.mul (PExpr.var 4) (PExpr.var 4))) (PExpr.mul (PExpr.var 5) (PExpr.var 5))))
      (PExpr.mul
        (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 4))) (PExpr.mul (PExpr.var 2) (PExpr.var 5)))
        (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 4))) (PExpr.mul (PExpr.var 2) (PExpr.var 5)))))
    rfl

/-- Universal vector triple-product (BAC-CAB) identity:
`u x (v x p) = <u, p> v - <u, v> p`. -/
theorem vec3_cross_bac_cab (u v p : Vec3) :
    Vec3.cross u (Vec3.cross v p) = Vec3.sub (Vec3.smul (Vec3.dot u p) v) (Vec3.smul (Vec3.dot u v) p) := by
  unfold Vec3.cross Vec3.sub Vec3.smul Vec3.dot
  let env : Nat → Int
    | 0 => u.x | 1 => u.y | 2 => u.z
    | 3 => v.x | 4 => v.y | 5 => v.z
    | 6 => p.x | 7 => p.y | _ => p.z
  apply Vec3.ext
  · exact poly_eq (env := env)
      (e₁ := PExpr.sub
        (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 7)) (PExpr.mul (PExpr.var 4) (PExpr.var 6))))
        (PExpr.mul (PExpr.var 2) (PExpr.sub (PExpr.mul (PExpr.var 5) (PExpr.var 6)) (PExpr.mul (PExpr.var 3) (PExpr.var 8)))))
      (e₂ := PExpr.sub
        (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 6)) (PExpr.mul (PExpr.var 1) (PExpr.var 7))) (PExpr.mul (PExpr.var 2) (PExpr.var 8))) (PExpr.var 3))
        (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 4))) (PExpr.mul (PExpr.var 2) (PExpr.var 5))) (PExpr.var 6)))
      rfl
  · exact poly_eq (env := env)
      (e₁ := PExpr.sub
        (PExpr.mul (PExpr.var 2) (PExpr.sub (PExpr.mul (PExpr.var 4) (PExpr.var 8)) (PExpr.mul (PExpr.var 5) (PExpr.var 7))))
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 7)) (PExpr.mul (PExpr.var 4) (PExpr.var 6)))))
      (e₂ := PExpr.sub
        (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 6)) (PExpr.mul (PExpr.var 1) (PExpr.var 7))) (PExpr.mul (PExpr.var 2) (PExpr.var 8))) (PExpr.var 4))
        (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 4))) (PExpr.mul (PExpr.var 2) (PExpr.var 5))) (PExpr.var 7)))
      rfl
  · exact poly_eq (env := env)
      (e₁ := PExpr.sub
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 5) (PExpr.var 6)) (PExpr.mul (PExpr.var 3) (PExpr.var 8))))
        (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 4) (PExpr.var 8)) (PExpr.mul (PExpr.var 5) (PExpr.var 7)))))
      (e₂ := PExpr.sub
        (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 6)) (PExpr.mul (PExpr.var 1) (PExpr.var 7))) (PExpr.mul (PExpr.var 2) (PExpr.var 8))) (PExpr.var 5))
        (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 4))) (PExpr.mul (PExpr.var 2) (PExpr.var 5))) (PExpr.var 8)))
      rfl

/-- Universal Cauchy-Binet / Gram identity in `Int^3`:
`gram3Det u v p = (tripleProd u v p)^2` identically for all `u, v, p : Vec3`. -/
theorem gram3Det_eq_tripleProd_sq (u v p : Vec3) :
    gram3Det u v p = tripleProd u v p * tripleProd u v p := by
  have hway1 : Vec3.normSq (Vec3.cross u (Vec3.cross v p)) =
      Vec3.normSq u * (Vec3.normSq v * Vec3.normSq p - Vec3.dot v p * Vec3.dot v p) -
      tripleProd u v p * tripleProd u v p := by
    rw [vec3_normSq_cross u (Vec3.cross v p), vec3_normSq_cross v p]
    rfl
  have hway2 : Vec3.normSq (Vec3.cross u (Vec3.cross v p)) =
      Vec3.dot u p * Vec3.dot u p * Vec3.dot v v -
      2 * Vec3.dot u p * Vec3.dot u v * Vec3.dot v p +
      Vec3.dot u v * Vec3.dot u v * Vec3.dot p p := by
    rw [vec3_cross_bac_cab u v p]
    unfold Vec3.normSq
    rw [Vec3.dot_sub_left, Vec3.dot_sub_right, Vec3.dot_sub_right,
      Vec3.dot_smul_left, Vec3.dot_smul_right,
      Vec3.dot_smul_left, Vec3.dot_smul_right,
      Vec3.dot_smul_left, Vec3.dot_smul_right,
      Vec3.dot_smul_left, Vec3.dot_smul_right,
      Vec3.dot_comm p v]
    let env : Nat → Int
      | 0 => Vec3.dot u p | 1 => Vec3.dot u v | 2 => Vec3.dot v v | 3 => Vec3.dot v p | _ => Vec3.dot p p
    exact poly_eq (env := env)
      (e₁ := PExpr.sub
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
                   (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
        (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0) (PExpr.var 3)))
                   (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 1) (PExpr.var 4)))))
      (e₂ := PExpr.add
        (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 2))
                   (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 0)) (PExpr.var 1)) (PExpr.var 3)))
        (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 4)))
      rfl
  have hcomb : Vec3.normSq u * (Vec3.normSq v * Vec3.normSq p - Vec3.dot v p * Vec3.dot v p) -
      tripleProd u v p * tripleProd u v p =
      Vec3.dot u p * Vec3.dot u p * Vec3.dot v v -
      2 * Vec3.dot u p * Vec3.dot u v * Vec3.dot v p +
      Vec3.dot u v * Vec3.dot u v * Vec3.dot p p :=
    Eq.trans hway1.symm hway2
  have hrearr : gram3Det u v p - tripleProd u v p * tripleProd u v p =
      (Vec3.normSq u * (Vec3.normSq v * Vec3.normSq p - Vec3.dot v p * Vec3.dot v p) -
        tripleProd u v p * tripleProd u v p) -
      (Vec3.dot u p * Vec3.dot u p * Vec3.dot v v -
        2 * Vec3.dot u p * Vec3.dot u v * Vec3.dot v p +
        Vec3.dot u v * Vec3.dot u v * Vec3.dot p p) := by
    unfold gram3Det Vec3.normSq
    let env : Nat → Int
      | 0 => Vec3.dot u u | 1 => Vec3.dot u v | 2 => Vec3.dot u p
      | 3 => Vec3.dot v v | 4 => Vec3.dot v p | 5 => Vec3.dot p p
      | _ => tripleProd u v p * tripleProd u v p
    exact poly_eq (env := env)
      (e₁ := PExpr.sub
        (PExpr.add
          (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 5)) (PExpr.mul (PExpr.var 4) (PExpr.var 4))))
                     (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 5)) (PExpr.mul (PExpr.var 4) (PExpr.var 2)))))
          (PExpr.mul (PExpr.var 2) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 2)))))
        (PExpr.var 6))
      (e₂ := PExpr.sub
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 5)) (PExpr.mul (PExpr.var 4) (PExpr.var 4)))) (PExpr.var 6))
        (PExpr.add
          (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.var 3))
                     (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 2)) (PExpr.var 1)) (PExpr.var 4)))
          (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 5))))
      rfl
  apply int_eq_of_sub_eq_zero
  rw [hrearr, hcomb, int_sub_self]

/-- Universal PSD nonnegativity of the 3x3 Gram determinant. -/
theorem gram3Det_nonneg (u v p : Vec3) : 0 ≤ gram3Det u v p := by
  rw [gram3Det_eq_tripleProd_sq]
  exact int_sq_nonneg (tripleProd u v p)

/-- Any three vectors lying in the equatorial `xy`-plane (`z = 0`) have zero Gram determinant. -/
theorem gram3Det_xy_plane_zero (x1 y1 x2 y2 x3 y3 : Int) :
    gram3Det ⟨x1, y1, 0⟩ ⟨x2, y2, 0⟩ ⟨x3, y3, 0⟩ = 0 := by
  rw [gram3Det_eq_tripleProd_sq]
  unfold tripleProd Vec3.dot Vec3.cross
  let env : Nat → Int | 0 => x1 | 1 => y1 | 2 => x2 | 3 => y2 | 4 => x3 | _ => y3
  have htp : x1 * (y2 * 0 - 0 * y3) + y1 * (0 * x3 - x2 * 0) + 0 * (x2 * y3 - y2 * x3) = 0 :=
    poly_eq (env := env)
      (e₁ := PExpr.add (PExpr.add
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.const 0)) (PExpr.mul (PExpr.const 0) (PExpr.var 5))))
        (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.const 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 2) (PExpr.const 0)))))
        (PExpr.mul (PExpr.const 0) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4)))))
      (e₂ := PExpr.const 0) rfl
  rw [htp]
  rfl

/-- Any three collinear vectors `k1*u, k2*u, k3*u` have zero Gram determinant. -/
theorem gram3Det_collinear_zero (k1 k2 k3 : Int) (u : Vec3) :
    gram3Det (Vec3.smul k1 u) (Vec3.smul k2 u) (Vec3.smul k3 u) = 0 := by
  rw [gram3Det_eq_tripleProd_sq]
  unfold tripleProd Vec3.dot Vec3.cross Vec3.smul
  let env : Nat → Int
    | 0 => k1 | 1 => k2 | 2 => k3 | 3 => u.x | 4 => u.y | _ => u.z
  have htp :
      (k1 * u.x) * ((k2 * u.y) * (k3 * u.z) - (k2 * u.z) * (k3 * u.y)) +
      (k1 * u.y) * ((k2 * u.z) * (k3 * u.x) - (k2 * u.x) * (k3 * u.z)) +
      (k1 * u.z) * ((k2 * u.x) * (k3 * u.y) - (k2 * u.y) * (k3 * u.x)) = 0 :=
    poly_eq (env := env)
      (e₁ := PExpr.add (PExpr.add
        (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 3))
          (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 4)) (PExpr.mul (PExpr.var 2) (PExpr.var 5)))
                     (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 5)) (PExpr.mul (PExpr.var 2) (PExpr.var 4)))))
        (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 4))
          (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 5)) (PExpr.mul (PExpr.var 2) (PExpr.var 3)))
                     (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 2) (PExpr.var 5))))))
        (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 5))
          (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 2) (PExpr.var 4)))
                     (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 4)) (PExpr.mul (PExpr.var 2) (PExpr.var 3))))))
      (e₂ := PExpr.const 0) rfl
  rw [htp]
  rfl

/-! ## Part 2: 3-Step Spherical Loop Transport & Coplanar Zero-Holonomy Theorems -/

/-- Denominator-cleared 3-step Levi-Civita parallel transport around triangle `u -> v -> p -> u`. -/
def pt3LoopCleared (r : Int) (u v p w : Vec3) : Vec3 :=
  pt3Cleared r p u (pt3Cleared r v p (pt3Cleared r u v w))

/-- Total loop denominator scale `(r^2 + <u, v>)(r^2 + <v, p>)(r^2 + <p, u>)`. -/
def loopScale (r : Int) (u v p : Vec3) : Int :=
  (r * r + Vec3.dot u v) * (r * r + Vec3.dot v p) * (r * r + Vec3.dot p u)

/-- Linearity of `pt3Cleared` in the transported vector `w`: scalar multiplication. -/
theorem pt3Cleared_smul_w (r k : Int) (u v w : Vec3) :
    pt3Cleared r u v (Vec3.smul k w) = Vec3.smul k (pt3Cleared r u v w) := by
  unfold pt3Cleared
  rw [Vec3.dot_smul_right, Vec3.smul_sub, Vec3.smul_smul, Vec3.smul_smul, Vec3.smul_smul,
    int_mul_comm (r * r + Vec3.dot u v) k]

/-- Single step preserves any vector `n` orthogonal to the destination `v`. -/
theorem pt3Cleared_orth_step (r : Int) (u v n : Vec3) (hvn : Vec3.dot v n = 0) :
    pt3Cleared r u v n = Vec3.smul (r * r + Vec3.dot u v) n := by
  unfold pt3Cleared
  rw [hvn]
  apply Vec3.ext
  · change (r * r + Vec3.dot u v) * n.x - 0 * (u.x + v.x) = (r * r + Vec3.dot u v) * n.x
    rw [int_zero_mul, int_sub_zero]
  · change (r * r + Vec3.dot u v) * n.y - 0 * (u.y + v.y) = (r * r + Vec3.dot u v) * n.y
    rw [int_zero_mul, int_sub_zero]
  · change (r * r + Vec3.dot u v) * n.z - 0 * (u.z + v.z) = (r * r + Vec3.dot u v) * n.z
    rw [int_zero_mul, int_sub_zero]

/-- Universal coplanar normal zero-holonomy theorem: for ANY three vectors `u, v, p`
lying in the plane orthogonal to `n` (`<u, n> = <v, n> = <p, n> = 0`),
3-step Levi-Civita transport around `(u, v, p)` preserves `n` identically
with zero holonomy defect. -/
theorem coplanar_normal_zero_holonomy (r : Int) (u v p n : Vec3)
    (hun : Vec3.dot u n = 0) (hvn : Vec3.dot v n = 0) (hpn : Vec3.dot p n = 0) :
    pt3LoopCleared r u v p n = Vec3.smul (loopScale r u v p) n ∧
    Vec3.sub (pt3LoopCleared r u v p n) (Vec3.smul (loopScale r u v p) n) = Vec3.zero := by
  have h1 : pt3LoopCleared r u v p n = Vec3.smul (loopScale r u v p) n := by
    unfold pt3LoopCleared loopScale
    rw [pt3Cleared_orth_step r u v n hvn, pt3Cleared_smul_w,
      pt3Cleared_orth_step r v p n hpn, Vec3.smul_smul,
      pt3Cleared_smul_w, pt3Cleared_orth_step r p u n hun, Vec3.smul_smul]
  exact ⟨h1, by rw [h1, Vec3.sub_self]⟩

/-- Universal single-step equatorial in-plane tangent transport:
on the great circle `z = 0` of radius `r`, `pt3Cleared r (x1, y1, 0) (x2, y2, 0)`
carries the canonical in-plane tangent `(-y1, x1, 0)` to `(r^2 + <u1, u2>) * (-y2, x2, 0)`. -/
theorem pt3Cleared_xy_inplane_tangent (r x1 y1 x2 y2 : Int)
    (h1 : x1 * x1 + y1 * y1 = r * r) (h2 : x2 * x2 + y2 * y2 = r * r) :
    pt3Cleared r ⟨x1, y1, 0⟩ ⟨x2, y2, 0⟩ ⟨-y1, x1, 0⟩ =
      Vec3.smul (r * r + Vec3.dot ⟨x1, y1, 0⟩ ⟨x2, y2, 0⟩) ⟨-y2, x2, 0⟩ := by
  unfold pt3Cleared Vec3.dot Vec3.sub Vec3.smul Vec3.add
  apply Vec3.ext
  · change (r * r + (x1 * x2 + y1 * y2 + 0 * 0)) * (-y1) -
        (x2 * (-y1) + y2 * x1 + 0 * 0) * (x1 + x2) =
        (r * r + (x1 * x2 + y1 * y2 + 0 * 0)) * (-y2)
    have hdiff :
        ((r * r + (x1 * x2 + y1 * y2 + 0 * 0)) * (-y1) -
          (x2 * (-y1) + y2 * x1 + 0 * 0) * (x1 + x2)) -
        (r * r + (x1 * x2 + y1 * y2 + 0 * 0)) * (-y2) =
        (x1 * x1 + y1 * y1 - r * r) * (-y2) + (x2 * x2 + y2 * y2 - r * r) * y1 := by
      let env : Nat → Int | 0 => r | 1 => x1 | 2 => y1 | 3 => x2 | _ => y2
      exact poly_eq (env := env)
        (e₁ := PExpr.sub
          (PExpr.sub
            (PExpr.mul
              (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0))
                (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))) (PExpr.mul (PExpr.const 0) (PExpr.const 0))))
              (PExpr.neg (PExpr.var 2)))
            (PExpr.mul
              (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.neg (PExpr.var 2))) (PExpr.mul (PExpr.var 4) (PExpr.var 1))) (PExpr.mul (PExpr.const 0) (PExpr.const 0)))
              (PExpr.add (PExpr.var 1) (PExpr.var 3))))
          (PExpr.mul
            (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0))
              (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))) (PExpr.mul (PExpr.const 0) (PExpr.const 0))))
            (PExpr.neg (PExpr.var 4))))
        (e₂ := PExpr.add
          (PExpr.mul (PExpr.sub (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))) (PExpr.mul (PExpr.var 0) (PExpr.var 0))) (PExpr.neg (PExpr.var 4)))
          (PExpr.mul (PExpr.sub (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.var 3)) (PExpr.mul (PExpr.var 4) (PExpr.var 4))) (PExpr.mul (PExpr.var 0) (PExpr.var 0))) (PExpr.var 2)))
        rfl
    apply int_eq_of_sub_eq_zero
    rw [hdiff, h1, h2, int_sub_self, int_zero_mul, int_zero_mul, int_add_zero]
  · change (r * r + (x1 * x2 + y1 * y2 + 0 * 0)) * x1 -
        (x2 * (-y1) + y2 * x1 + 0 * 0) * (y1 + y2) =
        (r * r + (x1 * x2 + y1 * y2 + 0 * 0)) * x2
    have hdiff :
        ((r * r + (x1 * x2 + y1 * y2 + 0 * 0)) * x1 -
          (x2 * (-y1) + y2 * x1 + 0 * 0) * (y1 + y2)) -
        (r * r + (x1 * x2 + y1 * y2 + 0 * 0)) * x2 =
        (x1 * x1 + y1 * y1 - r * r) * x2 + (x2 * x2 + y2 * y2 - r * r) * (-x1) := by
      let env : Nat → Int | 0 => r | 1 => x1 | 2 => y1 | 3 => x2 | _ => y2
      exact poly_eq (env := env)
        (e₁ := PExpr.sub
          (PExpr.sub
            (PExpr.mul
              (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0))
                (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))) (PExpr.mul (PExpr.const 0) (PExpr.const 0))))
              (PExpr.var 1))
            (PExpr.mul
              (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.neg (PExpr.var 2))) (PExpr.mul (PExpr.var 4) (PExpr.var 1))) (PExpr.mul (PExpr.const 0) (PExpr.const 0)))
              (PExpr.add (PExpr.var 2) (PExpr.var 4))))
          (PExpr.mul
            (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0))
              (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))) (PExpr.mul (PExpr.const 0) (PExpr.const 0))))
            (PExpr.var 3)))
        (e₂ := PExpr.add
          (PExpr.mul (PExpr.sub (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))) (PExpr.mul (PExpr.var 0) (PExpr.var 0))) (PExpr.var 3))
          (PExpr.mul (PExpr.sub (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.var 3)) (PExpr.mul (PExpr.var 4) (PExpr.var 4))) (PExpr.mul (PExpr.var 0) (PExpr.var 0))) (PExpr.neg (PExpr.var 1))))
        rfl
    apply int_eq_of_sub_eq_zero
    rw [hdiff, h1, h2, int_sub_self, int_zero_mul, int_zero_mul, int_add_zero]
  · change (r * r + (x1 * x2 + y1 * y2 + 0 * 0)) * 0 -
        (x2 * (-y1) + y2 * x1 + 0 * 0) * (0 + 0) =
        (r * r + (x1 * x2 + y1 * y2 + 0 * 0)) * 0
    rw [int_mul_zero, int_add_zero, int_mul_zero, int_sub_zero]

/-- Complete universal great-circle zero-holonomy theorem on `z = 0`:
for ANY three points on the equatorial circle (`x_i^2 + y_i^2 = r^2`),
`gram3Det = 0`, the normal tangent `(0, 0, z)` has zero holonomy, AND
the in-plane tangent `(-y1, x1, 0)` has zero holonomy identically. -/
theorem coplanar_great_circle_zero_holonomy (r x1 y1 x2 y2 x3 y3 nz : Int)
    (h1 : x1 * x1 + y1 * y1 = r * r)
    (h2 : x2 * x2 + y2 * y2 = r * r)
    (h3 : x3 * x3 + y3 * y3 = r * r) :
    let u : Vec3 := ⟨x1, y1, 0⟩
    let v : Vec3 := ⟨x2, y2, 0⟩
    let p : Vec3 := ⟨x3, y3, 0⟩
    gram3Det u v p = 0 ∧
    pt3LoopCleared r u v p ⟨0, 0, nz⟩ = Vec3.smul (loopScale r u v p) ⟨0, 0, nz⟩ ∧
    pt3LoopCleared r u v p ⟨-y1, x1, 0⟩ = Vec3.smul (loopScale r u v p) ⟨-y1, x1, 0⟩ := by
  let u : Vec3 := ⟨x1, y1, 0⟩
  let v : Vec3 := ⟨x2, y2, 0⟩
  let p : Vec3 := ⟨x3, y3, 0⟩
  have hg : gram3Det u v p = 0 := gram3Det_xy_plane_zero x1 y1 x2 y2 x3 y3
  have hun : Vec3.dot u ⟨0, 0, nz⟩ = 0 := by
    change x1 * 0 + y1 * 0 + 0 * nz = 0
    rw [int_mul_zero, int_mul_zero, int_zero_mul]
    rfl
  have hvn : Vec3.dot v ⟨0, 0, nz⟩ = 0 := by
    change x2 * 0 + y2 * 0 + 0 * nz = 0
    rw [int_mul_zero, int_mul_zero, int_zero_mul]
    rfl
  have hpn : Vec3.dot p ⟨0, 0, nz⟩ = 0 := by
    change x3 * 0 + y3 * 0 + 0 * nz = 0
    rw [int_mul_zero, int_mul_zero, int_zero_mul]
    rfl
  have hnorm := (coplanar_normal_zero_holonomy r u v p ⟨0, 0, nz⟩ hun hvn hpn).1
  have hinplane : pt3LoopCleared r u v p ⟨-y1, x1, 0⟩ = Vec3.smul (loopScale r u v p) ⟨-y1, x1, 0⟩ := by
    unfold pt3LoopCleared loopScale
    rw [pt3Cleared_xy_inplane_tangent r x1 y1 x2 y2 h1 h2, pt3Cleared_smul_w,
      pt3Cleared_xy_inplane_tangent r x2 y2 x3 y3 h2 h3, Vec3.smul_smul,
      pt3Cleared_smul_w, pt3Cleared_xy_inplane_tangent r x3 y3 x1 y1 h3 h1, Vec3.smul_smul]
  exact ⟨hg, hnorm, hinplane⟩

/-! ## Part 3: Exact Octant, Rational Triangle, & Coplanar Null Witnesses -/

def e1 : Vec3 := ⟨1, 0, 0⟩
def e2 : Vec3 := ⟨0, 1, 0⟩
def e3 : Vec3 := ⟨0, 0, 1⟩

/-- Exact octant triangle witness: `det G = 1`, `90 deg` holonomy rotation
`(0, 1, 0) -> (0, 0, 1)`, orthogonal (`<w0, w3> = 0`), and `||(Pi - I)w||^2 = 2`. -/
theorem witness_gi2_octant :
    gram3Det e1 e2 e3 = 1 ∧
    loopScale 1 e1 e2 e3 = 1 ∧
    pt3LoopCleared 1 e1 e2 e3 e2 = e3 ∧
    Vec3.dot e2 (pt3LoopCleared 1 e1 e2 e3 e2) = 0 ∧
    Vec3.normSq (Vec3.sub (pt3LoopCleared 1 e1 e2 e3 e2) e2) = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact rational spherical triangle witness:
`u = (1, 0, 0) = (5, 0, 0)/5`, `v = (3/5, 4/5, 0) = (3, 4, 0)/5`,
`p = (0, 3/5, 4/5) = (0, 3, 4)/5`, tangent `w = (0, 1, 0)`:
- Normalized Gram determinant `det G = 6400 / 15625 = 256 / 625`
- Loop scale `37000`, transported vector `(0, 30600, 20800)` (tangent to `u`, exact norm `37000`)
- Normalized squared holonomy `hol^2 = 64 / 185 > 0`. -/
def triU : Vec3 := ⟨5, 0, 0⟩
def triV : Vec3 := ⟨3, 4, 0⟩
def triP : Vec3 := ⟨0, 3, 4⟩
def triW : Vec3 := ⟨0, 1, 0⟩

theorem witness_gi2_rational_triangle :
    let wLoop := pt3LoopCleared 5 triU triV triP triW
    let sc := loopScale 5 triU triV triP
    let diff := Vec3.sub wLoop (Vec3.smul sc triW)
    RatZ.equiv (RatZ.mkPos (gram3Det triU triV triP) 15624) (RatZ.mkPos 256 624) ∧
    sc = 37000 ∧
    wLoop = ⟨0, 30600, 20800⟩ ∧
    Vec3.dot wLoop triU = 0 ∧
    Vec3.normSq wLoop = sc * sc ∧
    RatZ.equiv (RatZ.mkPos (Vec3.normSq diff) (37000 * 37000 - 1)) (RatZ.mkPos 64 184) ∧
    RatZ.lt (RatZ.ofInt 0) (RatZ.mkPos 64 184) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, int_pos_of_nat_succ 63⟩

/-- Exact coplanar great-circle null witness: `p_flat = (-3/5, 4/5, 0)` gives
`det G = 0` and exact `0` loop holonomy. -/
theorem witness_gi2_coplanar_null :
    let pFlat : Vec3 := ⟨-3, 4, 0⟩
    gram3Det triU triV pFlat = 0 ∧
    Vec3.sub (pt3LoopCleared 5 triU triV pFlat triW)
             (Vec3.smul (loopScale 5 triU triV pFlat) triW) = Vec3.zero :=
  ⟨rfl, rfl⟩

/-! ## Part 4: Honest 1D Radial & 2D Coplanar Non-Commutativity Obstruction Walls -/

/-- Explicit 1D affine/radial maps `f(x) = 2x + 1` and `g(x) = 3x + 1`. -/
def affineF (x : Int) : Int := 2 * x + 1
def affineG (x : Int) : Int := 3 * x + 1

/-- Honest 1D radial non-commutativity wall:
for EVERY `x : Int` and EVERY ray direction `u : Vec3`,
1. `(f o g)(x) - (g o f)(x) = -1 ≠ 0` (strictly non-commuting 1D maps),
2. yet both the radial trajectory `(x*u, f(x)*u, g(x)*u)` and the normalized angular
   trajectory `(u, u, u)` have Gram determinant `gram3Det = 0` identically. -/
theorem wall_gi2_1d_radial_noncommutativity (x : Int) (u : Vec3) :
    affineF (affineG x) - affineG (affineF x) = -1 ∧
    affineF (affineG x) ≠ affineG (affineF x) ∧
    gram3Det (Vec3.smul x u) (Vec3.smul (affineF x) u) (Vec3.smul (affineG x) u) = 0 ∧
    gram3Det u u u = 0 := by
  have hcomm : affineF (affineG x) - affineG (affineF x) = -1 := by
    unfold affineF affineG
    let env : Nat → Int | _ => x
    exact poly_eq (env := env)
      (e₁ := PExpr.sub (PExpr.add (PExpr.mul (PExpr.const 2) (PExpr.add (PExpr.mul (PExpr.const 3) (PExpr.var 0)) (PExpr.const 1))) (PExpr.const 1))
                       (PExpr.add (PExpr.mul (PExpr.const 3) (PExpr.add (PExpr.mul (PExpr.const 2) (PExpr.var 0)) (PExpr.const 1))) (PExpr.const 1)))
      (e₂ := PExpr.const (-1)) rfl
  have hne : affineF (affineG x) ≠ affineG (affineF x) := by
    intro heq
    have h0 := int_sub_eq_zero_of_eq heq
    rw [hcomm] at h0
    exact Int.noConfusion h0
  have hgu : gram3Det u u u = 0 := by
    have h1 := gram3Det_collinear_zero 1 1 1 u
    have hu1 : Vec3.smul 1 u = u :=
      Vec3.ext (int_one_mul u.x) (int_one_mul u.y) (int_one_mul u.z)
    rw [hu1] at h1
    exact h1
  exact ⟨hcomm, hne, gram3Det_collinear_zero x (affineF x) (affineG x) u, hgu⟩

/-- Companion 2D coplanar rotation-vs-scaling obstruction:
in the `xy`-plane, `R_xy = (1/5)[[3,-4,0],[4,3,0],[0,0,5]]` and `D_xy = diag(2,1,1)`
applied to `e1 = (1,0,0)` produce non-collinear outputs `(6,8,0)` and `(6,4,0)`
(`cross = (0,0,-24) ≠ 0`, proving distinct normalized directions on `S^1`),
while `gram3Det = 0` identically for the planar triple. -/
theorem wall_gi2_2d_coplanar_scaling_vs_rotation :
    let dXY : Mat3 := ⟨⟨2, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩
    let hBA := matSO3.mulVec (dXY.mulVec e1)
    let hAB := dXY.mulVec (matSO3.mulVec e1)
    hBA = ⟨6, 8, 0⟩ ∧
    hAB = ⟨6, 4, 0⟩ ∧
    Vec3.cross hBA hAB = ⟨0, 0, -24⟩ ∧
    Vec3.cross hBA hAB ≠ Vec3.zero ∧
    gram3Det e1 (dXY.mulVec e1) hBA = 0 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  intro h
  have hz : (-24 : Int) = 0 := congrArg Vec3.z h
  exact Int.noConfusion hz

end GeodesicInterp
