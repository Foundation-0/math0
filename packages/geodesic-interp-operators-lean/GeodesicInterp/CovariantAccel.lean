/-
SPDX-License-Identifier: Apache-2.0

Constant-speed spherical geodesics: universal flat-chord radial contamination,
spurious flat second-difference centripetal artifact, exact zero Levi-Civita
covariant acceleration, and the exact Pythagorean witness.

Every theorem in this module depends on literally [] axioms.
-/

import GeodesicInterp.ParallelTransport

namespace GeodesicInterp

/-! ## Part 1: Universal Constant-Speed Planar Geodesic Theorems -/

/-- (a) Universal flat-chord radial contamination on a great circle of radius `r`:
for `u0 = (r, 0, 0)` and `u1 = (c, s, 0)` with `c^2 + s^2 = r^2`:
1. Radial contamination `<u1 - u0, u0> = r * (c - r)` (strictly negative when `0 < r` and `c < r`),
2. Chord squared norm `||u1 - u0||^2 = 2 * r * (r - c)`,
3. Exact radial energy ratio `2 * <u1 - u0, u0>^2 = r * (r - c) * ||u1 - u0||^2`. -/
theorem geodesic_flat_chord_contamination (r c s : Int)
    (hcirc : c * c + s * s = r * r) :
    let u0 : Vec3 := ⟨r, 0, 0⟩
    let u1 : Vec3 := ⟨c, s, 0⟩
    let chord := Vec3.sub u1 u0
    Vec3.dot chord u0 = r * (c - r) ∧
    Vec3.normSq chord = 2 * r * (r - c) ∧
    2 * (Vec3.dot chord u0 * Vec3.dot chord u0) = r * (r - c) * Vec3.normSq chord := by
  have h1 : Vec3.dot (Vec3.sub ⟨c, s, 0⟩ ⟨r, 0, 0⟩) ⟨r, 0, 0⟩ = r * (c - r) := by
    unfold Vec3.dot Vec3.sub
    let env : Nat → Int | 0 => r | 1 => c | _ => s
    exact poly_eq (env := env)
      (e₁ := PExpr.add (PExpr.add (PExpr.mul (PExpr.sub (PExpr.var 1) (PExpr.var 0)) (PExpr.var 0))
                                  (PExpr.mul (PExpr.sub (PExpr.var 2) (PExpr.const 0)) (PExpr.const 0)))
                       (PExpr.mul (PExpr.sub (PExpr.const 0) (PExpr.const 0)) (PExpr.const 0)))
      (e₂ := PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 1) (PExpr.var 0))) rfl
  have h2 : Vec3.normSq (Vec3.sub ⟨c, s, 0⟩ ⟨r, 0, 0⟩) = 2 * r * (r - c) := by
    unfold Vec3.normSq Vec3.dot Vec3.sub
    have hdiff : ((c - r) * (c - r) + (s - 0) * (s - 0) + (0 - 0) * (0 - 0)) - 2 * r * (r - c) =
        c * c + s * s - r * r := by
      let env : Nat → Int | 0 => r | 1 => c | _ => s
      exact poly_eq (env := env)
        (e₁ := PExpr.sub
          (PExpr.add (PExpr.add (PExpr.mul (PExpr.sub (PExpr.var 1) (PExpr.var 0)) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
                                (PExpr.mul (PExpr.sub (PExpr.var 2) (PExpr.const 0)) (PExpr.sub (PExpr.var 2) (PExpr.const 0))))
                     (PExpr.mul (PExpr.sub (PExpr.const 0) (PExpr.const 0)) (PExpr.sub (PExpr.const 0) (PExpr.const 0))))
          (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 0)) (PExpr.sub (PExpr.var 0) (PExpr.var 1))))
        (e₂ := PExpr.sub (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2)))
                         (PExpr.mul (PExpr.var 0) (PExpr.var 0))) rfl
    apply int_eq_of_sub_eq_zero
    rw [hdiff, hcirc, int_sub_self]
  have h3 : 2 * (Vec3.dot (Vec3.sub ⟨c, s, 0⟩ ⟨r, 0, 0⟩) ⟨r, 0, 0⟩ *
      Vec3.dot (Vec3.sub ⟨c, s, 0⟩ ⟨r, 0, 0⟩) ⟨r, 0, 0⟩) =
      r * (r - c) * Vec3.normSq (Vec3.sub ⟨c, s, 0⟩ ⟨r, 0, 0⟩) := by
    rw [h1, h2]
    let env : Nat → Int | 0 => r | _ => c
    exact poly_eq (env := env)
      (e₁ := PExpr.mul (PExpr.const 2) (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
                                                   (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))))
      (e₂ := PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
                       (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 0)) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))) rfl
  exact ⟨h1, h2, h3⟩

/-- Strict negativity of flat-chord radial contamination when `0 < r` and `c < r`. -/
theorem geodesic_flat_chord_strictly_negative (r c s : Int)
    (hcirc : c * c + s * s = r * r) (hr : 0 < r) (hcr : c < r) :
    Vec3.dot (Vec3.sub ⟨c, s, 0⟩ ⟨r, 0, 0⟩) ⟨r, 0, 0⟩ < 0 := by
  rw [(geodesic_flat_chord_contamination r c s hcirc).1]
  have hpos : 0 < r * (r - c) := int_pos_mul_pos hr (int_sub_pos_of_lt hcr)
  apply int_lt_of_sub_pos
  have heq : 0 - r * (c - r) = r * (r - c) := by
    let env : Nat → Int | 0 => r | _ => c
    exact poly_eq (env := env)
      (e₁ := PExpr.sub (PExpr.const 0) (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 1) (PExpr.var 0))))
      (e₂ := PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 0) (PExpr.var 1))) rfl
  rw [heq]
  exact hpos

/-- (b1) Universal flat second-difference squared norm on ANY constant-speed geodesic triple
`w0, w1, w2` of radius `r` (`||w1||^2 = r^2`) satisfying the spherical midpoint law
`r * (w0 + w2) = 2 * c * w1`:
1. `r * (w2 - 2 w1 + w0) = 2 * (c - r) * w1` (purely centripetal along `w1`),
2. `||w2 - 2 w1 + w0||^2 = 4 * (r - c)^2` (strictly positive whenever `c < r`)! -/
theorem geodesic_flat_d2_normSq_universal (r c : Int) (w0 w1 w2 : Vec3)
    (hr : 0 < r) (hw1 : Vec3.normSq w1 = r * r)
    (hmid : Vec3.smul r (Vec3.add w0 w2) = Vec3.smul (2 * c) w1) :
    let d2 := Vec3.sub (Vec3.sub w2 w1) (Vec3.sub w1 w0)
    Vec3.smul r d2 = Vec3.smul (2 * (c - r)) w1 ∧
    Vec3.normSq d2 = 4 * (r - c) * (r - c) := by
  let d2 := Vec3.sub (Vec3.sub w2 w1) (Vec3.sub w1 w0)
  have hd2_eq : d2 = Vec3.sub (Vec3.add w0 w2) (Vec3.smul 2 w1) := by
    unfold d2 Vec3.sub Vec3.add Vec3.smul
    apply Vec3.ext
    · let env : Nat → Int | 0 => w0.x | 1 => w1.x | _ => w2.x
      exact poly_eq (env := env)
        (e₁ := PExpr.sub (PExpr.sub (PExpr.var 2) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
        (e₂ := PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.const 2) (PExpr.var 1))) rfl
    · let env : Nat → Int | 0 => w0.y | 1 => w1.y | _ => w2.y
      exact poly_eq (env := env)
        (e₁ := PExpr.sub (PExpr.sub (PExpr.var 2) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
        (e₂ := PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.const 2) (PExpr.var 1))) rfl
    · let env : Nat → Int | 0 => w0.z | 1 => w1.z | _ => w2.z
      exact poly_eq (env := env)
        (e₁ := PExpr.sub (PExpr.sub (PExpr.var 2) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
        (e₂ := PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.const 2) (PExpr.var 1))) rfl
  have hcent : Vec3.smul r d2 = Vec3.smul (2 * (c - r)) w1 := by
    rw [hd2_eq, Vec3.smul_sub, hmid, Vec3.smul_smul]
    apply Vec3.ext
    · change (2 * c) * w1.x - (r * 2) * w1.x = 2 * (c - r) * w1.x
      let env : Nat → Int | 0 => r | 1 => c | _ => w1.x
      exact poly_eq (env := env)
        (e₁ := PExpr.sub (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 1)) (PExpr.var 2))
                         (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.const 2)) (PExpr.var 2)))
        (e₂ := PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0))) (PExpr.var 2)) rfl
    · change (2 * c) * w1.y - (r * 2) * w1.y = 2 * (c - r) * w1.y
      let env : Nat → Int | 0 => r | 1 => c | _ => w1.y
      exact poly_eq (env := env)
        (e₁ := PExpr.sub (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 1)) (PExpr.var 2))
                         (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.const 2)) (PExpr.var 2)))
        (e₂ := PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0))) (PExpr.var 2)) rfl
    · change (2 * c) * w1.z - (r * 2) * w1.z = 2 * (c - r) * w1.z
      let env : Nat → Int | 0 => r | 1 => c | _ => w1.z
      exact poly_eq (env := env)
        (e₁ := PExpr.sub (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 1)) (PExpr.var 2))
                         (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.const 2)) (PExpr.var 2)))
        (e₂ := PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0))) (PExpr.var 2)) rfl
  have hnorm_scaled : (r * r) * Vec3.normSq d2 = (r * r) * (4 * (r - c) * (r - c)) := by
    calc
      (r * r) * Vec3.normSq d2 = Vec3.normSq (Vec3.smul r d2) := (Vec3.normSq_smul r d2).symm
      _ = Vec3.normSq (Vec3.smul (2 * (c - r)) w1) := by rw [hcent]
      _ = (2 * (c - r)) * (2 * (c - r)) * Vec3.normSq w1 := Vec3.normSq_smul (2 * (c - r)) w1
      _ = (2 * (c - r)) * (2 * (c - r)) * (r * r) := by rw [hw1]
      _ = (r * r) * (4 * (r - c) * (r - c)) := by
        let env : Nat → Int | 0 => r | _ => c
        exact poly_eq (env := env)
          (e₁ := PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
                                      (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0))))
                           (PExpr.mul (PExpr.var 0) (PExpr.var 0)))
          (e₂ := PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0))
                           (PExpr.mul (PExpr.mul (PExpr.const 4) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
                                      (PExpr.sub (PExpr.var 0) (PExpr.var 1)))) rfl
  have hnorm : Vec3.normSq d2 = 4 * (r - c) * (r - c) :=
    int_mul_left_cancel_of_pos (int_pos_mul_pos hr hr) hnorm_scaled
  exact ⟨hcent, hnorm⟩

/-- Strict positivity of `4 * (r - c)^2` whenever `c < r`. -/
theorem geodesic_flat_d2_strictly_pos (r c : Int) (hcr : c < r) :
    0 < 4 * (r - c) * (r - c) := by
  have hd : 0 < r - c := int_sub_pos_of_lt hcr
  have h4 : (0 : Int) < 4 := int_pos_of_nat_succ 3
  exact int_pos_mul_pos (int_pos_mul_pos h4 hd) hd

/-- (b2) Explicit integer 2-step planar geodesic `(r^2, 0, 0) -> (r*c, r*s, 0) -> (c^2 - s^2, 2*c*s, 0)`
at radius `R = r^2` for any `(r, c, s)` with `c^2 + s^2 = r^2`:
1. All three points lie on the sphere of radius `r^2` with constant step `<u0, u1> = <u1, u2> = r^3 * c`,
2. Flat second difference `u2 - 2 u1 + u0 = 2 * (c - r) * (c, s, 0)` is purely centripetal,
3. Squared norm `||u2 - 2 u1 + u0||^2 = 4 * r^2 * (r - c)^2`. -/
theorem geodesic_2step_planar_explicit (r c s : Int)
    (hcirc : c * c + s * s = r * r) :
    let u0 : Vec3 := ⟨r * r, 0, 0⟩
    let u1 : Vec3 := ⟨r * c, r * s, 0⟩
    let u2 : Vec3 := ⟨c * c - s * s, 2 * c * s, 0⟩
    let d2 := Vec3.sub (Vec3.sub u2 u1) (Vec3.sub u1 u0)
    Vec3.normSq u0 = (r * r) * (r * r) ∧
    Vec3.normSq u1 = (r * r) * (r * r) ∧
    Vec3.normSq u2 = (r * r) * (r * r) ∧
    Vec3.dot u0 u1 = r * r * r * c ∧
    Vec3.dot u1 u2 = r * r * r * c ∧
    d2 = Vec3.smul (2 * (c - r)) ⟨c, s, 0⟩ ∧
    Vec3.normSq d2 = 4 * r * r * (r - c) * (r - c) := by
  let u0 : Vec3 := ⟨r * r, 0, 0⟩
  let u1 : Vec3 := ⟨r * c, r * s, 0⟩
  let u2 : Vec3 := ⟨c * c - s * s, 2 * c * s, 0⟩
  let d2 := Vec3.sub (Vec3.sub u2 u1) (Vec3.sub u1 u0)
  have hu0 : Vec3.normSq u0 = (r * r) * (r * r) := by
    unfold u0 Vec3.normSq Vec3.dot
    rw [int_mul_zero, int_add_zero, int_add_zero]
  have hu1 : Vec3.normSq u1 = (r * r) * (r * r) := by
    unfold u1 Vec3.normSq Vec3.dot
    have heq : (r * c) * (r * c) + (r * s) * (r * s) + 0 * 0 = (r * r) * (c * c + s * s) := by
      let env : Nat → Int | 0 => r | 1 => c | _ => s
      exact poly_eq (env := env)
        (e₁ := PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
                                    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 2))))
                         (PExpr.mul (PExpr.const 0) (PExpr.const 0)))
        (e₂ := PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0))
                         (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2)))) rfl
    rw [heq, hcirc]
  have hu2 : Vec3.normSq u2 = (r * r) * (r * r) := by
    unfold u2 Vec3.normSq Vec3.dot
    have heq : (c * c - s * s) * (c * c - s * s) + (2 * c * s) * (2 * c * s) + 0 * 0 =
        (c * c + s * s) * (c * c + s * s) := by
      let env : Nat → Int | 0 => c | _ => s
      exact poly_eq (env := env)
        (e₁ := PExpr.add (PExpr.add
          (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
                     (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1))))
          (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 0)) (PExpr.var 1))
                     (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 0)) (PExpr.var 1))))
          (PExpr.mul (PExpr.const 0) (PExpr.const 0)))
        (e₂ := PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
                         (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))) rfl
    rw [heq, hcirc]
  have h01 : Vec3.dot u0 u1 = r * r * r * c := by
    unfold u0 u1 Vec3.dot
    let env : Nat → Int | 0 => r | 1 => c | _ => s
    exact poly_eq (env := env)
      (e₁ := PExpr.add (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
                                  (PExpr.mul (PExpr.const 0) (PExpr.mul (PExpr.var 0) (PExpr.var 2))))
                       (PExpr.mul (PExpr.const 0) (PExpr.const 0)))
      (e₂ := PExpr.mul (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 0)) (PExpr.var 1)) rfl
  have h12 : Vec3.dot u1 u2 = r * r * r * c := by
    unfold u1 u2 Vec3.dot
    have heq : (r * c) * (c * c - s * s) + (r * s) * (2 * c * s) + 0 * 0 = (r * c) * (c * c + s * s) := by
      let env : Nat → Int | 0 => r | 1 => c | _ => s
      exact poly_eq (env := env)
        (e₁ := PExpr.add (PExpr.add
          (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
          (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 1)) (PExpr.var 2))))
          (PExpr.mul (PExpr.const 0) (PExpr.const 0)))
        (e₂ := PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2)))) rfl
    rw [heq, hcirc]
    let env : Nat → Int | 0 => r | _ => c
    exact poly_eq (env := env)
      (e₁ := PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 0)))
      (e₂ := PExpr.mul (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 0)) (PExpr.var 1)) rfl
  have hd2 : d2 = Vec3.smul (2 * (c - r)) ⟨c, s, 0⟩ := by
    unfold d2 u0 u1 u2 Vec3.sub Vec3.smul
    apply Vec3.ext
    · change ((c * c - s * s) - r * c) - (r * c - r * r) = 2 * (c - r) * c
      have hdiff : (((c * c - s * s) - r * c) - (r * c - r * r)) - 2 * (c - r) * c =
          r * r - (c * c + s * s) := by
        let env : Nat → Int | 0 => r | 1 => c | _ => s
        exact poly_eq (env := env)
          (e₁ := PExpr.sub (PExpr.sub (PExpr.sub (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))) (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
                                      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 0))))
                           (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0))) (PExpr.var 1)))
          (e₂ := PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2)))) rfl
      apply int_eq_of_sub_eq_zero
      rw [hdiff, hcirc, int_sub_self]
    · change (2 * c * s - r * s) - (r * s - 0) = 2 * (c - r) * s
      let env : Nat → Int | 0 => r | 1 => c | _ => s
      exact poly_eq (env := env)
        (e₁ := PExpr.sub (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.var 1)) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
                         (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.const 0)))
        (e₂ := PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0))) (PExpr.var 2)) rfl
    · change (0 - 0) - (0 - 0) = 2 * (c - r) * 0
      rw [int_mul_zero]
      rfl
  have hd2_norm : Vec3.normSq d2 = 4 * r * r * (r - c) * (r - c) := by
    rw [hd2, Vec3.normSq_smul]
    have hcs : Vec3.normSq ⟨c, s, 0⟩ = r * r := by
      unfold Vec3.normSq Vec3.dot
      rw [int_mul_zero, int_add_zero]
      exact hcirc
    rw [hcs]
    let env : Nat → Int | 0 => r | _ => c
    exact poly_eq (env := env)
      (e₁ := PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
                                  (PExpr.mul (PExpr.const 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0))))
                       (PExpr.mul (PExpr.var 0) (PExpr.var 0)))
      (e₂ := PExpr.mul (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.const 4) (PExpr.var 0)) (PExpr.var 0))
                                  (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
                       (PExpr.sub (PExpr.var 0) (PExpr.var 1))) rfl
  exact ⟨hu0, hu1, hu2, h01, h12, hd2, hd2_norm⟩

/-- (c) Universal zero covariant acceleration theorem for constant-speed planar geodesics:
for ANY planar rotation step `(c, s)` (`c^2 + s^2 = r^2`) advancing `u0 = (r, 0, 0)` to
`u1 = (c, s, 0)` with consecutive tangent velocities `v0 = (0, r, 0)` and `v1 = (-s, c, 0)`:
1. `v0` is tangent to `u0`, `v1` is tangent to `u1`, both have squared norm `r^2`,
2. Exact Levi-Civita parallel transport carries `v0` identically onto `(r^2 + <u0, u1>) * v1`,
3. Covariant acceleration `(r^2 + <u0, u1>) * v1 - pt3Cleared r u0 u1 v0 = (0, 0, 0)` identically! -/
theorem geodesic_covariant_accel_zero (r c s : Int)
    (hcirc : c * c + s * s = r * r) :
    let u0 : Vec3 := ⟨r, 0, 0⟩
    let u1 : Vec3 := ⟨c, s, 0⟩
    let v0 : Vec3 := ⟨0, r, 0⟩
    let v1 : Vec3 := ⟨-s, c, 0⟩
    Vec3.dot u0 v0 = 0 ∧ Vec3.dot u1 v1 = 0 ∧
    Vec3.normSq v0 = r * r ∧ Vec3.normSq v1 = r * r ∧
    Vec3.sub (Vec3.smul (r * r + Vec3.dot u0 u1) v1) (pt3Cleared r u0 u1 v0) = Vec3.zero := by
  let u0 : Vec3 := ⟨r, 0, 0⟩
  let u1 : Vec3 := ⟨c, s, 0⟩
  let v0 : Vec3 := ⟨0, r, 0⟩
  let v1 : Vec3 := ⟨-s, c, 0⟩
  have h0 : Vec3.dot u0 v0 = 0 := by
    change r * 0 + 0 * r + 0 * 0 = 0
    rw [int_mul_zero, int_zero_mul]
    rfl
  have h1 : Vec3.dot u1 v1 = 0 := by
    change c * (-s) + s * c + 0 * 0 = 0
    rw [int_mul_neg, int_mul_comm s c, int_neg_add, int_mul_zero, int_add_zero]
  have hn0 : Vec3.normSq v0 = r * r := by
    change 0 * 0 + r * r + 0 * 0 = r * r
    rw [int_zero_mul, int_zero_add, int_add_zero]
  have hn1 : Vec3.normSq v1 = r * r := by
    change (-s) * (-s) + c * c + 0 * 0 = r * r
    rw [int_neg_mul_neg, int_mul_zero, int_add_zero, int_add_comm]
    exact hcirc
  have hpt : pt3Cleared r u0 u1 v0 = Vec3.smul (r * r + Vec3.dot u0 u1) v1 := by
    unfold u0 u1 v0 v1 pt3Cleared Vec3.dot Vec3.sub Vec3.smul Vec3.add
    apply Vec3.ext
    · change (r * r + (r * c + 0 * s + 0 * 0)) * 0 - (c * 0 + s * r + 0 * 0) * (r + c) =
          (r * r + (r * c + 0 * s + 0 * 0)) * (-s)
      let env : Nat → Int | 0 => r | 1 => c | _ => s
      exact poly_eq (env := env)
        (e₁ := PExpr.sub
          (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.const 0) (PExpr.var 2))) (PExpr.mul (PExpr.const 0) (PExpr.const 0)))) (PExpr.const 0))
          (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.const 0)) (PExpr.mul (PExpr.var 2) (PExpr.var 0))) (PExpr.mul (PExpr.const 0) (PExpr.const 0))) (PExpr.add (PExpr.var 0) (PExpr.var 1))))
        (e₂ := PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.const 0) (PExpr.var 2))) (PExpr.mul (PExpr.const 0) (PExpr.const 0)))) (PExpr.neg (PExpr.var 2)))
        rfl
    · change (r * r + (r * c + 0 * s + 0 * 0)) * r - (c * 0 + s * r + 0 * 0) * (0 + s) =
          (r * r + (r * c + 0 * s + 0 * 0)) * c
      have hdiff : ((r * r + (r * c + 0 * s + 0 * 0)) * r - (c * 0 + s * r + 0 * 0) * (0 + s)) -
          (r * r + (r * c + 0 * s + 0 * 0)) * c = r * (r * r - (c * c + s * s)) := by
        let env : Nat → Int | 0 => r | 1 => c | _ => s
        exact poly_eq (env := env)
          (e₁ := PExpr.sub
            (PExpr.sub
              (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.const 0) (PExpr.var 2))) (PExpr.mul (PExpr.const 0) (PExpr.const 0)))) (PExpr.var 0))
              (PExpr.mul (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.const 0)) (PExpr.mul (PExpr.var 2) (PExpr.var 0))) (PExpr.mul (PExpr.const 0) (PExpr.const 0))) (PExpr.add (PExpr.const 0) (PExpr.var 2))))
            (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.const 0) (PExpr.var 2))) (PExpr.mul (PExpr.const 0) (PExpr.const 0)))) (PExpr.var 1)))
          (e₂ := PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))) rfl
      apply int_eq_of_sub_eq_zero
      rw [hdiff, hcirc, int_sub_self, int_mul_zero]
    · change (r * r + (r * c + 0 * s + 0 * 0)) * 0 - (c * 0 + s * r + 0 * 0) * (0 + 0) =
          (r * r + (r * c + 0 * s + 0 * 0)) * 0
      rw [int_mul_zero, int_add_zero, int_mul_zero, int_sub_zero]
  exact ⟨h0, h1, hn0, hn1, by rw [hpt, Vec3.sub_self]⟩

/-! ## Part 2: Exact Pythagorean Witness `(1,0,0) -> (3/5,4/5,0) -> (-7/25,24/25,0)` -/

def pythH0 : Vec3 := ⟨25, 0, 0⟩
def pythH1 : Vec3 := ⟨15, 20, 0⟩
def pythH2 : Vec3 := ⟨-7, 24, 0⟩
def pythV0 : Vec3 := ⟨0, 5, 0⟩
def pythV1 : Vec3 := ⟨-4, 3, 0⟩

/-- Exact Pythagorean constant-speed geodesic witness (`r = 5, c = 3, s = 4`):
- Constant step `<h0, h1> = <h1, h2> = 3/5`,
- Flat chord radial contamination `= -2/5` (`1/5` of chord energy),
- Flat second difference `= (-4/5) * h1` with squared norm `= 16/25`,
- Exact Levi-Civita covariant acceleration `= (0, 0, 0)` (`0/1`). -/
theorem witness_gi3_pythagorean_geodesic :
    let chord01 := Vec3.sub pythH1 pythH0
    let chord12 := Vec3.sub pythH2 pythH1
    let flatD2 := Vec3.sub chord12 chord01
    Vec3.normSq pythH0 = 625 ∧ Vec3.normSq pythH1 = 625 ∧ Vec3.normSq pythH2 = 625 ∧
    RatZ.equiv (RatZ.mkPos (Vec3.dot pythH0 pythH1) 624) (RatZ.mkPos 3 4) ∧
    RatZ.equiv (RatZ.mkPos (Vec3.dot pythH1 pythH2) 624) (RatZ.mkPos 3 4) ∧
    RatZ.equiv (RatZ.mkPos (Vec3.dot chord01 pythH0) 624) (RatZ.mkPos (-2) 4) ∧
    Vec3.normSq chord01 = 500 ∧
    RatZ.equiv (RatZ.mkPos (Vec3.dot chord01 pythH0 * Vec3.dot chord01 pythH0) 312499)
               (RatZ.mkPos 1 4) ∧
    Vec3.smul 5 flatD2 = Vec3.smul (-4) pythH1 ∧
    RatZ.equiv (RatZ.mkPos (Vec3.normSq flatD2) 624) (RatZ.mkPos 16 24) ∧
    Vec3.sub (Vec3.smul (25 + Vec3.dot ⟨5, 0, 0⟩ ⟨3, 4, 0⟩) pythV1)
             (pt3Cleared 5 ⟨5, 0, 0⟩ ⟨3, 4, 0⟩ pythV0) = Vec3.zero :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end GeodesicInterp
