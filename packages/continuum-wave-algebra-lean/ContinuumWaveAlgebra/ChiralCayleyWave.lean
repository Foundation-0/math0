/-
SPDX-License-Identifier: Apache-2.0

Theorem Suite 3: Chiral SO(3) vs Reflection O(3) Wave Invariance & Obstruction.

Proves (Pure-Init Lean 4.36.0, literal [] axioms, zero Mathlib, zero sorry):
  1. Universal Scaled-Orthogonal Matrix Dichotomy: every integer 3x3 matrix M
     with M^T M = s^2 I_3 satisfies (det M)^2 = s^6, hence either
       det M = +s^3 (proper rotation Q = (1/s) M in SO(3))  or
       det M = -s^3 (improper reflection / rotoreflection R = (1/s) M in O(3)\SO(3)).
  2. Universal Gram, Pairwise-Distance, and 3D Cayley–Menger Invariance:
     for ALL M with M^T M = s^2 I_3 (both proper SO(3) and improper O(3)\SO(3)):
       (M u) · (M v) = s^2 (u · v),
       ||M x_i - M x_j||^2 = s^2 ||x_i - x_j||^2,
       CM(x_0, x_1, x_2, x_3) = 8 * (det[x_1 - x_0, x_2 - x_0, x_3 - x_0])^2,
       CM(M x_0, M x_1, M x_2, M x_3) = s^6 * CM(x_0, x_1, x_2, x_3)
     (exact equality in RatZ after dividing by s).
  3. Universal Chiral Preservation vs Sign-Flip Obstruction:
     - Proper SO(3) pulses preserve the 3x3 triple-product determinant exactly:
         det[Q x_1, Q x_2, Q x_3] = +det[x_1, x_2, x_3]
       for ALL pulses t : Nat (det Q^t = +1).
     - Improper O(3)\SO(3) pulses strictly invert the triple-product determinant:
         det[R x_1, R x_2, R x_3] = -det[x_1, x_2, x_3]
       (strict sign inversion on every non-degenerate chiral frame and every odd pulse).
  4. Universal Parametric Rational Families:
     - Every 3D Euler–Rodrigues / Cayley matrix M(a, b, c, d) with s = a^2+b^2+c^2+d^2
       satisfies M^T M = s^2 I_3 and det M = +s^3 (all a, b, c, d : Int).
     - Every 3D Householder reflection H(u, v, w) = r I_3 - 2 n n^T with r = u^2+v^2+w^2
       satisfies H^T = H, H^T H = r^2 I_3, and det H = -r^3 (all u, v, w : Int).
  5. Concrete Pythagorean Rational Witnesses:
     Q_7 = (1/7) M(1, 1, 2, 1) in SO(3) vs R_9 = (1/9) H(1, 2, 2) in O(3)\SO(3)
     acting on chiral frame x_1=(1,0,0), x_2=(0,2,1), x_3=(1,-1,3) (det = +7,
     CM = 392): identical Gram & Cayley–Menger invariants, +7 vs -7 chirality.
-/

import ContinuumWaveAlgebra.MatrixAlgebra

namespace ContinuumWaveAlgebra
namespace ChiralCayleyWave

open RingExpr

private def env4 (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | _ => 0

private def env6 (x0 x1 x2 x3 x4 x5 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | _ => 0

/-! ## Part 1: Universal Scaled-Orthogonal Dichotomy, Gram & Cayley–Menger Invariance -/

/-- Scaled orthogonality `M^T M = s^2 I_3` (represents rational `Q = (1/s) M` with `Q^T Q = I_3`). -/
def IsScaledOrth (M : Mat3) (s : Int) : Prop :=
  Mat3.mul (Mat3.transpose M) M = Mat3.smul (s * s) Mat3.one

/-- Proper rotation predicate: `Q = (1/s) M ∈ SO(3)` (`M^T M = s^2 I_3` and `det M = +s^3`). -/
def IsProperSO3 (M : Mat3) (s : Int) : Prop :=
  IsScaledOrth M s ∧ Mat3.det M = s * s * s

/-- Improper reflection / rotoreflection predicate: `R = (1/s) M ∈ O(3) \ SO(3)`. -/
def IsImproperO3 (M : Mat3) (s : Int) : Prop :=
  IsScaledOrth M s ∧ Mat3.det M = -(s * s * s)

/-- Universal Determinant-Square Law: `M^T M = s^2 I_3 -> (det M)^2 = (s^3)^2`. -/
theorem scaledOrth_det_sq {M : Mat3} {s : Int} (h : IsScaledOrth M s) :
    Mat3.det M * Mat3.det M = (s * s * s) * (s * s * s) := by
  have hdet : Mat3.det (Mat3.mul (Mat3.transpose M) M) = Mat3.det (Mat3.smul (s * s) Mat3.one) :=
    congrArg Mat3.det h
  rw [Mat3.det_mul, Mat3.det_transpose, Mat3.det_smul_one] at hdet
  rw [hdet]
  exact ring_eq (env4 s 0 0 0)
    (.mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.var 0) (.var 0)))
    (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.mul (.mul (.var 0) (.var 0)) (.var 0)))
    rfl

/-- Universal O(3) Determinant Dichotomy: every scaled orthogonal matrix has `det M = +s^3` or `-s^3`. -/
theorem scaledOrth_det_dichotomy {M : Mat3} {s : Int} (h : IsScaledOrth M s) :
    IsProperSO3 M s ∨ IsImproperO3 M s := by
  have hsq := scaledOrth_det_sq h
  let d := Mat3.det M
  let s3 := s * s * s
  have hfact : (d - s3) * (d + s3) = d * d - s3 * s3 :=
    ring_eq (env4 d s3 0 0)
      (.mul (.sub (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
      (.sub (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      rfl
  have hzero : (d - s3) * (d + s3) = 0 := by
    rw [hfact]
    exact isub_eq_zero_of_eq hsq
  match ieq_zero_or_eq_zero_of_mul_eq_zero hzero with
  | Or.inl hminus =>
    exact Or.inl ⟨h, ieq_of_sub_eq_zero hminus⟩
  | Or.inr hplus =>
    have heq : d = -s3 := by
      have h1 : d - (-s3) = d + s3 := by
        change d + (-(-s3)) = d + s3
        rw [ineg_neg]
      exact ieq_of_sub_eq_zero (by rw [h1]; exact hplus)
    exact Or.inr ⟨h, heq⟩

/-- Universal Gram / Inner-Product Invariance for BOTH `SO(3)` and `O(3) \ SO(3)`:
    `(M u) · (M v) = s^2 (u · v)`. -/
theorem gram_invariance {M : Mat3} {s : Int} (h : IsScaledOrth M s) (u v : Vec3) :
    Vec3.dot (Mat3.mulVec M u) (Mat3.mulVec M v) = (s * s) * Vec3.dot u v := by
  rw [Mat3.dot_mulVec_both, h, Mat3.mulVec_smul_one, Vec3.dot_smul_right]

/-- Exact rational Gram invariance in `RatZ` for `Q = (1/s) M`:
    `(M u · M v) / s^2 = u · v`. -/
theorem gram_invariance_rat {M : Mat3} {s : Int} (hs : (0 : Int) < s)
    (h : IsScaledOrth M s) (u v : Vec3) :
    RatZ.eqv ⟨Vec3.dot (Mat3.mulVec M u) (Mat3.mulVec M v), s * s, imul_pos hs hs⟩
      (RatZ.ofInt (Vec3.dot u v)) := by
  change Vec3.dot (Mat3.mulVec M u) (Mat3.mulVec M v) * 1 = Vec3.dot u v * (s * s)
  rw [imul_one, gram_invariance h u v, imul_comm]

/-- Universal Squared-Norm Invariance: `||M u||^2 = s^2 ||u||^2`. -/
theorem normSq_invariance {M : Mat3} {s : Int} (h : IsScaledOrth M s) (u : Vec3) :
    Vec3.normSq (Mat3.mulVec M u) = (s * s) * Vec3.normSq u :=
  gram_invariance h u u

/-- Universal Pairwise Squared-Distance Invariance: `||M u - M v||^2 = s^2 ||u - v||^2`. -/
theorem sqDist_invariance {M : Mat3} {s : Int} (h : IsScaledOrth M s) (u v : Vec3) :
    Vec3.sqDist (Mat3.mulVec M u) (Mat3.mulVec M v) = (s * s) * Vec3.sqDist u v := by
  unfold Vec3.sqDist
  rw [← Mat3.mulVec_sub, normSq_invariance h]

/-- 3x3 Gram matrix `G(e1, e2, e3)` with entries `G_{ij} = e_i · e_j`. -/
def gramMat3 (e1 e2 e3 : Vec3) : Mat3 :=
  ⟨Vec3.dot e1 e1, Vec3.dot e1 e2, Vec3.dot e1 e3,
   Vec3.dot e2 e1, Vec3.dot e2 e2, Vec3.dot e2 e3,
   Vec3.dot e3 e1, Vec3.dot e3 e2, Vec3.dot e3 e3⟩

theorem gramMat3_eq_mul_transpose (e1 e2 e3 : Vec3) :
    gramMat3 e1 e2 e3 = Mat3.mul (Mat3.transpose (Mat3.ofCols e1 e2 e3)) (Mat3.ofCols e1 e2 e3) :=
  rfl

theorem gramMat3_det_eq_tripleDet_sq (e1 e2 e3 : Vec3) :
    Mat3.det (gramMat3 e1 e2 e3) = Vec3.tripleDet e1 e2 e3 * Vec3.tripleDet e1 e2 e3 := by
  rw [gramMat3_eq_mul_transpose, Mat3.det_mul, Mat3.det_transpose, ← Mat3.tripleDet_cols]
  rfl

theorem gramMat3_invariance {M : Mat3} {s : Int} (h : IsScaledOrth M s) (e1 e2 e3 : Vec3) :
    gramMat3 (Mat3.mulVec M e1) (Mat3.mulVec M e2) (Mat3.mulVec M e3) =
    Mat3.smul (s * s) (gramMat3 e1 e2 e3) := by
  apply Mat3.ext <;> exact gram_invariance h _ _

/-- Exact 3D Cayley–Menger 5x5 determinant polynomial `CM(x_0, x_1, x_2, x_3)` expressed purely
    in terms of the 6 pairwise squared distances `d_ij = ||x_i - x_j||^2`:
    `CM = det [[2 d01, d01+d02-d12, d01+d03-d13], [d01+d02-d12, 2 d02, d02+d03-d23], [d01+d03-d13, d02+d03-d23, 2 d03]]`
    (`= 288 V^2 = 8 * det[x_1 - x_0, x_2 - x_0, x_3 - x_0]^2`). -/
def cayleyMengerMat (d01 d02 d03 d12 d13 d23 : Int) : Mat3 :=
  ⟨2 * d01, d01 + d02 - d12, d01 + d03 - d13,
   d01 + d02 - d12, 2 * d02, d02 + d03 - d23,
   d01 + d03 - d13, d02 + d03 - d23, 2 * d03⟩

def cayleyMengerDet (x0 x1 x2 x3 : Vec3) : Int :=
  Mat3.det (cayleyMengerMat
    (Vec3.sqDist x0 x1) (Vec3.sqDist x0 x2) (Vec3.sqDist x0 x3)
    (Vec3.sqDist x1 x2) (Vec3.sqDist x1 x3) (Vec3.sqDist x2 x3))

private theorem polarization_sqDist (x0 u v : Vec3) :
    Vec3.sqDist x0 u + Vec3.sqDist x0 v - Vec3.sqDist u v =
    2 * Vec3.dot (Vec3.sub u x0) (Vec3.sub v x0) := by
  unfold Vec3.sqDist Vec3.normSq Vec3.dot Vec3.sub
  -- Decompose coordinate-by-coordinate: each coordinate satisfies (x0-u)^2 + (x0-v)^2 - (u-v)^2 = 2(u-x0)(v-x0)
  have coord (p a b : Int) :
      (p - a) * (p - a) + (p - b) * (p - b) - (a - b) * (a - b) =
      2 * ((a - p) * (b - p)) :=
    ring_eq (env4 p a b 0)
      (.sub (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
                  (.mul (.sub (.var 0) (.var 2)) (.sub (.var 0) (.var 2))))
            (.mul (.sub (.var 1) (.var 2)) (.sub (.var 1) (.var 2))))
      (.mul (.const 2) (.mul (.sub (.var 1) (.var 0)) (.sub (.var 2) (.var 0))))
      rfl
  have hcombine (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) :
      (a1 + a2 + a3) + (b1 + b2 + b3) - (c1 + c2 + c3) =
      (a1 + b1 - c1) + (a2 + b2 - c2) + (a3 + b3 - c3) :=
    ring_eq (fun
      | 0 => a1 | 1 => a2 | 2 => a3 | 3 => b1 | 4 => b2 | 5 => b3
      | 6 => c1 | 7 => c2 | 8 => c3 | _ => 0)
      (.sub (.add (.add (.add (.var 0) (.var 1)) (.var 2))
                  (.add (.add (.var 3) (.var 4)) (.var 5)))
            (.add (.add (.var 6) (.var 7)) (.var 8)))
      (.add (.add (.sub (.add (.var 0) (.var 3)) (.var 6))
                  (.sub (.add (.var 1) (.var 4)) (.var 7)))
            (.sub (.add (.var 2) (.var 5)) (.var 8)))
      rfl
  rw [hcombine, coord x0.x u.x v.x, coord x0.y u.y v.y, coord x0.z u.z v.z,
      ← imul_add, ← imul_add]

private theorem sqDist_symm_sub (x0 u : Vec3) :
    Vec3.sqDist x0 u = Vec3.dot (Vec3.sub u x0) (Vec3.sub u x0) := by
  unfold Vec3.sqDist Vec3.normSq Vec3.dot Vec3.sub
  have sq_neg (a b : Int) : (a - b) * (a - b) = (b - a) * (b - a) :=
    ring_eq (env4 a b 0 0)
      (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
      (.mul (.sub (.var 1) (.var 0)) (.sub (.var 1) (.var 0)))
      rfl
  rw [sq_neg x0.x u.x, sq_neg x0.y u.y, sq_neg x0.z u.z]

/-- Exact Cayley–Menger–Gram identity: `cayleyMengerMat = 2 * gramMat3 (x1-x0) (x2-x0) (x3-x0)`. -/
theorem cayleyMengerMat_eq_two_gram (x0 x1 x2 x3 : Vec3) :
    cayleyMengerMat
      (Vec3.sqDist x0 x1) (Vec3.sqDist x0 x2) (Vec3.sqDist x0 x3)
      (Vec3.sqDist x1 x2) (Vec3.sqDist x1 x3) (Vec3.sqDist x2 x3) =
    Mat3.smul 2 (gramMat3 (Vec3.sub x1 x0) (Vec3.sub x2 x0) (Vec3.sub x3 x0)) := by
  apply Mat3.ext <;> dsimp only [cayleyMengerMat, Mat3.smul, gramMat3]
  · exact congrArg (2 * ·) (sqDist_symm_sub x0 x1)
  · exact polarization_sqDist x0 x1 x2
  · exact polarization_sqDist x0 x1 x3
  · rw [polarization_sqDist x0 x1 x2, Vec3.dot_comm]
  · exact congrArg (2 * ·) (sqDist_symm_sub x0 x2)
  · exact polarization_sqDist x0 x2 x3
  · rw [polarization_sqDist x0 x1 x3, Vec3.dot_comm]
  · rw [polarization_sqDist x0 x2 x3, Vec3.dot_comm]
  · exact congrArg (2 * ·) (sqDist_symm_sub x0 x3)

private theorem det_smul_mat3 (c : Int) (A : Mat3) :
    Mat3.det (Mat3.smul c A) = (c * c * c) * Mat3.det A := by
  have h : Mat3.smul c A = Mat3.mul (Mat3.smul c Mat3.one) A := by
    rw [Mat3.smul_mul_left, Mat3.one_mul]
  rw [h, Mat3.det_mul, Mat3.det_smul_one]

/-- Exact Cayley–Menger Volume-Squared Law:
    `CM(x_0, x_1, x_2, x_3) = 8 * (det[x_1 - x_0, x_2 - x_0, x_3 - x_0])^2`. -/
theorem cayleyMengerDet_eq_eight_volSq (x0 x1 x2 x3 : Vec3) :
    cayleyMengerDet x0 x1 x2 x3 =
    8 * (Vec3.tripleDet (Vec3.sub x1 x0) (Vec3.sub x2 x0) (Vec3.sub x3 x0) *
         Vec3.tripleDet (Vec3.sub x1 x0) (Vec3.sub x2 x0) (Vec3.sub x3 x0)) := by
  unfold cayleyMengerDet
  rw [cayleyMengerMat_eq_two_gram, det_smul_mat3, gramMat3_det_eq_tripleDet_sq]
  rfl

/-- Universal Cayley–Menger Invariance for BOTH `SO(3)` and improper `O(3) \ SO(3)`:
    `CM(M x_0, M x_1, M x_2, M x_3) = s^6 * CM(x_0, x_1, x_2, x_3)`. -/
theorem cayleyMenger_invariance {M : Mat3} {s : Int} (h : IsScaledOrth M s)
    (x0 x1 x2 x3 : Vec3) :
    cayleyMengerDet (Mat3.mulVec M x0) (Mat3.mulVec M x1) (Mat3.mulVec M x2) (Mat3.mulVec M x3) =
    ((s * s * s) * (s * s * s)) * cayleyMengerDet x0 x1 x2 x3 := by
  rw [cayleyMengerDet_eq_eight_volSq, cayleyMengerDet_eq_eight_volSq,
      ← Mat3.mulVec_sub, ← Mat3.mulVec_sub, ← Mat3.mulVec_sub,
      Mat3.tripleDet_mulVec]
  let d := Mat3.det M
  let v := Vec3.tripleDet (Vec3.sub x1 x0) (Vec3.sub x2 x0) (Vec3.sub x3 x0)
  have hsq : d * d = (s * s * s) * (s * s * s) := scaledOrth_det_sq h
  have hrearr : 8 * ((d * v) * (d * v)) = (d * d) * (8 * (v * v)) :=
    ring_eq (env4 d v 0 0)
      (.mul (.const 8) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
      (.mul (.mul (.var 0) (.var 0)) (.mul (.const 8) (.mul (.var 1) (.var 1))))
      rfl
  rw [hrearr, hsq]

/-! ## Part 2: Chiral Preservation (`SO(3)`) vs Sign-Flip Obstruction (`O(3) \ SO(3)`) -/

/-- Exact Chiral Preservation under `SO(3)` pulses:
    `det[M x_1, M x_2, M x_3] = +s^3 * det[x_1, x_2, x_3]`. -/
theorem so3_chiral_preserved {M : Mat3} {s : Int} (h : IsProperSO3 M s) (x1 x2 x3 : Vec3) :
    Vec3.tripleDet (Mat3.mulVec M x1) (Mat3.mulVec M x2) (Mat3.mulVec M x3) =
    (s * s * s) * Vec3.tripleDet x1 x2 x3 := by
  rw [Mat3.tripleDet_mulVec, h.2]

/-- Exact Rational Chiral Preservation in `RatZ`: `det[Q x_1, Q x_2, Q x_3] = +det[x_1, x_2, x_3]`. -/
theorem so3_chiral_preserved_rat {M : Mat3} {s : Int} (hs : (0 : Int) < s)
    (h : IsProperSO3 M s) (x1 x2 x3 : Vec3) :
    RatZ.eqv
      ⟨Vec3.tripleDet (Mat3.mulVec M x1) (Mat3.mulVec M x2) (Mat3.mulVec M x3),
       s * s * s, imul_pos (imul_pos hs hs) hs⟩
      (RatZ.ofInt (Vec3.tripleDet x1 x2 x3)) := by
  change Vec3.tripleDet (Mat3.mulVec M x1) (Mat3.mulVec M x2) (Mat3.mulVec M x3) * 1 =
    Vec3.tripleDet x1 x2 x3 * (s * s * s)
  rw [imul_one, so3_chiral_preserved h, imul_comm]

/-- Strict positive orientation preservation under `SO(3)`. -/
theorem so3_chiral_sign_pos {M : Mat3} {s : Int} (hs : (0 : Int) < s)
    (h : IsProperSO3 M s) {x1 x2 x3 : Vec3} (hpos : (0 : Int) < Vec3.tripleDet x1 x2 x3) :
    (0 : Int) < Vec3.tripleDet (Mat3.mulVec M x1) (Mat3.mulVec M x2) (Mat3.mulVec M x3) := by
  rw [so3_chiral_preserved h]
  exact imul_pos (imul_pos (imul_pos hs hs) hs) hpos

/-- Exact Chiral Sign Inversion under improper `O(3) \ SO(3)` reflection pulses:
    `det[M x_1, M x_2, M x_3] = -s^3 * det[x_1, x_2, x_3]`. -/
theorem improper_o3_chiral_flipped {M : Mat3} {s : Int} (h : IsImproperO3 M s) (x1 x2 x3 : Vec3) :
    Vec3.tripleDet (Mat3.mulVec M x1) (Mat3.mulVec M x2) (Mat3.mulVec M x3) =
    -((s * s * s) * Vec3.tripleDet x1 x2 x3) := by
  rw [Mat3.tripleDet_mulVec, h.2, ineg_mul]

/-- Exact Rational Chiral Inversion in `RatZ`: `det[R x_1, R x_2, R x_3] = -det[x_1, x_2, x_3]`. -/
theorem improper_o3_chiral_flipped_rat {M : Mat3} {s : Int} (hs : (0 : Int) < s)
    (h : IsImproperO3 M s) (x1 x2 x3 : Vec3) :
    RatZ.eqv
      ⟨Vec3.tripleDet (Mat3.mulVec M x1) (Mat3.mulVec M x2) (Mat3.mulVec M x3),
       s * s * s, imul_pos (imul_pos hs hs) hs⟩
      (RatZ.ofInt (-Vec3.tripleDet x1 x2 x3)) := by
  change Vec3.tripleDet (Mat3.mulVec M x1) (Mat3.mulVec M x2) (Mat3.mulVec M x3) * 1 =
    (-Vec3.tripleDet x1 x2 x3) * (s * s * s)
  rw [imul_one, improper_o3_chiral_flipped h, ineg_mul, imul_comm]

/-- Strict Sign-Flip Obstruction Theorem: any improper `O(3) \ SO(3)` pulse with `s > 0`
    strictly inverts positive orientation (`> 0 -> < 0`) and NEVER preserves chirality of any
    non-degenerate 3D frame (`det[x_1, x_2, x_3] != 0`). -/
theorem improper_o3_breaks_chirality {M : Mat3} {s : Int} (hs : (0 : Int) < s)
    (h : IsImproperO3 M s) {x1 x2 x3 : Vec3} (hne : Vec3.tripleDet x1 x2 x3 ≠ 0) :
    Vec3.tripleDet (Mat3.mulVec M x1) (Mat3.mulVec M x2) (Mat3.mulVec M x3) ≠
    (s * s * s) * Vec3.tripleDet x1 x2 x3 := by
  rw [improper_o3_chiral_flipped h]
  intro heq
  let p := (s * s * s) * Vec3.tripleDet x1 x2 x3
  have h2p : 2 * p = 0 := by
    have hsub : p - (-p) = 2 * p :=
      ring_eq (env4 p 0 0 0) (.sub (.var 0) (.neg (.var 0))) (.mul (.const 2) (.var 0)) rfl
    rw [← hsub]
    exact isub_eq_zero_of_eq heq.symm
  have hp0 : p = 0 := by
    have h2 : (2 : Int) * p = 2 * 0 := by rw [imul_zero]; exact h2p
    exact imul_left_cancel_of_ne_zero (by decide) h2
  match ieq_zero_or_eq_zero_of_mul_eq_zero hp0 with
  | Or.inl hs3 =>
    exact ine_of_gt (imul_pos (imul_pos hs hs) hs) hs3
  | Or.inr hv0 =>
    exact hne hv0

/-- Iterated matrix pulse `M^t`. -/
def mat3Pow (M : Mat3) : Nat → Mat3
  | 0 => Mat3.one
  | t + 1 => Mat3.mul (mat3Pow M t) M

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | t + 1 => intPow x t * x

theorem mat3Pow_det (M : Mat3) : ∀ t : Nat, Mat3.det (mat3Pow M t) = intPow (Mat3.det M) t
  | 0 => rfl
  | t + 1 => by
    change Mat3.det (Mat3.mul (mat3Pow M t) M) = intPow (Mat3.det M) t * Mat3.det M
    rw [Mat3.det_mul, mat3Pow_det M t]

/-- `SO(3)` pulses preserve proper orientation on EVERY pulse `t : Nat`. -/
theorem so3_pow_det {M : Mat3} {s : Int} (h : IsProperSO3 M s) (t : Nat) :
    Mat3.det (mat3Pow M t) = intPow (s * s * s) t := by
  rw [mat3Pow_det, h.2]

/-- Improper `O(3) \ SO(3)` pulses invert chirality on EVERY odd pulse `2k + 1`. -/
theorem improper_pow_parity {M : Mat3} {s : Int} (h : IsImproperO3 M s) :
    ∀ k : Nat,
      Mat3.det (mat3Pow M (2 * k)) = intPow (s * s * s) (2 * k) ∧
      Mat3.det (mat3Pow M (2 * k + 1)) = -intPow (s * s * s) (2 * k + 1)
  | 0 => ⟨rfl, by
      change Mat3.det (Mat3.mul Mat3.one M) = -(1 * (s * s * s))
      rw [Mat3.one_mul, h.2, ione_mul]⟩
  | k + 1 => by
    have ih := improper_pow_parity h k
    have heven : Mat3.det (mat3Pow M (2 * (k + 1))) = intPow (s * s * s) (2 * (k + 1)) := by
      change Mat3.det (Mat3.mul (mat3Pow M (2 * k + 1)) M) =
        intPow (s * s * s) (2 * k + 1) * (s * s * s)
      rw [Mat3.det_mul, ih.2, h.2, ineg_mul, imul_neg, ineg_neg]
    have hodd : Mat3.det (mat3Pow M (2 * (k + 1) + 1)) = -intPow (s * s * s) (2 * (k + 1) + 1) := by
      change Mat3.det (Mat3.mul (mat3Pow M (2 * (k + 1))) M) =
        -(intPow (s * s * s) (2 * (k + 1)) * (s * s * s))
      rw [Mat3.det_mul, heven, h.2, imul_neg]
    exact ⟨heven, hodd⟩

/-! ## Part 3: Universal Parametric Rational 3D Cayley (`SO(3)`) & Householder (`O(3) \ SO(3)`) Families -/

/-- Exact 3D Euler–Rodrigues / Cayley rational rotation numerator matrix `M(a, b, c, d)`
    with scale `s = a^2 + b^2 + c^2 + d^2`. -/
def cayleyScale (a b c d : Int) : Int := a * a + b * b + c * c + d * d

def cayleyMat3 (a b c d : Int) : Mat3 :=
  ⟨a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c),
   2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b),
   2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d⟩

private def e0 : RingExpr := .var 0
private def e1 : RingExpr := .var 1
private def e2 : RingExpr := .var 2
private def e3 : RingExpr := .var 3
private def eSq (x : RingExpr) : RingExpr := .mul x x

private def c00 : RingExpr := .sub (.sub (.add (eSq e0) (eSq e1)) (eSq e2)) (eSq e3)
private def c01 : RingExpr := .mul (.const 2) (.sub (.mul e1 e2) (.mul e0 e3))
private def c02 : RingExpr := .mul (.const 2) (.add (.mul e1 e3) (.mul e0 e2))
private def c10 : RingExpr := .mul (.const 2) (.add (.mul e1 e2) (.mul e0 e3))
private def c11 : RingExpr := .sub (.add (.sub (eSq e0) (eSq e1)) (eSq e2)) (eSq e3)
private def c12 : RingExpr := .mul (.const 2) (.sub (.mul e2 e3) (.mul e0 e1))
private def c20 : RingExpr := .mul (.const 2) (.sub (.mul e1 e3) (.mul e0 e2))
private def c21 : RingExpr := .mul (.const 2) (.add (.mul e2 e3) (.mul e0 e1))
private def c22 : RingExpr := .add (.sub (.sub (eSq e0) (eSq e1)) (eSq e2)) (eSq e3)
private def cS  : RingExpr := .add (.add (.add (eSq e0) (eSq e1)) (eSq e2)) (eSq e3)

private def eDot3 (a0 a1 a2 b0 b1 b2 : RingExpr) : RingExpr :=
  .add (.add (.mul a0 b0) (.mul a1 b1)) (.mul a2 b2)

/-- Universal Orthogonality of EVERY 3D Cayley Rotation:
    `M(a,b,c,d)^T M(a,b,c,d) = (a^2 + b^2 + c^2 + d^2)^2 I_3`. -/
theorem cayleyMat3_orth (a b c d : Int) :
    IsScaledOrth (cayleyMat3 a b c d) (cayleyScale a b c d) := by
  apply Mat3.ext
  · exact ring_eq (env4 a b c d) (eDot3 c00 c10 c20 c00 c10 c20) (.mul (.mul cS cS) (.const 1)) rfl
  · exact ring_eq (env4 a b c d) (eDot3 c00 c10 c20 c01 c11 c21) (.mul (.mul cS cS) (.const 0)) rfl
  · exact ring_eq (env4 a b c d) (eDot3 c00 c10 c20 c02 c12 c22) (.mul (.mul cS cS) (.const 0)) rfl
  · exact ring_eq (env4 a b c d) (eDot3 c01 c11 c21 c00 c10 c20) (.mul (.mul cS cS) (.const 0)) rfl
  · exact ring_eq (env4 a b c d) (eDot3 c01 c11 c21 c01 c11 c21) (.mul (.mul cS cS) (.const 1)) rfl
  · exact ring_eq (env4 a b c d) (eDot3 c01 c11 c21 c02 c12 c22) (.mul (.mul cS cS) (.const 0)) rfl
  · exact ring_eq (env4 a b c d) (eDot3 c02 c12 c22 c00 c10 c20) (.mul (.mul cS cS) (.const 0)) rfl
  · exact ring_eq (env4 a b c d) (eDot3 c02 c12 c22 c01 c11 c21) (.mul (.mul cS cS) (.const 0)) rfl
  · exact ring_eq (env4 a b c d) (eDot3 c02 c12 c22 c02 c12 c22) (.mul (.mul cS cS) (.const 1)) rfl

/-- Universal Positive Determinant of EVERY 3D Cayley Rotation:
    `det M(a,b,c,d) = +(a^2 + b^2 + c^2 + d^2)^3`. -/
theorem cayleyMat3_det (a b c d : Int) :
    Mat3.det (cayleyMat3 a b c d) =
    cayleyScale a b c d * cayleyScale a b c d * cayleyScale a b c d :=
  ring_eq (env4 a b c d)
    (.add (.sub (.mul c00 (.sub (.mul c11 c22) (.mul c12 c21)))
                (.mul c01 (.sub (.mul c10 c22) (.mul c12 c20))))
          (.mul c02 (.sub (.mul c10 c21) (.mul c11 c20))))
    (.mul (.mul cS cS) cS)
    rfl

theorem cayleyMat3_proper (a b c d : Int) :
    IsProperSO3 (cayleyMat3 a b c d) (cayleyScale a b c d) :=
  ⟨cayleyMat3_orth a b c d, cayleyMat3_det a b c d⟩

/-- Exact 3D Householder Reflection numerator matrix `H(u, v, w) = r I_3 - 2 n n^T`
    with scale `r = u^2 + v^2 + w^2`. -/
def householderScale (u v w : Int) : Int := u * u + v * v + w * w

def householderMat3 (u v w : Int) : Mat3 :=
  let r := householderScale u v w
  ⟨r - 2 * (u * u), -(2 * (u * v)), -(2 * (u * w)),
   -(2 * (v * u)), r - 2 * (v * v), -(2 * (v * w)),
   -(2 * (w * u)), -(2 * (w * v)), r - 2 * (w * w)⟩

private def hR  : RingExpr := .add (.add (eSq e0) (eSq e1)) (eSq e2)
private def h00 : RingExpr := .sub hR (.mul (.const 2) (eSq e0))
private def h01 : RingExpr := .neg (.mul (.const 2) (.mul e0 e1))
private def h02 : RingExpr := .neg (.mul (.const 2) (.mul e0 e2))
private def h10 : RingExpr := .neg (.mul (.const 2) (.mul e1 e0))
private def h11 : RingExpr := .sub hR (.mul (.const 2) (eSq e1))
private def h12 : RingExpr := .neg (.mul (.const 2) (.mul e1 e2))
private def h20 : RingExpr := .neg (.mul (.const 2) (.mul e2 e0))
private def h21 : RingExpr := .neg (.mul (.const 2) (.mul e2 e1))
private def h22 : RingExpr := .sub hR (.mul (.const 2) (eSq e2))

theorem householderMat3_symm (u v w : Int) :
    Mat3.transpose (householderMat3 u v w) = householderMat3 u v w := by
  apply Mat3.ext
  · rfl
  · change -(2 * (v * u)) = -(2 * (u * v)); rw [imul_comm v u]
  · change -(2 * (w * u)) = -(2 * (u * w)); rw [imul_comm w u]
  · change -(2 * (u * v)) = -(2 * (v * u)); rw [imul_comm u v]
  · rfl
  · change -(2 * (w * v)) = -(2 * (v * w)); rw [imul_comm w v]
  · change -(2 * (u * w)) = -(2 * (w * u)); rw [imul_comm u w]
  · change -(2 * (v * w)) = -(2 * (w * v)); rw [imul_comm v w]
  · rfl

/-- Universal Orthogonality of EVERY 3D Householder Reflection:
    `H(u,v,w)^T H(u,v,w) = (u^2 + v^2 + w^2)^2 I_3`. -/
theorem householderMat3_orth (u v w : Int) :
    IsScaledOrth (householderMat3 u v w) (householderScale u v w) := by
  apply Mat3.ext
  · exact ring_eq (env4 u v w 0) (eDot3 h00 h10 h20 h00 h10 h20) (.mul (.mul hR hR) (.const 1)) rfl
  · exact ring_eq (env4 u v w 0) (eDot3 h00 h10 h20 h01 h11 h21) (.mul (.mul hR hR) (.const 0)) rfl
  · exact ring_eq (env4 u v w 0) (eDot3 h00 h10 h20 h02 h12 h22) (.mul (.mul hR hR) (.const 0)) rfl
  · exact ring_eq (env4 u v w 0) (eDot3 h01 h11 h21 h00 h10 h20) (.mul (.mul hR hR) (.const 0)) rfl
  · exact ring_eq (env4 u v w 0) (eDot3 h01 h11 h21 h01 h11 h21) (.mul (.mul hR hR) (.const 1)) rfl
  · exact ring_eq (env4 u v w 0) (eDot3 h01 h11 h21 h02 h12 h22) (.mul (.mul hR hR) (.const 0)) rfl
  · exact ring_eq (env4 u v w 0) (eDot3 h02 h12 h22 h00 h10 h20) (.mul (.mul hR hR) (.const 0)) rfl
  · exact ring_eq (env4 u v w 0) (eDot3 h02 h12 h22 h01 h11 h21) (.mul (.mul hR hR) (.const 0)) rfl
  · exact ring_eq (env4 u v w 0) (eDot3 h02 h12 h22 h02 h12 h22) (.mul (.mul hR hR) (.const 1)) rfl

/-- Universal Negative Determinant of EVERY 3D Householder Reflection:
    `det H(u,v,w) = -(u^2 + v^2 + w^2)^3`. -/
theorem householderMat3_det (u v w : Int) :
    Mat3.det (householderMat3 u v w) =
    -(householderScale u v w * householderScale u v w * householderScale u v w) :=
  ring_eq (env4 u v w 0)
    (.add (.sub (.mul h00 (.sub (.mul h11 h22) (.mul h12 h21)))
                (.mul h01 (.sub (.mul h10 h22) (.mul h12 h20))))
          (.mul h02 (.sub (.mul h10 h21) (.mul h11 h20))))
    (.neg (.mul (.mul hR hR) hR))
    rfl

theorem householderMat3_improper (u v w : Int) :
    IsImproperO3 (householderMat3 u v w) (householderScale u v w) :=
  ⟨householderMat3_orth u v w, householderMat3_det u v w⟩

/-! ## Part 4: Concrete Pythagorean Rational Witnesses (`Q_7 ∈ SO(3)` vs `R_9 ∈ O(3) \ SO(3)`) -/

def witnessQ7 : Mat3 := cayleyMat3 1 1 2 1
def witnessR9 : Mat3 := householderMat3 1 2 2

def frameX0 : Vec3 := ⟨0, 0, 0⟩
def frameX1 : Vec3 := ⟨1, 0, 0⟩
def frameX2 : Vec3 := ⟨0, 2, 1⟩
def frameX3 : Vec3 := ⟨1, -1, 3⟩

/-- Concrete Witness 1: `Q_7 = (1/7) M(1,1,2,1)` (`det = +7^3 = +343`) vs
    `R_9 = (1/9) H(1,2,2)` (`det = -9^3 = -729`). -/
theorem witness_Q7_and_R9_classification :
    witnessQ7 = ⟨-3, 2, 6, 6, 3, 2, -2, 6, -3⟩ ∧
    cayleyScale 1 1 2 1 = 7 ∧
    IsProperSO3 witnessQ7 7 ∧
    Mat3.det witnessQ7 = 343 ∧
    witnessR9 = ⟨7, -4, -4, -4, 1, -8, -4, -8, 1⟩ ∧
    householderScale 1 2 2 = 9 ∧
    IsImproperO3 witnessR9 9 ∧
    Mat3.det witnessR9 = -729 :=
  ⟨rfl, rfl, cayleyMat3_proper 1 1 2 1, rfl,
   rfl, rfl, householderMat3_improper 1 2 2, rfl⟩

/-- Concrete Witness 2: On the chiral frame `(x_1, x_2, x_3)` (`det = +7`, `CM = 392`),
    BOTH `Q_7` and `R_9` preserve the exact rational Gram matrix and Cayley–Menger determinant,
    yet `Q_7` preserves orientation (`det = +7`) while `R_9` strictly flips it (`det = -7 < 0`). -/
theorem witness_chiral_Q7_preserves_R9_inverts :
    Vec3.tripleDet frameX1 frameX2 frameX3 = 7 ∧
    cayleyMengerDet frameX0 frameX1 frameX2 frameX3 = 392 ∧
    -- Exact scaled Gram preservation for both Q_7 and R_9:
    gramMat3 (Mat3.mulVec witnessQ7 frameX1) (Mat3.mulVec witnessQ7 frameX2) (Mat3.mulVec witnessQ7 frameX3) =
      Mat3.smul 49 (gramMat3 frameX1 frameX2 frameX3) ∧
    gramMat3 (Mat3.mulVec witnessR9 frameX1) (Mat3.mulVec witnessR9 frameX2) (Mat3.mulVec witnessR9 frameX3) =
      Mat3.smul 81 (gramMat3 frameX1 frameX2 frameX3) ∧
    -- Exact scaled Cayley–Menger preservation for both Q_7 and R_9:
    cayleyMengerDet (Mat3.mulVec witnessQ7 frameX0) (Mat3.mulVec witnessQ7 frameX1)
      (Mat3.mulVec witnessQ7 frameX2) (Mat3.mulVec witnessQ7 frameX3) = 117649 * 392 ∧
    cayleyMengerDet (Mat3.mulVec witnessR9 frameX0) (Mat3.mulVec witnessR9 frameX1)
      (Mat3.mulVec witnessR9 frameX2) (Mat3.mulVec witnessR9 frameX3) = 531441 * 392 ∧
    -- Exact chiral preservation (+7) under Q_7 vs strict sign inversion (-7) under R_9:
    Vec3.tripleDet (Mat3.mulVec witnessQ7 frameX1) (Mat3.mulVec witnessQ7 frameX2) (Mat3.mulVec witnessQ7 frameX3) =
      343 * 7 ∧
    Vec3.tripleDet (Mat3.mulVec witnessR9 frameX1) (Mat3.mulVec witnessR9 frameX2) (Mat3.mulVec witnessR9 frameX3) =
      -(729 * 7) ∧
    RatZ.eqv
      ⟨Vec3.tripleDet (Mat3.mulVec witnessQ7 frameX1) (Mat3.mulVec witnessQ7 frameX2) (Mat3.mulVec witnessQ7 frameX3),
       343, by decide⟩
      (RatZ.ofInt 7) ∧
    RatZ.eqv
      ⟨Vec3.tripleDet (Mat3.mulVec witnessR9 frameX1) (Mat3.mulVec witnessR9 frameX2) (Mat3.mulVec witnessR9 frameX3),
       729, by decide⟩
      (RatZ.ofInt (-7)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

end ChiralCayleyWave
end ContinuumWaveAlgebra
