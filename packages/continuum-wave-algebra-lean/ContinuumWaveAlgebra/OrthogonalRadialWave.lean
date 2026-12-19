/-
SPDX-License-Identifier: Apache-2.0

Theorem Suite 4: Alternating Orthoprojector Π_{W^⊥} & Radial Normalization
Fixed-Point / Idempotence vs Oblique-Scaling Obstruction.

Proves (Pure-Init Lean 4.36.0, literal [] axioms, zero Mathlib, zero sorry):
  1. Universal Inner-Product Space Orthoprojector Laws (any dimension):
     For any symmetric bilinear inner-product module (V, ⟨·,·⟩) and any scaled
     orthogonal projector A = s P (A^2 = s A, A^T = A) with orthogonal complement
     A_⊥ = s I - A (representing P_⊥ = I - P):
       - Complement symmetry ⟨A_⊥ x, y⟩ = ⟨x, A_⊥ y⟩
       - Exact idempotence A_⊥(A_⊥ x) = s (A_⊥ x)  (P_⊥^2 = P_⊥)
       - Mutual orthogonality ⟨A_⊥ x, A y⟩ = 0
       - Exact Pythagorean continuum energy split: ||A_⊥ x||^2 + ||A x||^2 = s^2 ||x||^2
       - Non-expansive energy contraction ||A_⊥ x||^2 <= s^2 ||x||^2 (strict drop if ||A x||^2 > 0)
       - Exact scalar commutation A_⊥(c x) = c (A_⊥ x)
       - Exact ray invariance: cos^2(A_⊥(c A_⊥ x), A_⊥ x) = 1 for all c != 0.
  2. Universal 1-Pulse Alternating Fixed-Point Theorem:
     For ANY idempotent scalar-commuting projector P_⊥ and ANY idempotent radial
     rescaling map R (R(y) = scale(y) · y, R(R(y)) = R(y)), the alternating pulse
     T = R ∘ P_⊥ reaches an exact 1-pulse fixed point:
       T^(t + 1)(x) = T(x)  for EVERY t : Nat.
  3. Universal 3D Rank-1 Orthoprojector P_u = u u^T / ||u||^2 & Complement P_{u^⊥}:
     - Exact idempotence, symmetry, Pythagorean split (both integer and RatZ),
       and exact closed-form commutator with ANY diagonal scaling D = diag(d0, d1, d2):
         [||u||^2 P_{u^⊥}, D]_{ij} = u_i u_j (d_i - d_j),
       proving [P_{u^⊥}, D] = 0 <-> u_i u_j (d_i - d_j) = 0 for all i, j.
  4. Concrete Exact Rational Witnesses for u = (1, 2, 2) (||u||^2 = 9):
     - Exact 1-pulse fixed point on S^2 ∩ Q^3: x = (-1, 4, 1) -> P_{u^⊥} x = (-2, 2, -1)
       (Pythagorean energy split 9 + 9 = 18), normalized to z_1 = (-2/3, 2/3, -1/3) in S^2,
       fixed identically by every subsequent P_{u^⊥} pulse.
     - Oblique scaling D = diag(4, 1, 1) breaks commutativity ([9 P_{u^⊥}, D]_{01} = 6 != 0),
       kicks x_0 = (-2, 2, -1) out of W^⊥ (u · D x_0 = -6 != 0), and drives a strictly
       non-collinear multi-pulse trajectory x_0 -> x_1 = (-22/3, 10/3, 1/3) ->
       x_2 = (-242/9, 74/9, 47/9) whose 3 rays are pairwise non-collinear (no scalar
       multiple connects pulse 0, 1, or 2 — breaking projective/radial 1-pulse idempotence).
-/

import ContinuumWaveAlgebra.MatrixAlgebra

namespace ContinuumWaveAlgebra
namespace OrthogonalRadialWave

open RingExpr

private def env4 (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | _ => 0

private def env6 (x0 x1 x2 x3 x4 x5 : Int) : Nat → Int
  | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | _ => 0

/-! ## Part 1: Universal Abstract Inner-Product Space & Scaled Orthoprojectors -/

/-- Constructive symmetric bilinear inner-product module over `Int` (zero axioms). -/
structure IntInnerSpace (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : Int → V → V
  dot : V → V → Int
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (c + d) x = add (smul c x) (smul d x)
  smul_smul : ∀ c d x, smul c (smul d x) = smul (c * d) x
  one_smul : ∀ x, smul 1 x = x
  zero_smul : ∀ x, smul 0 x = zero
  dot_comm : ∀ x y, dot x y = dot y x
  dot_add_left : ∀ x y z, dot (add x y) z = dot x z + dot y z
  dot_smul_left : ∀ c x y, dot (smul c x) y = c * dot x y
  dot_self_nonneg : ∀ x, (0 : Int) ≤ dot x x

namespace IntInnerSpace

variable {V : Type} (S : IntInnerSpace V)

def sub (x y : V) : V := S.add x (S.neg y)
def normSq (x : V) : Int := S.dot x x

theorem zero_add (x : V) : S.add S.zero x = x := by
  rw [S.add_comm, S.add_zero]

theorem neg_add (x : V) : S.add (S.neg x) x = S.zero := by
  rw [S.add_comm, S.add_neg]

theorem add_left_cancel {a b c : V} (h : S.add a b = S.add a c) : b = c := by
  have h1 : S.add (S.neg a) (S.add a b) = S.add (S.neg a) (S.add a c) :=
    congrArg (S.add (S.neg a)) h
  rw [← S.add_assoc, ← S.add_assoc, S.neg_add, S.zero_add, S.zero_add] at h1
  exact h1

theorem neg_eq_neg_one_smul (x : V) : S.neg x = S.smul (-1) x := by
  apply S.add_left_cancel (a := x)
  rw [S.add_neg]
  have h : S.add x (S.smul (-1) x) = S.add (S.smul 1 x) (S.smul (-1) x) := by rw [S.one_smul]
  rw [h, ← S.add_smul]
  have h0 : (1 : Int) + (-1) = 0 := rfl
  rw [h0, S.zero_smul]

theorem smul_neg (c : Int) (x : V) : S.smul c (S.neg x) = S.neg (S.smul c x) := by
  rw [S.neg_eq_neg_one_smul x, S.neg_eq_neg_one_smul (S.smul c x),
      S.smul_smul, S.smul_smul, imul_comm]

theorem smul_sub (c : Int) (x y : V) : S.smul c (S.sub x y) = S.sub (S.smul c x) (S.smul c y) := by
  unfold sub
  rw [S.smul_add, S.smul_neg]

theorem dot_add_right (x y z : V) : S.dot x (S.add y z) = S.dot x y + S.dot x z := by
  rw [S.dot_comm, S.dot_add_left, S.dot_comm y x, S.dot_comm z x]

theorem dot_smul_right (c : Int) (x y : V) : S.dot x (S.smul c y) = c * S.dot x y := by
  rw [S.dot_comm, S.dot_smul_left, S.dot_comm]

theorem dot_neg_left (x y : V) : S.dot (S.neg x) y = -S.dot x y := by
  rw [S.neg_eq_neg_one_smul, S.dot_smul_left, ineg_one_mul]

theorem dot_neg_right (x y : V) : S.dot x (S.neg y) = -S.dot x y := by
  rw [S.dot_comm, S.dot_neg_left, S.dot_comm]

theorem dot_sub_left (x y z : V) : S.dot (S.sub x y) z = S.dot x z - S.dot y z := by
  unfold sub
  rw [S.dot_add_left, S.dot_neg_left]
  rfl

theorem dot_sub_right (x y z : V) : S.dot x (S.sub y z) = S.dot x y - S.dot x z := by
  unfold sub
  rw [S.dot_add_right, S.dot_neg_right]
  rfl

theorem normSq_smul (c : Int) (x : V) : S.normSq (S.smul c x) = (c * c) * S.normSq x := by
  unfold normSq
  rw [S.dot_smul_left, S.dot_smul_right, imul_assoc]

theorem normSq_add_orth {x y : V} (horth : S.dot x y = 0) :
    S.normSq (S.add x y) = S.normSq x + S.normSq y := by
  unfold normSq
  rw [S.dot_add_left, S.dot_add_right, S.dot_add_right, S.dot_comm y x, horth,
      iadd_zero, izero_add]

theorem add_sub_cancel (x y : V) : S.add (S.sub x y) y = x := by
  unfold sub
  rw [S.add_assoc, S.neg_add, S.add_zero]

end IntInnerSpace

/-- Scaled orthogonal projector `A = s P` on `(V, ⟨·,·⟩)` satisfying `A^2 = s A` and `A^T = A`. -/
structure ScaledOrthProj {V : Type} (S : IntInnerSpace V) (s : Int) where
  apply : V → V
  linear_add : ∀ x y, apply (S.add x y) = S.add (apply x) (apply y)
  linear_smul : ∀ c x, apply (S.smul c x) = S.smul c (apply x)
  idempotent : ∀ x, apply (apply x) = S.smul s (apply x)
  selfAdj : ∀ x y, S.dot (apply x) y = S.dot x (apply y)

namespace ScaledOrthProj

variable {V : Type} {S : IntInnerSpace V} {s : Int} (P : ScaledOrthProj S s)

/-- Orthogonal complement operator `A_⊥ = s I - A` (represents `P_⊥ = I - P`). -/
def perp (x : V) : V := S.sub (S.smul s x) (P.apply x)

theorem linear_neg (x : V) : P.apply (S.neg x) = S.neg (P.apply x) := by
  rw [S.neg_eq_neg_one_smul x, P.linear_smul, ← S.neg_eq_neg_one_smul]

theorem linear_sub (x y : V) : P.apply (S.sub x y) = S.sub (P.apply x) (P.apply y) := by
  unfold IntInnerSpace.sub
  rw [P.linear_add, P.linear_neg]

theorem apply_zero : P.apply S.zero = S.zero := by
  have h := P.linear_smul 0 S.zero
  rw [S.zero_smul, S.zero_smul] at h
  exact h

/-- `A (A_⊥ x) = 0`: every projected vector in `W^⊥` has zero `W`-component. -/
theorem apply_perp_eq_zero (x : V) : P.apply (P.perp x) = S.zero := by
  unfold perp
  rw [P.linear_sub, P.linear_smul, P.idempotent]
  exact S.add_neg _

/-- Exact Scalar Commutation: `A_⊥ (c x) = c (A_⊥ x)` for ALL `c : Int`, `x : V`. -/
theorem perp_smul_comm (c : Int) (x : V) : P.perp (S.smul c x) = S.smul c (P.perp x) := by
  unfold perp
  rw [S.smul_sub, S.smul_smul, S.smul_smul, imul_comm s c, P.linear_smul]

/-- Exact Complement Idempotence: `A_⊥ (A_⊥ x) = s (A_⊥ x)` (i.e. `P_⊥^2 = P_⊥`). -/
theorem perp_idempotent (x : V) : P.perp (P.perp x) = S.smul s (P.perp x) := by
  change S.sub (S.smul s (P.perp x)) (P.apply (P.perp x)) = S.smul s (P.perp x)
  rw [P.apply_perp_eq_zero]
  unfold IntInnerSpace.sub
  have hnz : S.neg S.zero = S.zero := by
    apply S.add_left_cancel (a := S.zero)
    rw [S.add_neg, S.add_zero]
  rw [hnz, S.add_zero]

/-- Exact Complement Symmetry: `⟨A_⊥ x, y⟩ = ⟨x, A_⊥ y⟩`. -/
theorem perp_selfAdj (x y : V) : S.dot (P.perp x) y = S.dot x (P.perp y) := by
  unfold perp
  rw [S.dot_sub_left, S.dot_sub_right, S.dot_smul_left, S.dot_smul_right, P.selfAdj]

/-- Exact Mutual Orthogonality: `⟨A_⊥ x, A y⟩ = 0` for ALL `x, y : V`. -/
theorem perp_orth_proj (x y : V) : S.dot (P.perp x) (P.apply y) = 0 := by
  rw [← P.selfAdj, P.apply_perp_eq_zero]
  have h := S.dot_smul_left 0 S.zero y
  rw [S.zero_smul, izero_mul] at h
  exact h

/-- Exact Pythagorean Continuum Energy Split:
    `||A_⊥ x||^2 + ||A x||^2 = s^2 ||x||^2` (i.e. `||P_⊥ x||^2 + ||P x||^2 = ||x||^2`). -/
theorem pythagorean_energy_split (x : V) :
    S.normSq (P.perp x) + S.normSq (P.apply x) = (s * s) * S.normSq x := by
  have hsum : S.add (P.perp x) (P.apply x) = S.smul s x := S.add_sub_cancel (S.smul s x) (P.apply x)
  have hpyth := S.normSq_add_orth (P.perp_orth_proj x x)
  rw [hsum, S.normSq_smul] at hpyth
  exact hpyth.symm

/-- Non-expansive energy contraction: `||A_⊥ x||^2 <= s^2 ||x||^2`. -/
theorem perp_energy_le (x : V) : S.normSq (P.perp x) ≤ (s * s) * S.normSq x := by
  rw [← P.pythagorean_energy_split x]
  have h := iadd_le_add_left (S.dot_self_nonneg (P.apply x)) (S.normSq (P.perp x))
  rw [iadd_zero] at h
  exact h

/-- Strict energy drop whenever `||A x||^2 > 0`: `||A_⊥ x||^2 < s^2 ||x||^2`. -/
theorem perp_energy_strict_drop {x : V} (hpos : (0 : Int) < S.normSq (P.apply x)) :
    S.normSq (P.perp x) < (s * s) * S.normSq x := by
  rw [← P.pythagorean_energy_split x]
  have h := iadd_lt_add_left hpos (S.normSq (P.perp x))
  rw [iadd_zero] at h
  exact h

/-- Exact Ray Invariance under positive scalar rescaling `c`:
    after projecting into `W^⊥`, rescaling by `c` and re-projecting gives
    `A_⊥(c A_⊥ x) = (c * s) (A_⊥ x)`, with zero leakage into `W` and exact `cos^2 = 1`. -/
theorem perp_rescaled_ray_invariance (c : Int) (x : V) :
    P.perp (S.smul c (P.perp x)) = S.smul (c * s) (P.perp x) ∧
    P.apply (S.smul c (P.perp x)) = S.zero ∧
    S.dot (P.perp (S.smul c (P.perp x))) (P.perp x) *
      S.dot (P.perp (S.smul c (P.perp x))) (P.perp x) =
    S.normSq (P.perp (S.smul c (P.perp x))) * S.normSq (P.perp x) := by
  have h1 : P.perp (S.smul c (P.perp x)) = S.smul (c * s) (P.perp x) := by
    rw [P.perp_smul_comm, P.perp_idempotent, S.smul_smul]
  have h2 : P.apply (S.smul c (P.perp x)) = S.zero := by
    rw [P.linear_smul, P.apply_perp_eq_zero]
    have hz := S.smul_smul c 0 S.zero
    rw [S.zero_smul, imul_zero, S.zero_smul] at hz
    exact hz
  refine ⟨h1, h2, ?_⟩
  rw [h1, S.dot_smul_left, S.normSq_smul]
  unfold IntInnerSpace.normSq
  exact ring_eq (env4 (c * s) (S.dot (P.perp x) (P.perp x)) 0 0)
    (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (.mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.var 1))
    rfl

end ScaledOrthProj

/-! ## Part 2: Universal 1-Pulse Alternating Orthoprojector + Radial Normalization Fixed Point -/

/-- Iterate any endomorphism `f : X → X` `t` times. -/
def iterFn {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | t + 1, x => f (iterFn f t x)

/-- Universal 1-Pulse Fixed-Point Theorem for alternating `Π_{W^⊥}` and radial normalization `R`:
    if `P_⊥` is idempotent and commutes with scalar multiplication `smul`, and radial
    normalization `R` rescales every vector (`R y = scale y • y`) and is idempotent on
    its image (`R (R y) = R y`), then `T = R ∘ P_⊥` reaches an EXACT 1-pulse fixed point:
    `T^(t + 1)(x) = T(x)` for EVERY `t : Nat` and EVERY `x : X`. -/
theorem alternating_orth_radial_one_pulse_fixed_point
    {X K : Type} (smul : K → X → X) (pPerp rad : X → X) (scale : X → K)
    (hIdemp : ∀ x, pPerp (pPerp x) = pPerp x)
    (hComm : ∀ c x, pPerp (smul c x) = smul c (pPerp x))
    (hRadScale : ∀ y, rad y = smul (scale y) y)
    (hRadIdemp : ∀ y, rad (rad y) = rad y) :
    ∀ (t : Nat) (x : X),
      iterFn (fun z => rad (pPerp z)) (t + 1) x = rad (pPerp x)
  | 0, _ => rfl
  | t + 1, x => by
    change rad (pPerp (iterFn (fun z => rad (pPerp z)) (t + 1) x)) = rad (pPerp x)
    rw [alternating_orth_radial_one_pulse_fixed_point smul pPerp rad scale
        hIdemp hComm hRadScale hRadIdemp t x]
    rw [hRadScale (pPerp x), hComm, hIdemp, ← hRadScale (pPerp x), hRadIdemp]

/-! ## Part 3: Concrete 3D Rank-1 Orthoprojector `P_u` & Oblique-Scaling Commutator Formula -/

/-- Verified `IntInnerSpace` instance on 3D integer vectors `Vec3`. -/
def vec3InnerSpace : IntInnerSpace Vec3 where
  zero := Vec3.zero
  add := Vec3.add
  neg := Vec3.neg
  smul := Vec3.smul
  dot := Vec3.dot
  add_comm := fun _ _ => Vec3.ext (iadd_comm _ _) (iadd_comm _ _) (iadd_comm _ _)
  add_assoc := fun _ _ _ => Vec3.ext (iadd_assoc _ _ _) (iadd_assoc _ _ _) (iadd_assoc _ _ _)
  add_zero := fun _ => Vec3.ext (iadd_zero _) (iadd_zero _) (iadd_zero _)
  add_neg := fun _ => Vec3.ext (iadd_neg _) (iadd_neg _) (iadd_neg _)
  smul_add := fun _ _ _ => Vec3.ext (imul_add _ _ _) (imul_add _ _ _) (imul_add _ _ _)
  add_smul := fun _ _ _ => Vec3.ext (iadd_mul _ _ _) (iadd_mul _ _ _) (iadd_mul _ _ _)
  smul_smul := fun _ _ _ =>
    Vec3.ext (imul_assoc _ _ _).symm (imul_assoc _ _ _).symm (imul_assoc _ _ _).symm
  one_smul := fun _ => Vec3.ext (ione_mul _) (ione_mul _) (ione_mul _)
  zero_smul := fun _ => Vec3.ext (izero_mul _) (izero_mul _) (izero_mul _)
  dot_comm := Vec3.dot_comm
  dot_add_left := Vec3.dot_add_left
  dot_smul_left := Vec3.dot_smul_left
  dot_self_nonneg := Vec3.normSq_nonneg

/-- Scaled rank-1 projector matrix `A_u = u u^T` (`P_u = (1 / ||u||^2) A_u`). -/
def projMat (u : Vec3) : Mat3 := Mat3.outer u u

/-- Scaled orthogonal complement matrix `A_{u^⊥} = ||u||^2 I_3 - u u^T` (`P_{u^⊥} = I_3 - P_u`). -/
def perpMat (u : Vec3) : Mat3 :=
  Mat3.sub (Mat3.smul (Vec3.normSq u) Mat3.one) (Mat3.outer u u)

theorem projMat_symm (u : Vec3) : Mat3.transpose (projMat u) = projMat u :=
  Mat3.ext rfl (imul_comm _ _) (imul_comm _ _)
           (imul_comm _ _) rfl (imul_comm _ _)
           (imul_comm _ _) (imul_comm _ _) rfl

theorem perpMat_symm (u : Vec3) : Mat3.transpose (perpMat u) = perpMat u := by
  apply Mat3.ext
  · rfl
  · change Vec3.normSq u * 0 + -(u.y * u.x) = Vec3.normSq u * 0 + -(u.x * u.y)
    rw [imul_comm u.y u.x]
  · change Vec3.normSq u * 0 + -(u.z * u.x) = Vec3.normSq u * 0 + -(u.x * u.z)
    rw [imul_comm u.z u.x]
  · change Vec3.normSq u * 0 + -(u.x * u.y) = Vec3.normSq u * 0 + -(u.y * u.x)
    rw [imul_comm u.x u.y]
  · rfl
  · change Vec3.normSq u * 0 + -(u.z * u.y) = Vec3.normSq u * 0 + -(u.y * u.z)
    rw [imul_comm u.z u.y]
  · change Vec3.normSq u * 0 + -(u.x * u.z) = Vec3.normSq u * 0 + -(u.z * u.x)
    rw [imul_comm u.x u.z]
  · change Vec3.normSq u * 0 + -(u.y * u.z) = Vec3.normSq u * 0 + -(u.z * u.y)
    rw [imul_comm u.y u.z]
  · rfl

theorem projMat_mulVec (u x : Vec3) :
    Mat3.mulVec (projMat u) x = Vec3.smul (Vec3.dot u x) u := by
  apply Vec3.ext
  · exact ring_eq (env6 u.x u.y u.z x.x x.y x.z)
      (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 3))
                  (.mul (.mul (.var 0) (.var 1)) (.var 4)))
            (.mul (.mul (.var 0) (.var 2)) (.var 5)))
      (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
            (.var 0))
      rfl
  · exact ring_eq (env6 u.x u.y u.z x.x x.y x.z)
      (.add (.add (.mul (.mul (.var 1) (.var 0)) (.var 3))
                  (.mul (.mul (.var 1) (.var 1)) (.var 4)))
            (.mul (.mul (.var 1) (.var 2)) (.var 5)))
      (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
            (.var 1))
      rfl
  · exact ring_eq (env6 u.x u.y u.z x.x x.y x.z)
      (.add (.add (.mul (.mul (.var 2) (.var 0)) (.var 3))
                  (.mul (.mul (.var 2) (.var 1)) (.var 4)))
            (.mul (.mul (.var 2) (.var 2)) (.var 5)))
      (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
            (.var 2))
      rfl

/-- Universal matrix idempotence `(u u^T)^2 = ||u||^2 (u u^T)`. -/
theorem projMat_idemp (u : Vec3) :
    Mat3.mul (projMat u) (projMat u) = Mat3.smul (Vec3.normSq u) (projMat u) := by
  have entry (a b : Int) :
      (a * u.x) * (u.x * b) + (a * u.y) * (u.y * b) + (a * u.z) * (u.z * b) =
      (u.x * u.x + u.y * u.y + u.z * u.z) * (a * b) :=
    ring_eq (env6 a b u.x u.y u.z 0)
      (.add (.add (.mul (.mul (.var 0) (.var 2)) (.mul (.var 2) (.var 1)))
                  (.mul (.mul (.var 0) (.var 3)) (.mul (.var 3) (.var 1))))
            (.mul (.mul (.var 0) (.var 4)) (.mul (.var 4) (.var 1))))
      (.mul (.add (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))) (.mul (.var 4) (.var 4)))
            (.mul (.var 0) (.var 1)))
      rfl
  exact Mat3.ext (entry u.x u.x) (entry u.x u.y) (entry u.x u.z)
                 (entry u.y u.x) (entry u.y u.y) (entry u.y u.z)
                 (entry u.z u.x) (entry u.z u.y) (entry u.z u.z)

/-- Universal matrix complement idempotence `(||u||^2 I - u u^T)^2 = ||u||^2 (||u||^2 I - u u^T)`. -/
theorem perpMat_idemp (u : Vec3) :
    Mat3.mul (perpMat u) (perpMat u) = Mat3.smul (Vec3.normSq u) (perpMat u) := by
  unfold perpMat Mat3.sub
  rw [Mat3.add_mul, Mat3.mul_add, Mat3.mul_add]
  have hneg_smul (X : Mat3) : Mat3.neg X = Mat3.smul (-1) X := Mat3.alg.neg_eq_neg_one_smul X
  have hneg_r (X Y : Mat3) : Mat3.mul X (Mat3.neg Y) = Mat3.neg (Mat3.mul X Y) := by
    rw [hneg_smul Y, hneg_smul (Mat3.mul X Y)]
    exact Mat3.smul_mul_right (-1) X Y
  have hneg_l (X Y : Mat3) : Mat3.mul (Mat3.neg X) Y = Mat3.neg (Mat3.mul X Y) := by
    rw [hneg_smul X, hneg_smul (Mat3.mul X Y)]
    exact Mat3.smul_mul_left (-1) X Y
  have hneg_neg (X : Mat3) : Mat3.neg (Mat3.neg X) = X := by
    rw [hneg_smul (Mat3.neg X), hneg_smul X, Mat3.smul_smul]
    exact Mat3.one_smul X
  rw [hneg_r, hneg_l, hneg_r, hneg_l, hneg_neg]
  have hSS : Mat3.mul (Mat3.smul (Vec3.normSq u) Mat3.one) (Mat3.smul (Vec3.normSq u) Mat3.one) =
      Mat3.smul (Vec3.normSq u) (Mat3.smul (Vec3.normSq u) Mat3.one) := by
    rw [Mat3.smul_mul_left, Mat3.one_mul]
  have hSA : Mat3.mul (Mat3.smul (Vec3.normSq u) Mat3.one) (Mat3.outer u u) =
      Mat3.smul (Vec3.normSq u) (Mat3.outer u u) := by
    rw [Mat3.smul_mul_left, Mat3.one_mul]
  have hAS : Mat3.mul (Mat3.outer u u) (Mat3.smul (Vec3.normSq u) Mat3.one) =
      Mat3.smul (Vec3.normSq u) (Mat3.outer u u) := by
    rw [Mat3.smul_mul_right, Mat3.mul_one]
  have hAA : Mat3.mul (Mat3.outer u u) (Mat3.outer u u) =
      Mat3.smul (Vec3.normSq u) (Mat3.outer u u) := projMat_idemp u
  have hneg_add (X : Mat3) : Mat3.add (Mat3.neg X) X = Mat3.zero := Mat3.alg.neg_add X
  rw [hSS, hSA, hAS, hAA, Mat3.add_assoc,
      ← Mat3.add_assoc (Mat3.neg (Mat3.smul (Vec3.normSq u) (Mat3.outer u u))),
      Mat3.add_assoc (Mat3.neg (Mat3.smul (Vec3.normSq u) (Mat3.outer u u))),
      hneg_add, Mat3.add_zero, Mat3.smul_add]
  have hsmul_neg :
      Mat3.smul (Vec3.normSq u) (Mat3.neg (Mat3.outer u u)) =
      Mat3.neg (Mat3.smul (Vec3.normSq u) (Mat3.outer u u)) := by
    rw [hneg_smul (Mat3.outer u u),
        hneg_smul (Mat3.smul (Vec3.normSq u) (Mat3.outer u u)),
        Mat3.smul_smul, Mat3.smul_smul, imul_comm]
  rw [hsmul_neg]

/-- Verified `ScaledOrthProj` instance on 3D `Vec3` for any vector `u : Vec3`. -/
def rank1OrthProj (u : Vec3) : ScaledOrthProj vec3InnerSpace (Vec3.normSq u) where
  apply := Mat3.mulVec (projMat u)
  linear_add := fun x y => by
    change Mat3.mulVec (projMat u) (Vec3.add x y) =
      Vec3.add (Mat3.mulVec (projMat u) x) (Mat3.mulVec (projMat u) y)
    rw [projMat_mulVec, projMat_mulVec, projMat_mulVec, Vec3.dot_add_right]
    exact vec3InnerSpace.add_smul _ _ _
  linear_smul := fun c x => Mat3.mulVec_smul (projMat u) c x
  idempotent := fun x => by
    change Mat3.mulVec (projMat u) (Mat3.mulVec (projMat u) x) =
      Vec3.smul (Vec3.normSq u) (Mat3.mulVec (projMat u) x)
    rw [projMat_mulVec, projMat_mulVec, Vec3.dot_smul_right]
    apply Vec3.ext <;>
      exact ring_eq (env4 (Vec3.dot u x) (Vec3.normSq u) _ 0)
        (.mul (.mul (.var 0) (.var 1)) (.var 2))
        (.mul (.var 1) (.mul (.var 0) (.var 2)))
        rfl
  selfAdj := fun x y => by
    change Vec3.dot (Mat3.mulVec (projMat u) x) y = Vec3.dot x (Mat3.mulVec (projMat u) y)
    rw [Mat3.dot_mulVec_left, projMat_symm]

theorem rank1_perp_eq_mulVec (u x : Vec3) :
    (rank1OrthProj u).perp x = Mat3.mulVec (perpMat u) x := by
  apply Vec3.ext
  · exact ring_eq (env6 u.x u.y u.z x.x x.y x.z)
      (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 3))
            (.neg (.add (.add (.mul (.mul (.var 0) (.var 0)) (.var 3)) (.mul (.mul (.var 0) (.var 1)) (.var 4)))
                        (.mul (.mul (.var 0) (.var 2)) (.var 5)))))
      (.add (.add (.mul (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.const 1))
                              (.neg (.mul (.var 0) (.var 0)))) (.var 3))
                  (.mul (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.const 0))
                              (.neg (.mul (.var 0) (.var 1)))) (.var 4)))
            (.mul (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.const 0))
                        (.neg (.mul (.var 0) (.var 2)))) (.var 5)))
      rfl
  · exact ring_eq (env6 u.x u.y u.z x.x x.y x.z)
      (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 4))
            (.neg (.add (.add (.mul (.mul (.var 1) (.var 0)) (.var 3)) (.mul (.mul (.var 1) (.var 1)) (.var 4)))
                        (.mul (.mul (.var 1) (.var 2)) (.var 5)))))
      (.add (.add (.mul (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.const 0))
                              (.neg (.mul (.var 1) (.var 0)))) (.var 3))
                  (.mul (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.const 1))
                              (.neg (.mul (.var 1) (.var 1)))) (.var 4)))
            (.mul (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.const 0))
                        (.neg (.mul (.var 1) (.var 2)))) (.var 5)))
      rfl
  · exact ring_eq (env6 u.x u.y u.z x.x x.y x.z)
      (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.var 5))
            (.neg (.add (.add (.mul (.mul (.var 2) (.var 0)) (.var 3)) (.mul (.mul (.var 2) (.var 1)) (.var 4)))
                        (.mul (.mul (.var 2) (.var 2)) (.var 5)))))
      (.add (.add (.mul (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.const 0))
                              (.neg (.mul (.var 2) (.var 0)))) (.var 3))
                  (.mul (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.const 0))
                              (.neg (.mul (.var 2) (.var 1)))) (.var 4)))
            (.mul (.add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 2))) (.const 1))
                        (.neg (.mul (.var 2) (.var 2)))) (.var 5)))
      rfl

/-- Exact 3D Pythagorean Energy Split for `P_{u^⊥}` and `P_u`:
    `||A_{u^⊥} x||^2 + ||A_u x||^2 = ||u||^4 * ||x||^2`. -/
theorem rank1_pythagorean_split (u x : Vec3) :
    Vec3.normSq (Mat3.mulVec (perpMat u) x) + Vec3.normSq (Mat3.mulVec (projMat u) x) =
    (Vec3.normSq u * Vec3.normSq u) * Vec3.normSq x := by
  rw [← rank1_perp_eq_mulVec]
  exact (rank1OrthProj u).pythagorean_energy_split x

/-- Exact `RatZ` Pythagorean Energy Split: `||P_{u^⊥} x||^2 + ||P_u x||^2 = ||x||^2`. -/
theorem rank1_pythagorean_split_rat {u : Vec3} (hu : (0 : Int) < Vec3.normSq u) (x : Vec3) :
    let s2 := Vec3.normSq u * Vec3.normSq u
    let hs2 : (0 : Int) < s2 := imul_pos hu hu
    RatZ.eqv
      (RatZ.add ⟨Vec3.normSq (Mat3.mulVec (perpMat u) x), s2, hs2⟩
                ⟨Vec3.normSq (Mat3.mulVec (projMat u) x), s2, hs2⟩)
      (RatZ.ofInt (Vec3.normSq x)) := by
  intro s2 hs2
  change (Vec3.normSq (Mat3.mulVec (perpMat u) x) * s2 +
          Vec3.normSq (Mat3.mulVec (projMat u) x) * s2) * 1 =
    Vec3.normSq x * (s2 * s2)
  rw [imul_one, ← iadd_mul, rank1_pythagorean_split, imul_comm (s2) (Vec3.normSq x), imul_assoc]

/-- Exact Symbolic Commutator Formula for Orthoprojector vs Oblique Diagonal Scaling:
    `[||u||^2 P_{u^⊥}, diag(d0, d1, d2)]_{ij} = u_i u_j (d_i - d_j)` for ALL `u, d0, d1, d2`. -/
private theorem mat3_comm_diag (A : Mat3) (d0 d1 d2 : Int) :
    Mat3.comm A (Mat3.diag d0 d1 d2) =
    ⟨0, A.m01 * (d1 - d0), A.m02 * (d2 - d0),
     A.m10 * (d0 - d1), 0, A.m12 * (d2 - d1),
     A.m20 * (d0 - d2), A.m21 * (d1 - d2), 0⟩ := by
  apply Mat3.ext <;> dsimp only [Mat3.comm, Mat3.sub, Mat3.add, Mat3.neg, Mat3.mul, Mat3.diag]
  · rw [imul_zero, imul_zero, izero_mul, izero_mul, iadd_zero, iadd_zero, iadd_zero, iadd_zero,
        imul_comm d0 A.m00, iadd_neg]
  · rw [imul_zero, imul_zero, izero_mul, izero_mul, izero_add, iadd_zero, iadd_zero, iadd_zero,
        imul_comm d0 A.m01, ← isub_eq, ← imul_sub]
  · rw [imul_zero, imul_zero, izero_mul, izero_mul, iadd_zero, izero_add, iadd_zero, iadd_zero,
        imul_comm d0 A.m02, ← isub_eq, ← imul_sub]
  · rw [imul_zero, imul_zero, izero_mul, izero_mul, iadd_zero, iadd_zero, izero_add, iadd_zero,
        imul_comm d1 A.m10, ← isub_eq, ← imul_sub]
  · rw [imul_zero, imul_zero, izero_mul, izero_mul, izero_add, iadd_zero, izero_add, iadd_zero,
        imul_comm d1 A.m11, iadd_neg]
  · rw [imul_zero, imul_zero, izero_mul, izero_mul, iadd_zero, izero_add, izero_add, iadd_zero,
        imul_comm d1 A.m12, ← isub_eq, ← imul_sub]
  · rw [imul_zero, imul_zero, izero_mul, izero_mul, iadd_zero, iadd_zero, iadd_zero, izero_add,
        imul_comm d2 A.m20, ← isub_eq, ← imul_sub]
  · rw [imul_zero, imul_zero, izero_mul, izero_mul, izero_add, iadd_zero, iadd_zero, izero_add,
        imul_comm d2 A.m21, ← isub_eq, ← imul_sub]
  · rw [imul_zero, imul_zero, izero_mul, izero_mul, izero_add, izero_add, izero_add,
        imul_comm d2 A.m22, iadd_neg]

theorem perpMat_diag_comm_formula (u : Vec3) (d0 d1 d2 : Int) :
    Mat3.comm (perpMat u) (Mat3.diag d0 d1 d2) =
    ⟨0, u.x * u.y * (d0 - d1), u.x * u.z * (d0 - d2),
     u.y * u.x * (d1 - d0), 0, u.y * u.z * (d1 - d2),
     u.z * u.x * (d2 - d0), u.z * u.y * (d2 - d1), 0⟩ := by
  rw [mat3_comm_diag]
  have offEntry (s a b di dj : Int) :
      (s * 0 + -(a * b)) * (dj - di) = a * b * (di - dj) :=
    ring_eq (env6 s a b di dj 0)
      (.mul (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.var 2))))
            (.sub (.var 4) (.var 3)))
      (.mul (.mul (.var 1) (.var 2)) (.sub (.var 3) (.var 4)))
      rfl
  exact Mat3.ext rfl (offEntry _ _ _ _ _) (offEntry _ _ _ _ _)
                 (offEntry _ _ _ _ _) rfl (offEntry _ _ _ _ _)
                 (offEntry _ _ _ _ _) (offEntry _ _ _ _ _) rfl

/-- Universal Non-Commuting Oblique Obstruction:
    whenever `u_x != 0`, `u_y != 0`, and `d0 != d1`, `[||u||^2 P_{u^⊥}, diag(d0, d1, d2)] != 0`. -/
theorem oblique_diag_breaks_commutativity {u : Vec3} {d0 d1 d2 : Int}
    (hux : u.x ≠ 0) (huy : u.y ≠ 0) (hd : d0 ≠ d1) :
    Mat3.comm (perpMat u) (Mat3.diag d0 d1 d2) ≠ Mat3.zero := by
  rw [perpMat_diag_comm_formula]
  intro heq
  have h01 : u.x * u.y * (d0 - d1) = 0 := congrArg Mat3.m01 heq
  match ieq_zero_or_eq_zero_of_mul_eq_zero h01 with
  | Or.inl hxy =>
    match ieq_zero_or_eq_zero_of_mul_eq_zero hxy with
    | Or.inl hx => exact hux hx
    | Or.inr hy => exact huy hy
  | Or.inr hsub => exact hd (ieq_of_sub_eq_zero hsub)

/-! ## Part 4: Concrete Exact Rational Witnesses (`u = (1, 2, 2)`, `||u||^2 = 9`) -/

def witnessU : Vec3 := ⟨1, 2, 2⟩
def witnessXInit : Vec3 := ⟨-1, 4, 1⟩
def witnessXPerp : Vec3 := ⟨-2, 2, -1⟩
def witnessDOblique : Mat3 := Mat3.diag 4 1 1

/-- Witness 1 (Exact 1-Pulse Radial + Orthoprojector Fixed Point in `S^2 ∩ Q^3`):
    For `u = (1, 2, 2)` (`||u||^2 = 9`) and `x = (-1, 4, 1)` (`||x||^2 = 18`):
    - `P_u x = (1, 2, 2)` (`||P_u x||^2 = 9`), `P_{u^⊥} x = (-2, 2, -1)` (`||P_{u^⊥} x||^2 = 9 = 3^2`),
      matching Pythagorean energy split `9 + 9 = 18`.
    - Normalized point `z_1 = (-2/3, 2/3, -1/3)` has `||z_1||^2 = 1` in `RatZ`, lies strictly
      in `W^⊥` (`u · z_1 = 0`), and is fixed identically by every subsequent `P_{u^⊥}` pulse. -/
theorem witness_exact_one_pulse_sphere_fixed_point :
    Vec3.normSq witnessU = 9 ∧
    Vec3.normSq witnessXInit = 18 ∧
    Mat3.mulVec (projMat witnessU) witnessXInit = Vec3.smul 9 witnessU ∧
    Mat3.mulVec (perpMat witnessU) witnessXInit = Vec3.smul 9 witnessXPerp ∧
    Vec3.dot witnessU witnessXPerp = 0 ∧
    Vec3.normSq witnessXPerp = 9 ∧
    -- Exact unit-sphere norm ||z_1||^2 = ((-2)^2 + 2^2 + (-1)^2) / 3^2 = 1 in RatZ:
    RatZ.eqv ⟨Vec3.normSq witnessXPerp, 3 * 3, by decide⟩ RatZ.one ∧
    -- Second pulse leaves z_1 = (1/3) (-2, 2, -1) identically fixed (P_{u^⊥} z_1 = z_1):
    Mat3.mulVec (perpMat witnessU) witnessXPerp = Vec3.smul 9 witnessXPerp :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl⟩

/-- Witness 2 (Oblique Scaling `D = diag(4, 1, 1)` Breaks Commutativity, Idempotence &
    1-Pulse Convergence — Strictly Non-Collinear 3-Ray Multi-Pulse Trajectory in `W^⊥`):
    Starting from `x_0 = (-2, 2, -1) ∈ W^⊥`:
    - `[9 P_{u^⊥}, D]_{01} = 6 != 0` (commutator obstruction).
    - `u · (D x_0) = -6 != 0` (oblique scaling leaks out of `W^⊥`).
    - Pulse 1: `9 x_1 = A_{u^⊥} (D x_0) = (-66, 30, 3)` (i.e. `x_1 = (-22/3, 10/3, 1/3)`).
    - Pulse 2: `81 x_2 = A_{u^⊥} (D (9 x_1)) = (-2178, 666, 423)` (i.e. `x_2 = (-242/9, 74/9, 47/9)`).
    - All three cross products `x_0 × (9 x_1)`, `(9 x_1) × (81 x_2)`, `x_0 × (81 x_2)` are
      strictly non-zero, proving `x_0, x_1, x_2` lie on THREE PAIRWISE DISTINCT RAYS in `W^⊥`
      (so even with radial sphere normalization `P_{S^2}`, neither pulse 1 nor pulse 2 is fixed!). -/
def obliquePulse1 : Vec3 := Mat3.mulVec (perpMat witnessU) (Mat3.mulVec witnessDOblique witnessXPerp)
def obliquePulse2 : Vec3 := Mat3.mulVec (perpMat witnessU) (Mat3.mulVec witnessDOblique obliquePulse1)

theorem witness_oblique_scaling_multi_pulse_trajectory :
    (Mat3.comm (perpMat witnessU) witnessDOblique).m01 = 6 ∧
    Mat3.comm (perpMat witnessU) witnessDOblique ≠ Mat3.zero ∧
    Vec3.dot witnessU (Mat3.mulVec witnessDOblique witnessXPerp) = -6 ∧
    obliquePulse1 = ⟨-66, 30, 3⟩ ∧
    Vec3.dot witnessU obliquePulse1 = 0 ∧
    obliquePulse2 = ⟨-2178, 666, 423⟩ ∧
    Vec3.dot witnessU obliquePulse2 = 0 ∧
    Vec3.cross witnessXPerp obliquePulse1 = ⟨36, 72, 72⟩ ∧
    (Vec3.cross witnessXPerp obliquePulse1).x ≠ 0 ∧
    Vec3.cross obliquePulse1 obliquePulse2 = ⟨10692, 21384, 21384⟩ ∧
    (Vec3.cross obliquePulse1 obliquePulse2).x ≠ 0 ∧
    Vec3.cross witnessXPerp obliquePulse2 = ⟨1512, 3024, 3024⟩ ∧
    (Vec3.cross witnessXPerp obliquePulse2).x ≠ 0 :=
  ⟨rfl,
   oblique_diag_breaks_commutativity (by decide) (by decide) (by decide),
   rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, by decide, rfl, by decide⟩

/-- Universal non-collinearity corollary for the oblique witness:
    NO scalar `c, d : Int` with `d != 0` satisfies `d • x_1 = c • x_0` or `d • x_2 = c • x_1`,
    proving genuine projective/radial non-idempotence of `P_{u^⊥} ∘ D`. -/
theorem witness_oblique_not_projectively_idempotent :
    (∀ c d : Int, d ≠ 0 → Vec3.smul d obliquePulse1 ≠ Vec3.smul c witnessXPerp) ∧
    (∀ c d : Int, d ≠ 0 → Vec3.smul d obliquePulse2 ≠ Vec3.smul c obliquePulse1) := by
  constructor
  · intro c d hd heq
    have hcr : Vec3.cross witnessXPerp (Vec3.smul d obliquePulse1) =
               Vec3.cross witnessXPerp (Vec3.smul c witnessXPerp) := congrArg (Vec3.cross witnessXPerp) heq
    have hx : (Vec3.cross witnessXPerp (Vec3.smul d obliquePulse1)).x =
              (Vec3.cross witnessXPerp (Vec3.smul c witnessXPerp)).x := congrArg Vec3.x hcr
    have hlhs : (Vec3.cross witnessXPerp (Vec3.smul d obliquePulse1)).x = d * 36 :=
      ring_eq (env4 d 0 0 0)
        (.sub (.mul (.const 2) (.mul (.var 0) (.const 3)))
              (.mul (.const (-1)) (.mul (.var 0) (.const 30))))
        (.mul (.var 0) (.const 36))
        rfl
    have hrhs : (Vec3.cross witnessXPerp (Vec3.smul c witnessXPerp)).x = 0 :=
      ring_eq (env4 c 0 0 0)
        (.sub (.mul (.const 2) (.mul (.var 0) (.const (-1))))
              (.mul (.const (-1)) (.mul (.var 0) (.const 2))))
        (.const 0)
        rfl
    rw [hlhs, hrhs] at hx
    match ieq_zero_or_eq_zero_of_mul_eq_zero hx with
    | Or.inl hd0 => exact hd hd0
    | Or.inr h36 => exact (by decide : (36 : Int) ≠ 0) h36
  · intro c d hd heq
    have hcr : Vec3.cross obliquePulse1 (Vec3.smul d obliquePulse2) =
               Vec3.cross obliquePulse1 (Vec3.smul c obliquePulse1) := congrArg (Vec3.cross obliquePulse1) heq
    have hx : (Vec3.cross obliquePulse1 (Vec3.smul d obliquePulse2)).x =
              (Vec3.cross obliquePulse1 (Vec3.smul c obliquePulse1)).x := congrArg Vec3.x hcr
    have hlhs : (Vec3.cross obliquePulse1 (Vec3.smul d obliquePulse2)).x = d * 10692 :=
      ring_eq (env4 d 0 0 0)
        (.sub (.mul (.const 30) (.mul (.var 0) (.const 423)))
              (.mul (.const 3) (.mul (.var 0) (.const 666))))
        (.mul (.var 0) (.const 10692))
        rfl
    have hrhs : (Vec3.cross obliquePulse1 (Vec3.smul c obliquePulse1)).x = 0 :=
      ring_eq (env4 c 0 0 0)
        (.sub (.mul (.const 30) (.mul (.var 0) (.const 3)))
              (.mul (.const 3) (.mul (.var 0) (.const 30))))
        (.const 0)
        rfl
    rw [hlhs, hrhs] at hx
    match ieq_zero_or_eq_zero_of_mul_eq_zero hx with
    | Or.inl hd0 => exact hd hd0
    | Or.inr hnz => exact (by decide : (10692 : Int) ≠ 0) hnz

end OrthogonalRadialWave
end ContinuumWaveAlgebra
