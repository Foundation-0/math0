/-
Quasimetric Signed 3-Cycle Holonomy, Discrete Helmholtz-Hodge Decomposition,
Cooperative Bilinear Synergy, and Non-Riemannian Sub-Additivity Obstructions.

SPDX-License-Identifier: MIT

Pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero `sorry`, zero `axiom`,
zero `admit`, zero `partial`, zero `unsafe`, zero `native_decide`, literal `[]` axioms —
zero `Classical.choice`, zero `propext`, zero `Quot.sound`).
-/

import IntRingZeroAxiom

namespace InversePsychophysics

open ZeroAxiomInt

/-! ## 1. Quasimetric Signed 3-Cycle Holonomy & Exact Tversky Obstruction -/

/-- Antisymmetric (skew) part of an arbitrary pairwise dissimilarity `D`. -/
def skewPart {V : Type} (D : V → V → Int) (x y : V) : Int :=
  D x y - D y x

/-- Symmetric part of an arbitrary pairwise dissimilarity `D`. -/
def symPart {V : Type} (D : V → V → Int) (x y : V) : Int :=
  D x y + D y x

/-- Simplicial 0-coboundary (discrete gradient / Tversky prominence potential). -/
def delta0 {V : Type} (phi : V → Int) (x y : V) : Int :=
  phi y - phi x

/-- Simplicial 1-coboundary (discrete curl on ordered 3-cycles). -/
def delta1 {V : Type} (A : V → V → Int) (x y z : V) : Int :=
  A x y + A y z + A z x

/-- Signed 3-cycle quasimetric holonomy excess: forward loop minus reverse loop. -/
def holonomy3 {V : Type} (D : V → V → Int) (x y z : V) : Int :=
  (D x y + D y z + D z x) - (D x z + D z y + D y x)

theorem skewPart_antisym {V : Type} (D : V → V → Int) (x y : V) :
    skewPart D x y = - skewPart D y x := by
  unfold skewPart
  let env : Nat → Int := fun | 0 => D x y | 1 => D y x | _ => 0
  exact z_lin_eq env (.sub (.var 0) (.var 1)) (.neg (.sub (.var 1) (.var 0))) rfl

theorem skewPart_diag {V : Type} (D : V → V → Int) (x : V) :
    skewPart D x x = 0 := by
  unfold skewPart
  exact z_sub_self (D x x)

theorem symPart_comm {V : Type} (D : V → V → Int) (x y : V) :
    symPart D x y = symPart D y x := by
  unfold symPart
  exact z_add_comm (D x y) (D y x)

theorem decompose_twice {V : Type} (D : V → V → Int) (x y : V) :
    symPart D x y + skewPart D x y = 2 * D x y := by
  unfold symPart skewPart
  let env : Nat → Int := fun | 0 => D x y | 1 => D y x | _ => 0
  exact z_lin_eq env
    (.add (.add (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
    (.scale 2 (.var 0))
    rfl

/-- Exact identity: signed 3-cycle holonomy excess equals discrete curl of the skew part. -/
theorem holonomy3_eq_delta1_skew {V : Type} (D : V → V → Int) (x y z : V) :
    holonomy3 D x y z = delta1 (skewPart D) x y z := by
  unfold holonomy3 delta1 skewPart
  let env : Nat → Int := fun
    | 0 => D x y | 1 => D y z | 2 => D z x
    | 3 => D x z | 4 => D z y | 5 => D y x | _ => 0
  exact z_lin_eq env
    (.sub (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 3) (.var 4)) (.var 5)))
    (.add (.add (.sub (.var 0) (.var 5)) (.sub (.var 1) (.var 4))) (.sub (.var 2) (.var 3)))
    rfl

/-- Exact simplicial cohomology identity: `delta1 ∘ delta0 = 0`. -/
theorem delta1_delta0_eq_zero {V : Type} (phi : V → Int) (x y z : V) :
    delta1 (delta0 phi) x y z = 0 := by
  unfold delta1 delta0
  let env : Nat → Int := fun | 0 => phi x | 1 => phi y | 2 => phi z | _ => 0
  exact z_lin_eq env
    (.add (.add (.sub (.var 1) (.var 0)) (.sub (.var 2) (.var 1))) (.sub (.var 0) (.var 2)))
    (.const 0)
    rfl

/-- Tversky Contrast Model Obstruction Theorem:
    Any quasimetric of the form `D(x,y) = S(x,y) + (phi(y) - phi(x))` with `S` symmetric
    has identically zero signed 3-cycle holonomy on every triple `(x, y, z)`. -/
theorem tversky_holonomy_zero {V : Type} (S : V → V → Int) (phi : V → Int)
    (hS : ∀ a b, S a b = S b a) (x y z : V) :
    holonomy3 (fun a b => S a b + delta0 phi a b) x y z = 0 := by
  unfold holonomy3 delta0
  dsimp only
  rw [hS x z, hS z y, hS y x]
  let env : Nat → Int := fun
    | 0 => S x y | 1 => S y z | 2 => S z x
    | 3 => phi x | 4 => phi y | 5 => phi z | _ => 0
  exact z_lin_eq env
    (.sub
      (.add (.add (.add (.var 0) (.sub (.var 4) (.var 3))) (.add (.var 1) (.sub (.var 5) (.var 4))))
            (.add (.var 2) (.sub (.var 3) (.var 5))))
      (.add (.add (.add (.var 2) (.sub (.var 5) (.var 3))) (.add (.var 1) (.sub (.var 4) (.var 5))))
            (.add (.var 0) (.sub (.var 3) (.var 4)))))
    (.const 0)
    rfl

/-- Contrapositive Witness Theorem:
    A single triple `(x, y, z)` with nonzero signed 3-cycle holonomy obstructs every
    representation of `D` as `symmetric metric + scalar prominence potential`. -/
theorem nonzero_holonomy_obstructs_tversky {V : Type} (D : V → V → Int)
    (x y z : V) (hH : holonomy3 D x y z ≠ 0) :
    ¬ ∃ (S : V → V → Int) (phi : V → Int),
        (∀ a b, S a b = S b a) ∧ (∀ a b, D a b = S a b + delta0 phi a b) := by
  intro ⟨S, phi, hS, hEq⟩
  have hEqH : holonomy3 D x y z = holonomy3 (fun a b => S a b + delta0 phi a b) x y z := by
    unfold holonomy3
    rw [hEq x y, hEq y z, hEq z x, hEq x z, hEq z y, hEq y x]
  rw [tversky_holonomy_zero S phi hS x y z] at hEqH
  exact hH hEqH

/-! ## 2. Canonical Symplectic 2-Form Witness (Non-Vacuity & Exact Area Law) -/

/-- Canonical symplectic bilinear form `omega(u, v) = u.1 * v.2 - u.2 * v.1` on `Int × Int`. -/
def sympForm (u v : Int × Int) : Int :=
  u.1 * v.2 - u.2 * v.1

/-- Signed 3-cycle holonomy of the symplectic 2-form equals twice the signed triangle area. -/
theorem sympForm_holonomy_eq_twice_area (u v w : Int × Int) :
    holonomy3 sympForm u v w =
      2 * ((v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1)) := by
  rcases u with ⟨u1, u2⟩
  rcases v with ⟨v1, v2⟩
  rcases w with ⟨w1, w2⟩
  unfold holonomy3 sympForm
  dsimp only
  rw [z_sub_mul v1 u1 (w2 - u2), z_mul_sub v1 w2 u2, z_mul_sub u1 w2 u2]
  rw [z_sub_mul v2 u2 (w1 - u1), z_mul_sub v2 w1 u1, z_mul_sub u2 w1 u1]
  rw [z_mul_comm u2 u1, z_mul_comm u2 v1, z_mul_comm w2 u1, z_mul_comm v2 u1,
      z_mul_comm u2 w1, z_mul_comm w2 v1, z_mul_comm w1 v2]
  let env : Nat → Int := fun
    | 0 => u1 * v2 | 1 => v1 * u2 | 2 => v1 * w2
    | 3 => v2 * w1 | 4 => w1 * u2 | 5 => u1 * w2 | 6 => u1 * u2 | _ => 0
  exact z_lin_eq env
    (.sub
      (.add (.add (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3))) (.sub (.var 4) (.var 5)))
      (.add (.add (.sub (.var 5) (.var 4)) (.sub (.var 3) (.var 2))) (.sub (.var 1) (.var 0))))
    (.scale 2
      (.sub
        (.sub (.sub (.var 2) (.var 1)) (.sub (.var 5) (.var 6)))
        (.sub (.sub (.var 3) (.var 0)) (.sub (.var 4) (.var 6)))))
    rfl

/-- Constructive non-vacuity witness: symplectic form is not representable by any Tversky model. -/
theorem sympForm_not_tversky :
    ¬ ∃ (S : (Int × Int) → (Int × Int) → Int) (phi : (Int × Int) → Int),
        (∀ a b, S a b = S b a) ∧ (∀ a b, sympForm a b = S a b + delta0 phi a b) := by
  apply nonzero_holonomy_obstructs_tversky sympForm (0, 0) (1, 0) (0, 1)
  intro h
  cases h

/-! ## 3. Exact Finite Discrete Helmholtz-Hodge Orthogonality on `K_n` -/

/-- Exact integer sum over a finite list of vertices. -/
def listSum {V : Type} (f : V → Int) : List V → Int
  | [] => 0
  | x :: xs => f x + listSum f xs

/-- Constructive congruence lemma avoiding `funext` (zero `Quot.sound` / `propext`). -/
private theorem listSum_congr {V : Type} (f g : V → Int) (vs : List V)
    (h : ∀ x, f x = g x) : listSum f vs = listSum g vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    change f x + listSum f xs = g x + listSum g xs
    rw [h x, ih]

theorem listSum_add {V : Type} (f g : V → Int) (vs : List V) :
    listSum (fun x => f x + g x) vs = listSum f vs + listSum g vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + listSum (fun x => f x + g x) xs = (f x + listSum f xs) + (g x + listSum g xs)
    rw [ih]
    let env : Nat → Int := fun | 0 => f x | 1 => g x | 2 => listSum f xs | 3 => listSum g xs | _ => 0
    exact z_lin_eq env
      (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
      (.add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))
      rfl

theorem listSum_sub {V : Type} (f g : V → Int) (vs : List V) :
    listSum (fun x => f x - g x) vs = listSum f vs - listSum g vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    change (f x - g x) + listSum (fun x => f x - g x) xs = (f x + listSum f xs) - (g x + listSum g xs)
    rw [ih]
    let env : Nat → Int := fun | 0 => f x | 1 => g x | 2 => listSum f xs | 3 => listSum g xs | _ => 0
    exact z_lin_eq env
      (.add (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3)))
      (.sub (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))
      rfl

theorem listSum_const {V : Type} (c : Int) (vs : List V) :
    listSum (fun _ => c) vs = (vs.length : Int) * c := by
  induction vs with
  | nil =>
    change (0 : Int) = 0 * c
    exact (z_zero_mul c).symm
  | cons x xs ih =>
    change c + listSum (fun _ => c) xs = Int.ofNat (Nat.succ xs.length) * c
    rw [ih]
    have hnat : Int.ofNat (Nat.succ xs.length) = Int.ofNat xs.length + 1 := rfl
    rw [hnat, z_add_mul, z_one_mul, z_add_comm]
    rfl

theorem listSum_mul_left {V : Type} (c : Int) (f : V → Int) (vs : List V) :
    listSum (fun x => c * f x) vs = c * listSum f vs := by
  induction vs with
  | nil =>
    change (0 : Int) = c * 0
    exact (z_mul_zero c).symm
  | cons x xs ih =>
    change c * f x + listSum (fun x => c * f x) xs = c * (f x + listSum f xs)
    rw [ih, z_mul_add]

theorem listSum_zero {V : Type} (vs : List V) :
    listSum (fun _ => (0 : Int)) vs = 0 := by
  induction vs with
  | nil => rfl
  | cons _ xs ih =>
    change 0 + listSum (fun _ => (0 : Int)) xs = 0
    rw [ih]
    rfl

theorem listSum_swap {V : Type} (f : V → V → Int) (xs ys : List V) :
    listSum (fun x => listSum (fun y => f x y) ys) xs =
    listSum (fun y => listSum (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    change (0 : Int) = listSum (fun _ => (0 : Int)) ys
    exact (listSum_zero ys).symm
  | cons x xs' ihx =>
    change listSum (fun y => f x y) ys + listSum (fun x => listSum (fun y => f x y) ys) xs'
         = listSum (fun y => f x y + listSum (fun x => f x y) xs') ys
    rw [ihx, listSum_add]

theorem listSum_neg {V : Type} (f : V → Int) (vs : List V) :
    listSum (fun x => - f x) vs = - listSum f vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    change (- f x) + listSum (fun x => - f x) xs = -(f x + listSum f xs)
    rw [ih, z_neg_add]

/-- Double sum of any skew-symmetric 1-cochain over `vs × vs` vanishes identically. -/
theorem skew_double_sum_zero {V : Type} (A : V → V → Int)
    (hA : ∀ x y, A x y = - A y x) (vs : List V) :
    listSum (fun x => listSum (fun y => A x y) vs) vs = 0 := by
  have hSwap : listSum (fun x => listSum (fun y => A x y) vs) vs =
               - listSum (fun x => listSum (fun y => A x y) vs) vs := by
    calc
      listSum (fun x => listSum (fun y => A x y) vs) vs
          = listSum (fun x => listSum (fun y => - A y x) vs) vs := by
              apply listSum_congr
              intro x
              apply listSum_congr
              intro y
              exact hA x y
      _ = listSum (fun x => - listSum (fun y => A y x) vs) vs := by
              apply listSum_congr
              intro x
              exact listSum_neg (fun y => A y x) vs
      _ = - listSum (fun x => listSum (fun y => A y x) vs) vs := by
              exact listSum_neg (fun x => listSum (fun y => A y x) vs) vs
      _ = - listSum (fun y => listSum (fun x => A y x) vs) vs := by
              rw [listSum_swap]
  exact z_eq_zero_of_eq_neg hSwap

/-- Scaled Tversky Hodge potential `n * phi(x) = - sum_{w in vs} A(x, w)` (exact, zero division). -/
def scaledPhi {V : Type} (A : V → V → Int) (vs : List V) (x : V) : Int :=
  - listSum (fun w => A x w) vs

/-- Scaled Hodge gradient component `(n * A_grad)(x, y) = n*phi(y) - n*phi(x)`. -/
def scaledGrad {V : Type} (A : V → V → Int) (vs : List V) (x y : V) : Int :=
  delta0 (scaledPhi A vs) x y

/-- Scaled Hodge curl component `(n * A_curl)(x, y) = n * A(x, y) - (n * A_grad)(x, y)`. -/
def scaledCurl {V : Type} (A : V → V → Int) (vs : List V) (x y : V) : Int :=
  (vs.length : Int) * A x y - scaledGrad A vs x y

/-- Divergence-Free Law: every row sum of the discrete Hodge curl vanishes identically. -/
theorem scaledCurl_div_free {V : Type} (A : V → V → Int)
    (hA : ∀ x y, A x y = - A y x) (vs : List V) (x : V) :
    listSum (fun y => scaledCurl A vs x y) vs = 0 := by
  unfold scaledCurl scaledGrad delta0 scaledPhi
  rw [listSum_sub, listSum_mul_left, listSum_sub, listSum_neg, listSum_const, z_mul_neg]
  have hZero := skew_double_sum_zero A hA vs
  change (vs.length : Int) * listSum (fun y => A x y) vs -
         (- listSum (fun y => listSum (fun w => A y w) vs) vs -
          - ((vs.length : Int) * listSum (fun y => A x y) vs)) = 0
  rw [hZero]
  let env : Nat → Int := fun | 0 => (vs.length : Int) * listSum (fun y => A x y) vs | _ => 0
  exact z_lin_eq env (.sub (.var 0) (.sub (.neg (.const 0)) (.neg (.var 0)))) (.const 0) rfl

/-- The scaled curl preserves skew-symmetry. -/
theorem scaledCurl_antisym {V : Type} (A : V → V → Int)
    (hA : ∀ x y, A x y = - A y x) (vs : List V) (x y : V) :
    scaledCurl A vs x y = - scaledCurl A vs y x := by
  unfold scaledCurl scaledGrad delta0 scaledPhi
  have hxy := hA x y
  rw [hxy, z_mul_neg]
  let env : Nat → Int := fun
    | 0 => (vs.length : Int) * A y x
    | 1 => listSum (fun w => A y w) vs
    | 2 => listSum (fun w => A x w) vs | _ => 0
  exact z_lin_eq env
    (.sub (.neg (.var 0)) (.sub (.neg (.var 1)) (.neg (.var 2))))
    (.neg (.sub (.var 0) (.sub (.neg (.var 2)) (.neg (.var 1)))))
    rfl

/-- The scaled curl preserves exact 3-cycle holonomy up to factor `n = |vs|`. -/
theorem scaledCurl_delta1 {V : Type} (A : V → V → Int) (vs : List V) (x y z : V) :
    delta1 (scaledCurl A vs) x y z = (vs.length : Int) * delta1 A x y z := by
  unfold delta1 scaledCurl scaledGrad delta0
  rw [z_mul_add, z_mul_add]
  let env : Nat → Int := fun
    | 0 => (vs.length : Int) * A x y
    | 1 => (vs.length : Int) * A y z
    | 2 => (vs.length : Int) * A z x
    | 3 => scaledPhi A vs x
    | 4 => scaledPhi A vs y
    | 5 => scaledPhi A vs z | _ => 0
  exact z_lin_eq env
    (.add (.add (.sub (.var 0) (.sub (.var 4) (.var 3)))
                (.sub (.var 1) (.sub (.var 5) (.var 4))))
          (.sub (.var 2) (.sub (.var 3) (.var 5))))
    (.add (.add (.var 0) (.var 1)) (.var 2))
    rfl

/-- Exact Discrete Helmholtz-Hodge Orthogonality Theorem on `K_n`:
    `<n * A_grad, n * A_curl>_F = 0` identically for every skew-symmetric `A` on every finite `vs`. -/
theorem hodge_grad_curl_orthogonal {V : Type} (A : V → V → Int)
    (hA : ∀ x y, A x y = - A y x) (vs : List V) :
    listSum (fun x => listSum (fun y => scaledGrad A vs x y * scaledCurl A vs x y) vs) vs = 0 := by
  have hSplit :
      listSum (fun x => listSum (fun y => scaledGrad A vs x y * scaledCurl A vs x y) vs) vs =
      listSum (fun x => listSum (fun y => scaledPhi A vs y * scaledCurl A vs x y) vs) vs -
      listSum (fun x => listSum (fun y => scaledPhi A vs x * scaledCurl A vs x y) vs) vs := by
    rw [← listSum_sub]
    apply listSum_congr
    intro x
    rw [← listSum_sub]
    apply listSum_congr
    intro y
    unfold scaledGrad delta0
    exact z_sub_mul (scaledPhi A vs y) (scaledPhi A vs x) (scaledCurl A vs x y)
  rw [hSplit]
  have hTerm2 : listSum (fun x => listSum (fun y => scaledPhi A vs x * scaledCurl A vs x y) vs) vs = 0 := by
    have hInner : ∀ x, listSum (fun y => scaledPhi A vs x * scaledCurl A vs x y) vs = 0 := by
      intro x
      rw [listSum_mul_left, scaledCurl_div_free A hA vs x, z_mul_zero]
    have hEq : listSum (fun x => listSum (fun y => scaledPhi A vs x * scaledCurl A vs x y) vs) vs =
               listSum (fun _ => (0 : Int)) vs := by
      apply listSum_congr
      intro x
      exact hInner x
    rw [hEq, listSum_zero]
  have hTerm1 : listSum (fun x => listSum (fun y => scaledPhi A vs y * scaledCurl A vs x y) vs) vs = 0 := by
    rw [listSum_swap]
    have hInner : ∀ y, listSum (fun x => scaledPhi A vs y * scaledCurl A vs x y) vs = 0 := by
      intro y
      rw [listSum_mul_left]
      have hCol : listSum (fun x => scaledCurl A vs x y) vs = 0 := by
        have hNeg : listSum (fun x => scaledCurl A vs x y) vs =
                    - listSum (fun x => scaledCurl A vs y x) vs := by
          rw [← listSum_neg]
          apply listSum_congr
          intro x
          exact scaledCurl_antisym A hA vs x y
        rw [hNeg, scaledCurl_div_free A hA vs y]
        rfl
      rw [hCol, z_mul_zero]
    have hEq : listSum (fun y => listSum (fun x => scaledPhi A vs y * scaledCurl A vs x y) vs) vs =
               listSum (fun _ => (0 : Int)) vs := by
      apply listSum_congr
      intro y
      exact hInner y
    rw [hEq, listSum_zero]
  rw [hTerm1, hTerm2]
  rfl

/-! ## 4. Cooperative Bilinear Synergy Obstruction -/

/-- Yamaguchi-Zhang cooperative bilinear response `R(u, v) = u + gamma * u * v`. -/
def coopBilinear (gamma u v : Int) : Int :=
  u + gamma * u * v

/-- Exact mixed-difference (2D synergy curvature) equals `gamma`. -/
theorem coopBilinear_mixed_diff (gamma : Int) :
    coopBilinear gamma 1 1 - coopBilinear gamma 1 0 - coopBilinear gamma 0 1 + coopBilinear gamma 0 0 = gamma := by
  unfold coopBilinear
  rw [z_mul_one, z_mul_one, z_mul_zero, z_mul_zero]
  let env : Nat → Int := fun | 0 => gamma | _ => 0
  exact z_lin_eq env
    (.add (.sub (.sub (.add (.const 1) (.var 0)) (.add (.const 1) (.const 0)))
                (.add (.const 0) (.const 0)))
          (.add (.const 0) (.const 0)))
    (.var 0)
    rfl

/-- Non-Additive Synergy Obstruction: whenever `gamma != 0`, no additive model `f(u) + g(v)`
    can match the cooperative bilinear response even on `{0, 1}^2`. -/
theorem coopBilinear_obstructs_additive (gamma : Int) (hg : gamma ≠ 0) :
    ¬ ∃ (f g : Int → Int), ∀ u v, coopBilinear gamma u v = f u + g v := by
  intro ⟨f, g, hEq⟩
  have hmd := coopBilinear_mixed_diff gamma
  rw [hEq 1 1, hEq 1 0, hEq 0 1, hEq 0 0] at hmd
  have hzero : (f 1 + g 1) - (f 1 + g 0) - (f 0 + g 1) + (f 0 + g 0) = 0 := by
    let env : Nat → Int := fun | 0 => f 0 | 1 => f 1 | 2 => g 0 | 3 => g 1 | _ => 0
    exact z_lin_eq env
      (.add (.sub (.sub (.add (.var 1) (.var 3)) (.add (.var 1) (.var 2)))
                  (.add (.var 0) (.var 3)))
            (.add (.var 0) (.var 2)))
      (.const 0)
      rfl
  exact hg (Eq.trans hmd.symm hzero)

/-! ## 5. Non-Riemannian Strict Sub-Additivity Obstruction -/

/-- 1D Riemannian Geodesic Additivity Obstruction:
    Any metric `d(a, b) = f(|g(a) - g(b)|)` with strictly sub-additive `f` (`f(p + q) < f(p) + f(q)`
    for `p, q > 0`, e.g., snowflake distortion `t^beta` with `0 < beta < 1`) strictly violates
    1D Riemannian path additivity `d(x, z) = d(x, y) + d(y, z)` on every ordered triple `g(x) < g(y) < g(z)`. -/
theorem strict_subadditive_obstructs_riemannian_1d
    (g : Int → Int) (f : Int → Int)
    (hSub : ∀ p q, 0 < p → 0 < q → f (p + q) < f p + f q)
    (x y z : Int) (hxy : g x < g y) (hyz : g y < g z) :
    f (g z - g x) < f (g y - g x) + f (g z - g y) := by
  have hp : 0 < g y - g x := z_sub_pos_of_lt hxy
  have hq : 0 < g z - g y := z_sub_pos_of_lt hyz
  have hSum : (g y - g x) + (g z - g y) = g z - g x := z_sub_add_sub (g x) (g y) (g z)
  rw [← hSum]
  exact hSub (g y - g x) (g z - g y) hp hq

end InversePsychophysics
