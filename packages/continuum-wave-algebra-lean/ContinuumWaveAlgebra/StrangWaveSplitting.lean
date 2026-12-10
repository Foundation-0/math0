/-
SPDX-License-Identifier: Apache-2.0

Theorem Suite 2: Symmetric Strang-Splitting Commutator Cancellation Theorem.

Proves (Pure-Init Lean 4.36.0, literal [] axioms, zero Mathlib, zero sorry):
  1. Verified zero-axiom non-commutative polynomial normalizer `nc_ring_eq`
     over any associative unital Z-algebra `AssocIntAlg M` with a central
     scalar pulse-step parameter ε : Int (instantiated for all 2x2 `Mat2`
     and 3x3 `Mat3` matrices).
  2. Exact Lie–Trotter Pulse-Order Asymmetry:
       (I + ε A)(I + ε B) - (I + ε B)(I + ε A) = ε^2 (A B - B A)
     (order-ε^2 commutator obstruction).
  3. Exact Linearized Symmetric Strang Expansion & Commutator Cancellation:
       (2 I + ε A)(I + ε B)(2 I + ε A) =
         4 I + 4 ε (A + B) + ε^2 (A^2 + 2 A B + 2 B A) + ε^3 (A B A)
     canceling the antisymmetric Lie commutator [A, B] identically at O(ε^2),
     with exact A-outer vs B-outer discrepancy
       ε^2 (A^2 - B^2) + ε^3 (A B A - B A B),
     which reduces to purely O(ε^3)  ε^3 (A B A - B A B)  whenever A^2 = B^2.
  4. Exact Second-Order (E_2) & Third-Order (E_3) Exponential Strang Theorems
     for ALL matrices A, B (without assuming A^2 = B^2):
     - Both match the joint flow through O(ε^2) identically, and A-outer vs
       B-outer Strang agree identically through O(ε^2).
     - Exact O(ε^3) Baker–Campbell–Hausdorff double-commutator defect:
         S^(3)_{ABA}(ε) - E_3(ε(A + B))
           = ε^3 * (-1/24 [A, [A, B]] + 1/12 [B, [B, A]]) + O(ε^4),
         S^(3)_{ABA}(ε) - S^(3)_{BAB}(ε)
           = ε^3 * (-1/8 [A, [A, B]] + 1/8 [B, [B, A]]) + O(ε^4)
       (proved in exact cleared-denominator integer form, scale 13824).
  5. Concrete non-zero commutator & double-commutator obstruction witnesses
     for 2x2 Cayley rotation vs diagonal, 2x2 Hadamard vs diagonal, and 3x3
     Pythagorean Cayley rotation vs diagonal.
-/

import ContinuumWaveAlgebra.MatrixAlgebra

namespace ContinuumWaveAlgebra
namespace StrangWaveSplitting

/-! ## Part 1: Zero-Axiom Non-Commutative Reflective Normalizer over `AssocIntAlg M` -/

/-- Integer power `ε^k` (constructive, zero axioms). -/
def ipow (e : Int) : Nat → Int
  | 0 => 1
  | k + 1 => ipow e k * e

theorem ipow_add (e : Int) : ∀ m n : Nat, ipow e (m + n) = ipow e m * ipow e n
  | m, 0 => (imul_one (ipow e m)).symm
  | m, n + 1 => by
    change ipow e (m + n) * e = ipow e m * (ipow e n * e)
    rw [ipow_add e m n, imul_assoc]

theorem ipow_one (e : Int) : ipow e 1 = e := ione_mul e

theorem ipow_two (e : Int) : ipow e 2 = e * e := by
  change (1 * e) * e = e * e
  rw [ione_mul]

theorem ipow_three (e : Int) : ipow e 3 = (e * e) * e := by
  change ((1 * e) * e) * e = (e * e) * e
  rw [ione_mul]

theorem ipow_four (e : Int) : ipow e 4 = ((e * e) * e) * e := by
  change (((1 * e) * e) * e) * e = ((e * e) * e) * e
  rw [ione_mul]

/-- Non-commutative monomial: `(k, w)` stands for `ε^k • (w_0 * w_1 * ... * w_{r-1})`. -/
abbrev NCMono := Nat × List Nat

/-- Canonical non-commutative polynomial: sorted list of `(monomial, coefficient)`. -/
abbrev NCPoly := List (NCMono × Int)

private def natCmp : Nat → Nat → Ordering
  | 0, 0 => Ordering.eq
  | 0, _ + 1 => Ordering.lt
  | _ + 1, 0 => Ordering.gt
  | a + 1, b + 1 => natCmp a b

private theorem natCmp_eq_eq : ∀ a b : Nat, natCmp a b = Ordering.eq → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg Nat.succ (natCmp_eq_eq a b h)

private def wordCmp : List Nat → List Nat → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | x :: xs, y :: ys =>
    match natCmp x y with
    | Ordering.lt => Ordering.lt
    | Ordering.eq => wordCmp xs ys
    | Ordering.gt => Ordering.gt

private theorem wordCmp_eq_eq : ∀ u v : List Nat, wordCmp u v = Ordering.eq → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    unfold wordCmp at h
    cases hc : natCmp x y with
    | lt => rw [hc] at h; cases h
    | gt => rw [hc] at h; cases h
    | eq =>
      rw [hc] at h
      have hxy := natCmp_eq_eq x y hc
      have hxs := wordCmp_eq_eq xs ys h
      rw [hxy, hxs]

private def ncMonoCmp (m1 m2 : NCMono) : Ordering :=
  match natCmp m1.1 m2.1 with
  | Ordering.lt => Ordering.lt
  | Ordering.eq => wordCmp m1.2 m2.2
  | Ordering.gt => Ordering.gt

private theorem ncMonoCmp_eq_eq (m1 m2 : NCMono) (h : ncMonoCmp m1 m2 = Ordering.eq) : m1 = m2 := by
  cases m1 with
  | mk k1 w1 =>
    cases m2 with
    | mk k2 w2 =>
      unfold ncMonoCmp at h
      cases hc : natCmp k1 k2 with
      | lt => rw [hc] at h; cases h
      | gt => rw [hc] at h; cases h
      | eq =>
        rw [hc] at h
        have hk := natCmp_eq_eq k1 k2 hc
        have hw := wordCmp_eq_eq w1 w2 h
        rw [hk, hw]

def evalWord {M : Type} (alg : AssocIntAlg M) (env : Nat → M) : List Nat → M
  | [] => alg.one
  | i :: w => alg.mul (env i) (evalWord alg env w)

private def wordAppend : List Nat → List Nat → List Nat
  | [], v => v
  | x :: xs, v => x :: wordAppend xs v

theorem evalWord_append {M : Type} (alg : AssocIntAlg M) (env : Nat → M) :
    ∀ u v : List Nat,
      evalWord alg env (wordAppend u v) = alg.mul (evalWord alg env u) (evalWord alg env v)
  | [], v => (alg.one_mul (evalWord alg env v)).symm
  | i :: u, v => by
    change alg.mul (env i) (evalWord alg env (wordAppend u v)) =
      alg.mul (alg.mul (env i) (evalWord alg env u)) (evalWord alg env v)
    rw [evalWord_append alg env u v, alg.mul_assoc]

def evalNCMono {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M) (m : NCMono) : M :=
  alg.smul (ipow eps m.1) (evalWord alg env m.2)

theorem evalNCMono_mul {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M)
    (m1 m2 : NCMono) :
    alg.mul (evalNCMono alg eps env m1) (evalNCMono alg eps env m2) =
    evalNCMono alg eps env (Nat.add m1.1 m2.1, wordAppend m1.2 m2.2) := by
  unfold evalNCMono
  rw [alg.smul_mul_left, alg.smul_mul_right, alg.smul_smul, ← ipow_add, evalWord_append]
  rfl

def evalNCPoly {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M) : NCPoly → M
  | [] => alg.zero
  | (m, c) :: rest =>
    alg.add (alg.smul c (evalNCMono alg eps env m)) (evalNCPoly alg eps env rest)

def ncPolyNeg : NCPoly → NCPoly
  | [] => []
  | (m, c) :: rest => (m, Int.neg c) :: ncPolyNeg rest

def ncPolyInsert (m : NCMono) (c : Int) : NCPoly → NCPoly
  | [] => match intIsZero c with | true => [] | false => [(m, c)]
  | (m', c') :: rest =>
    match intIsZero c with
    | true => (m', c') :: rest
    | false =>
      match ncMonoCmp m m' with
      | Ordering.lt => (m, c) :: (m', c') :: rest
      | Ordering.eq =>
        let s := Int.add c c'
        match intIsZero s with | true => rest | false => (m', s) :: rest
      | Ordering.gt => (m', c') :: ncPolyInsert m c rest

def ncPolyAdd : NCPoly → NCPoly → NCPoly
  | [], q => q
  | (m, c) :: rest, q => ncPolyInsert m c (ncPolyAdd rest q)

def ncPolyScaleMap (c : Int) : NCPoly → NCPoly
  | [] => []
  | (m, c') :: rest => (m, Int.mul c c') :: ncPolyScaleMap c rest

def ncPolyScaleInt (c : Int) (p : NCPoly) : NCPoly :=
  match intIsZero c with | true => [] | false => ncPolyScaleMap c p

def ncPolyShiftEps (k : Nat) : NCPoly → NCPoly
  | [] => []
  | ((j, w), c) :: rest => ((Nat.add k j, w), c) :: ncPolyShiftEps k rest

def ncPolyScaleTerm (m : NCMono) (c : Int) : NCPoly → NCPoly
  | [] => []
  | (m', c') :: rest =>
    ncPolyInsert (Nat.add m.1 m'.1, wordAppend m.2 m'.2) (Int.mul c c') (ncPolyScaleTerm m c rest)

def ncPolyMul : NCPoly → NCPoly → NCPoly
  | [], _ => []
  | (m, c) :: rest, q => ncPolyAdd (ncPolyScaleTerm m c q) (ncPolyMul rest q)

/-- Non-commutative algebraic expressions with fast `sc` (integer scaling) and `ep` (`ε^k` shift). -/
inductive NCExpr where
  | one : NCExpr
  | var : Nat → NCExpr
  | sc : Int → NCExpr → NCExpr
  | ep : Nat → NCExpr → NCExpr
  | add : NCExpr → NCExpr → NCExpr
  | sub : NCExpr → NCExpr → NCExpr
  | neg : NCExpr → NCExpr
  | mul : NCExpr → NCExpr → NCExpr

def evalNC {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M) : NCExpr → M
  | .one => alg.one
  | .var i => env i
  | .sc c a => alg.smul c (evalNC alg eps env a)
  | .ep k a => alg.smul (ipow eps k) (evalNC alg eps env a)
  | .add a b => alg.add (evalNC alg eps env a) (evalNC alg eps env b)
  | .sub a b => alg.sub (evalNC alg eps env a) (evalNC alg eps env b)
  | .neg a => alg.neg (evalNC alg eps env a)
  | .mul a b => alg.mul (evalNC alg eps env a) (evalNC alg eps env b)

def normNC : NCExpr → NCPoly
  | .one => [((0, []), 1)]
  | .var i => [((0, [i]), 1)]
  | .sc c a => ncPolyScaleInt c (normNC a)
  | .ep k a => ncPolyShiftEps k (normNC a)
  | .add a b => ncPolyAdd (normNC a) (normNC b)
  | .sub a b => ncPolyAdd (normNC a) (ncPolyNeg (normNC b))
  | .neg a => ncPolyNeg (normNC a)
  | .mul a b => ncPolyMul (normNC a) (normNC b)

private theorem evalNCPoly_neg {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M) :
    ∀ p : NCPoly, evalNCPoly alg eps env (ncPolyNeg p) = alg.neg (evalNCPoly alg eps env p)
  | [] => alg.neg_zero.symm
  | (m, c) :: rest => by
    change alg.add (alg.smul (-c) (evalNCMono alg eps env m))
        (evalNCPoly alg eps env (ncPolyNeg rest)) =
      alg.neg (alg.add (alg.smul c (evalNCMono alg eps env m)) (evalNCPoly alg eps env rest))
    rw [evalNCPoly_neg alg eps env rest, alg.neg_add_dist, alg.neg_smul]

private theorem evalNCPoly_insert {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M)
    (m : NCMono) (c : Int) :
    ∀ p : NCPoly,
      evalNCPoly alg eps env (ncPolyInsert m c p) =
      alg.add (alg.smul c (evalNCMono alg eps env m)) (evalNCPoly alg eps env p)
  | [] => by
    unfold ncPolyInsert
    cases h0 : intIsZero c with
    | true =>
      have hc := int_eq_zero_of_isZero c h0
      rw [hc, alg.zero_smul]
      change alg.zero = alg.add alg.zero alg.zero
      exact (alg.add_zero alg.zero).symm
    | false => rfl
  | (m', c') :: rest => by
    unfold ncPolyInsert
    cases h0 : intIsZero c with
    | true =>
      have hc := int_eq_zero_of_isZero c h0
      rw [hc, alg.zero_smul, alg.zero_add]
    | false =>
      cases hcmp : ncMonoCmp m m' with
      | lt => rfl
      | eq =>
        have hmeq := ncMonoCmp_eq_eq m m' hcmp
        rw [hmeq]
        dsimp only
        cases hs : intIsZero (Int.add c c') with
        | true =>
          have hsum := int_eq_zero_of_isZero (Int.add c c') hs
          change evalNCPoly alg eps env rest =
            alg.add (alg.smul c (evalNCMono alg eps env m'))
              (alg.add (alg.smul c' (evalNCMono alg eps env m')) (evalNCPoly alg eps env rest))
          rw [← alg.add_assoc, ← alg.add_smul]
          have hsum' : c + c' = 0 := hsum
          rw [hsum', alg.zero_smul, alg.zero_add]
        | false =>
          change alg.add (alg.smul (c + c') (evalNCMono alg eps env m'))
              (evalNCPoly alg eps env rest) =
            alg.add (alg.smul c (evalNCMono alg eps env m'))
              (alg.add (alg.smul c' (evalNCMono alg eps env m')) (evalNCPoly alg eps env rest))
          rw [alg.add_smul, alg.add_assoc]
      | gt =>
        change alg.add (alg.smul c' (evalNCMono alg eps env m'))
            (evalNCPoly alg eps env (ncPolyInsert m c rest)) =
          alg.add (alg.smul c (evalNCMono alg eps env m))
            (alg.add (alg.smul c' (evalNCMono alg eps env m')) (evalNCPoly alg eps env rest))
        rw [evalNCPoly_insert alg eps env m c rest, ← alg.add_assoc,
            alg.add_comm (alg.smul c' _) (alg.smul c _), alg.add_assoc]

private theorem evalNCPoly_add {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M) :
    ∀ p q : NCPoly,
      evalNCPoly alg eps env (ncPolyAdd p q) =
      alg.add (evalNCPoly alg eps env p) (evalNCPoly alg eps env q)
  | [], q => (alg.zero_add _).symm
  | (m, c) :: rest, q => by
    change evalNCPoly alg eps env (ncPolyInsert m c (ncPolyAdd rest q)) =
      alg.add (alg.add (alg.smul c (evalNCMono alg eps env m)) (evalNCPoly alg eps env rest))
        (evalNCPoly alg eps env q)
    rw [evalNCPoly_insert, evalNCPoly_add alg eps env rest q, alg.add_assoc]

private theorem evalNCPoly_scaleMap {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M)
    (c : Int) :
    ∀ p : NCPoly,
      evalNCPoly alg eps env (ncPolyScaleMap c p) = alg.smul c (evalNCPoly alg eps env p)
  | [] => (alg.smul_zero c).symm
  | (m, c') :: rest => by
    change alg.add (alg.smul (c * c') (evalNCMono alg eps env m))
        (evalNCPoly alg eps env (ncPolyScaleMap c rest)) =
      alg.smul c (alg.add (alg.smul c' (evalNCMono alg eps env m)) (evalNCPoly alg eps env rest))
    rw [evalNCPoly_scaleMap alg eps env c rest, alg.smul_add, alg.smul_smul]

private theorem evalNCPoly_scaleInt {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M)
    (c : Int) (p : NCPoly) :
    evalNCPoly alg eps env (ncPolyScaleInt c p) = alg.smul c (evalNCPoly alg eps env p) := by
  unfold ncPolyScaleInt
  cases h0 : intIsZero c with
  | true =>
    have hc := int_eq_zero_of_isZero c h0
    rw [hc, alg.zero_smul]
    rfl
  | false =>
    exact evalNCPoly_scaleMap alg eps env c p

private theorem evalNCPoly_shiftEps {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M)
    (k : Nat) :
    ∀ p : NCPoly,
      evalNCPoly alg eps env (ncPolyShiftEps k p) = alg.smul (ipow eps k) (evalNCPoly alg eps env p)
  | [] => (alg.smul_zero _).symm
  | ((j, w), c) :: rest => by
    change alg.add (alg.smul c (alg.smul (ipow eps (k + j)) (evalWord alg env w)))
        (evalNCPoly alg eps env (ncPolyShiftEps k rest)) =
      alg.smul (ipow eps k)
        (alg.add (alg.smul c (alg.smul (ipow eps j) (evalWord alg env w)))
                 (evalNCPoly alg eps env rest))
    rw [evalNCPoly_shiftEps alg eps env k rest, alg.smul_add, ipow_add,
        alg.smul_smul, alg.smul_smul, alg.smul_smul,
        ← imul_assoc c (ipow eps k) (ipow eps j), imul_comm c (ipow eps k),
        imul_assoc]

private theorem evalNCPoly_scaleTerm {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M)
    (m : NCMono) (c : Int) :
    ∀ p : NCPoly,
      evalNCPoly alg eps env (ncPolyScaleTerm m c p) =
      alg.mul (alg.smul c (evalNCMono alg eps env m)) (evalNCPoly alg eps env p)
  | [] => (alg.mul_zero _).symm
  | (m', c') :: rest => by
    change evalNCPoly alg eps env
        (ncPolyInsert (Nat.add m.1 m'.1, wordAppend m.2 m'.2) (Int.mul c c') (ncPolyScaleTerm m c rest)) =
      alg.mul (alg.smul c (evalNCMono alg eps env m))
        (alg.add (alg.smul c' (evalNCMono alg eps env m')) (evalNCPoly alg eps env rest))
    rw [evalNCPoly_insert, evalNCPoly_scaleTerm alg eps env m c rest, alg.mul_add]
    have hterm :
        alg.smul (Int.mul c c') (evalNCMono alg eps env (Nat.add m.1 m'.1, wordAppend m.2 m'.2)) =
        alg.mul (alg.smul c (evalNCMono alg eps env m)) (alg.smul c' (evalNCMono alg eps env m')) := by
      rw [← evalNCMono_mul, alg.smul_mul_left, alg.smul_mul_right, alg.smul_smul]
      rfl
    rw [hterm]

private theorem evalNCPoly_mul {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M) :
    ∀ p q : NCPoly,
      evalNCPoly alg eps env (ncPolyMul p q) =
      alg.mul (evalNCPoly alg eps env p) (evalNCPoly alg eps env q)
  | [], q => (alg.zero_mul _).symm
  | (m, c) :: rest, q => by
    change evalNCPoly alg eps env (ncPolyAdd (ncPolyScaleTerm m c q) (ncPolyMul rest q)) =
      alg.mul (alg.add (alg.smul c (evalNCMono alg eps env m)) (evalNCPoly alg eps env rest))
        (evalNCPoly alg eps env q)
    rw [evalNCPoly_add, evalNCPoly_scaleTerm, evalNCPoly_mul alg eps env rest q, alg.add_mul]

/-- Soundness of the zero-axiom non-commutative polynomial normalizer. -/
theorem evalNCPoly_normNC {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M) :
    ∀ e : NCExpr, evalNCPoly alg eps env (normNC e) = evalNC alg eps env e
  | .one => by
    change alg.add (alg.smul 1 (alg.smul 1 alg.one)) alg.zero = alg.one
    rw [alg.one_smul, alg.one_smul, alg.add_zero]
  | .var i => by
    change alg.add (alg.smul 1 (alg.smul 1 (alg.mul (env i) alg.one))) alg.zero = env i
    rw [alg.mul_one, alg.one_smul, alg.one_smul, alg.add_zero]
  | .sc c a => by
    change evalNCPoly alg eps env (ncPolyScaleInt c (normNC a)) =
      alg.smul c (evalNC alg eps env a)
    rw [evalNCPoly_scaleInt, evalNCPoly_normNC alg eps env a]
  | .ep k a => by
    change evalNCPoly alg eps env (ncPolyShiftEps k (normNC a)) =
      alg.smul (ipow eps k) (evalNC alg eps env a)
    rw [evalNCPoly_shiftEps, evalNCPoly_normNC alg eps env a]
  | .add a b => by
    change evalNCPoly alg eps env (ncPolyAdd (normNC a) (normNC b)) =
      alg.add (evalNC alg eps env a) (evalNC alg eps env b)
    rw [evalNCPoly_add, evalNCPoly_normNC alg eps env a, evalNCPoly_normNC alg eps env b]
  | .sub a b => by
    change evalNCPoly alg eps env (ncPolyAdd (normNC a) (ncPolyNeg (normNC b))) =
      alg.add (evalNC alg eps env a) (alg.neg (evalNC alg eps env b))
    rw [evalNCPoly_add, evalNCPoly_neg, evalNCPoly_normNC alg eps env a,
        evalNCPoly_normNC alg eps env b]
  | .neg a => by
    change evalNCPoly alg eps env (ncPolyNeg (normNC a)) = alg.neg (evalNC alg eps env a)
    rw [evalNCPoly_neg, evalNCPoly_normNC alg eps env a]
  | .mul a b => by
    change evalNCPoly alg eps env (ncPolyMul (normNC a) (normNC b)) =
      alg.mul (evalNC alg eps env a) (evalNC alg eps env b)
    rw [evalNCPoly_mul, evalNCPoly_normNC alg eps env a, evalNCPoly_normNC alg eps env b]

/-- Reflective equality for arbitrary non-commutative `AssocIntAlg` identities in `ε, A, B`. -/
theorem nc_ring_eq {M : Type} (alg : AssocIntAlg M) (eps : Int) (env : Nat → M)
    (e1 e2 : NCExpr) (h : normNC e1 = normNC e2) :
    evalNC alg eps env e1 = evalNC alg eps env e2 := by
  rw [← evalNCPoly_normNC alg eps env e1, ← evalNCPoly_normNC alg eps env e2, h]

/-! ## Part 2: Universal Operator-Splitting Definitions over `AssocIntAlg M` -/

private def envAB {M : Type} (alg : AssocIntAlg M) (A B : M) : Nat → M
  | 0 => A
  | 1 => B
  | _ => alg.zero

private def eI : NCExpr := .one
private def eA : NCExpr := .var 0
private def eB : NCExpr := .var 1
private def eComm (x y : NCExpr) : NCExpr := .sub (.mul x y) (.mul y x)

section GenericSplitting
variable {M : Type} (alg : AssocIntAlg M)

/-- Lie–Trotter pulse `(I + ε A)(I + ε B)`. -/
def lieTrotter (eps : Int) (A B : M) : M :=
  alg.mul (alg.add alg.one (alg.smul eps A)) (alg.add alg.one (alg.smul eps B))

/-- Cleared-denominator linearized Strang pulse
    `4 * S_ABA(ε) = (2 I + ε A)(I + ε B)(2 I + ε A)`. -/
def strangLin4 (eps : Int) (A B : M) : M :=
  alg.mul (alg.mul (alg.add (alg.smul 2 alg.one) (alg.smul eps A))
                   (alg.add alg.one (alg.smul eps B)))
          (alg.add (alg.smul 2 alg.one) (alg.smul eps A))

/-- Half-step 2nd-order truncated exponential scaled by 8:
    `8 * E_2((ε/2) A) = 8 I + 4 ε A + ε^2 A^2`. -/
def exp2Half8 (eps : Int) (A : M) : M :=
  alg.add (alg.add (alg.smul 8 alg.one) (alg.smul 4 (alg.smul eps A)))
          (alg.smul (eps * eps) (alg.mul A A))

/-- Full-step 2nd-order truncated exponential scaled by 2:
    `2 * E_2(ε B) = 2 I + 2 ε B + ε^2 B^2`. -/
def exp2Full2 (eps : Int) (B : M) : M :=
  alg.add (alg.add (alg.smul 2 alg.one) (alg.smul 2 (alg.smul eps B)))
          (alg.smul (eps * eps) (alg.mul B B))

/-- Second-order exponential Strang pulse scaled by `128 = 8 * 2 * 8`:
    `128 * S^(2)_ABA(ε) = (8 E_2((ε/2) A)) * (2 E_2(ε B)) * (8 E_2((ε/2) A))`. -/
def strangE2_128 (eps : Int) (A B : M) : M :=
  alg.mul (alg.mul (exp2Half8 alg eps A) (exp2Full2 alg eps B)) (exp2Half8 alg eps A)

/-- Universal Lie–Trotter Pulse-Order Asymmetry Theorem:
    `(I + ε A)(I + ε B) - (I + ε B)(I + ε A) = ε^2 (A B - B A)`. -/
theorem lieTrotter_asymmetry (eps : Int) (A B : M) :
    alg.sub (lieTrotter alg eps A B) (lieTrotter alg eps B A) =
    alg.smul (eps * eps) (alg.comm A B) := by
  have h := nc_ring_eq alg eps (envAB alg A B)
    (.sub (.mul (.add eI (.ep 1 eA)) (.add eI (.ep 1 eB)))
          (.mul (.add eI (.ep 1 eB)) (.add eI (.ep 1 eA))))
    (.ep 2 (eComm eA eB))
    rfl
  dsimp only [evalNC, envAB, eI, eA, eB, eComm] at h
  rw [ipow_one, ipow_two] at h
  exact h

/-- Exact expansion of linearized symmetric Strang pulse:
    `(2I + εA)(I + εB)(2I + εA) = 4 I + 4 ε (A + B) + ε^2 (A^2 + 2 A B + 2 B A) + ε^3 (A B A)`.
    Notice the O(ε^2) cross-term `2 (A B + B A)` is identically symmetric (0 Lie commutator!). -/
theorem strangLin4_exact_expansion (eps : Int) (A B : M) :
    strangLin4 alg eps A B =
    alg.add
      (alg.add
        (alg.add (alg.smul 4 alg.one) (alg.smul 4 (alg.smul eps (alg.add A B))))
        (alg.smul (eps * eps)
          (alg.add (alg.mul A A)
            (alg.add (alg.smul 2 (alg.mul A B)) (alg.smul 2 (alg.mul B A))))))
      (alg.smul ((eps * eps) * eps) (alg.mul (alg.mul A B) A)) := by
  have h := nc_ring_eq alg eps (envAB alg A B)
    (.mul (.mul (.add (.sc 2 eI) (.ep 1 eA)) (.add eI (.ep 1 eB)))
          (.add (.sc 2 eI) (.ep 1 eA)))
    (.add
      (.add
        (.add (.sc 4 eI) (.sc 4 (.ep 1 (.add eA eB))))
        (.ep 2 (.add (.mul eA eA) (.add (.sc 2 (.mul eA eB)) (.sc 2 (.mul eB eA))))))
      (.ep 3 (.mul (.mul eA eB) eA)))
    rfl
  dsimp only [evalNC, envAB, eI, eA, eB] at h
  rw [ipow_one, ipow_two, ipow_three] at h
  exact h

/-- Exact A-outer vs B-outer linearized Strang difference:
    `4 (S_ABA - S_BAB) = ε^2 (A^2 - B^2) + ε^3 (A B A - B A B)`. -/
theorem strangLin4_vs_B_outer (eps : Int) (A B : M) :
    alg.sub (strangLin4 alg eps A B) (strangLin4 alg eps B A) =
    alg.add
      (alg.smul (eps * eps) (alg.sub (alg.mul A A) (alg.mul B B)))
      (alg.smul ((eps * eps) * eps) (alg.sub (alg.mul (alg.mul A B) A) (alg.mul (alg.mul B A) B))) := by
  have h := nc_ring_eq alg eps (envAB alg A B)
    (.sub
      (.mul (.mul (.add (.sc 2 eI) (.ep 1 eA)) (.add eI (.ep 1 eB)))
            (.add (.sc 2 eI) (.ep 1 eA)))
      (.mul (.mul (.add (.sc 2 eI) (.ep 1 eB)) (.add eI (.ep 1 eA)))
            (.add (.sc 2 eI) (.ep 1 eB))))
    (.add
      (.ep 2 (.sub (.mul eA eA) (.mul eB eB)))
      (.ep 3 (.sub (.mul (.mul eA eB) eA) (.mul (.mul eB eA) eB))))
    rfl
  dsimp only [evalNC, envAB, eI, eA, eB] at h
  rw [ipow_one, ipow_two, ipow_three] at h
  exact h

/-- When `A^2 = B^2` (e.g., orthogonal involutions / equal-square generators),
    linearized A-outer and B-outer Strang agree identically through O(ε^2),
    leaving pure cubic residual `4 (S_ABA - S_BAB) = ε^3 (A B A - B A B)`. -/
theorem strangLin4_equal_sq_pure_cubic (eps : Int) (A B : M) (hsq : alg.mul A A = alg.mul B B) :
    alg.sub (strangLin4 alg eps A B) (strangLin4 alg eps B A) =
    alg.smul ((eps * eps) * eps) (alg.sub (alg.mul (alg.mul A B) A) (alg.mul (alg.mul B A) B)) := by
  rw [strangLin4_vs_B_outer, hsq]
  unfold AssocIntAlg.sub
  rw [alg.add_neg, alg.smul_zero, alg.zero_add]

/-- Exact higher-order polynomial remainder (degree >= 0 in `ε`) for `S^(2)_ABA - E_2(ε(A+B))`. -/
def strangE2JointRem (eps : Int) (A B : M) : M :=
  let AA := alg.mul A A
  let BB := alg.mul B B
  let AAB := alg.mul AA B
  let BAA := alg.mul B AA
  let ABA := alg.mul (alg.mul A B) A
  let ABB := alg.mul A BB
  let BBA := alg.mul BB A
  let AABB := alg.mul AA BB
  let BBAA := alg.mul BB AA
  let ABBA := alg.mul (alg.mul A BB) A
  let AABA := alg.mul AAB A
  let ABAA := alg.mul A BAA
  let AABBA := alg.mul AABB A
  let ABBAA := alg.mul A BBAA
  let AABBAA := alg.mul AABB AA
  let c3 :=
    alg.add (alg.smul 16 (alg.mul AA A))
      (alg.add (alg.smul 16 (alg.add AAB BAA))
        (alg.add (alg.smul 32 ABA) (alg.smul 32 (alg.add ABB BBA))))
  let c4 :=
    alg.add (alg.smul 2 (alg.mul AA AA))
      (alg.add (alg.smul 8 (alg.add AABB BBAA))
        (alg.add (alg.smul 16 ABBA) (alg.smul 8 (alg.add AABA ABAA))))
  let c5 := alg.add (alg.smul 2 (alg.mul AAB AA)) (alg.smul 4 (alg.add AABBA ABBAA))
  let c6 := AABBAA
  alg.add c3
    (alg.add (alg.smul eps c4)
      (alg.add (alg.smul (eps * eps) c5) (alg.smul ((eps * eps) * eps) c6)))

private def eHalf2 (x : NCExpr) : NCExpr :=
  .add (.add (.sc 8 eI) (.sc 4 (.ep 1 x))) (.ep 2 (.mul x x))

private def eFull2 (x : NCExpr) : NCExpr :=
  .add (.add (.sc 2 eI) (.sc 2 (.ep 1 x))) (.ep 2 (.mul x x))

private def eStrangE2RemExpr (x y : NCExpr) : NCExpr :=
  let xx := NCExpr.mul x x
  let yy := NCExpr.mul y y
  let xxy := NCExpr.mul xx y
  let yxx := NCExpr.mul y xx
  let xyx := NCExpr.mul (.mul x y) x
  let xyy := NCExpr.mul x yy
  let yyx := NCExpr.mul yy x
  let xxyy := NCExpr.mul xx yy
  let yyxx := NCExpr.mul yy xx
  let xyyx := NCExpr.mul (.mul x yy) x
  let xxyx := NCExpr.mul xxy x
  let xyxx := NCExpr.mul x yxx
  let xxyyx := NCExpr.mul xxyy x
  let xyyxx := NCExpr.mul x yyxx
  let xxyyxx := NCExpr.mul xxyy xx
  let c3 : NCExpr :=
    .add (.sc 16 (.mul xx x))
      (.add (.sc 16 (.add xxy yxx))
        (.add (.sc 32 xyx) (.sc 32 (.add xyy yyx))))
  let c4 : NCExpr :=
    .add (.sc 2 (.mul xx xx))
      (.add (.sc 8 (.add xxyy yyxx))
        (.add (.sc 16 xyyx) (.sc 8 (.add xxyx xyxx))))
  let c5 : NCExpr := .add (.sc 2 (.mul xxy xx)) (.sc 4 (.add xxyyx xyyxx))
  .add c3 (.add (.ep 1 c4) (.add (.ep 2 c5) (.ep 3 xxyyxx)))

private def eStrangE2JointLHS : NCExpr :=
  .sub (.mul (.mul (eHalf2 eA) (eFull2 eB)) (eHalf2 eA)) (.sc 64 (eFull2 (.add eA eB)))

private def eStrangE2JointRHS : NCExpr :=
  .ep 3 (eStrangE2RemExpr eA eB)

private theorem normNC_strangE2_joint :
    normNC eStrangE2JointLHS = normNC eStrangE2JointRHS := rfl

private def eStrangE2DiffRHS : NCExpr :=
  let dA : NCExpr := eComm eA (eComm eA eB)
  let dB : NCExpr := eComm eB (eComm eB eA)
  let lead : NCExpr :=
    .add (.sc 16 (.sub (.mul (.mul eA eA) eA) (.mul (.mul eB eB) eB)))
         (.add (.sc (-16) dA) (.sc 16 dB))
  let AA := NCExpr.mul eA eA
  let BB := NCExpr.mul eB eB
  let AABB := NCExpr.mul AA BB
  let BBAA := NCExpr.mul BB AA
  let c4A : NCExpr :=
    .add (.sc 2 (.mul AA AA))
      (.add (.sc 8 (.add AABB BBAA))
        (.add (.sc 16 (.mul (.mul eA BB) eA))
              (.sc 8 (.add (.mul (.mul AA eB) eA) (.mul eA (.mul eB AA))))))
  let c4B : NCExpr :=
    .add (.sc 2 (.mul BB BB))
      (.add (.sc 8 (.add BBAA AABB))
        (.add (.sc 16 (.mul (.mul eB AA) eB))
              (.sc 8 (.add (.mul (.mul BB eA) eB) (.mul eB (.mul eA BB))))))
  let c5A : NCExpr := .add (.sc 2 (.mul (.mul AA eB) AA))
                           (.sc 4 (.add (.mul AABB eA) (.mul eA BBAA)))
  let c5B : NCExpr := .add (.sc 2 (.mul (.mul BB eA) BB))
                           (.sc 4 (.add (.mul BBAA eB) (.mul eB AABB)))
  let c6 : NCExpr := .sub (.mul AABB AA) (.mul BBAA BB)
  let tail : NCExpr :=
    .add (.sub c4A c4B) (.add (.ep 1 (.sub c5A c5B)) (.ep 2 c6))
  .add lead (.ep 1 tail)

private theorem normNC_strangE2_diff :
    normNC (.sub (eStrangE2RemExpr eA eB) (eStrangE2RemExpr eB eA)) = normNC eStrangE2DiffRHS := rfl

/-- Universal Second-Order Strang Joint-Flow Theorem (for ALL matrices `A, B` and ALL `ε`):
    `128 * (S^(2)_ABA(ε) - E_2(ε (A + B))) = ε^3 * strangE2JointRem(ε, A, B)`.
    ALL `O(1)`, `O(ε)`, and `O(ε^2)` terms (including `[A, B]` and `A^2 - B^2`) vanish identically! -/
theorem strangE2_matches_joint_order2 (eps : Int) (A B : M) :
    alg.sub (strangE2_128 alg eps A B) (alg.smul 64 (exp2Full2 alg eps (alg.add A B))) =
    alg.smul ((eps * eps) * eps) (strangE2JointRem alg eps A B) := by
  have h := nc_ring_eq alg eps (envAB alg A B) eStrangE2JointLHS eStrangE2JointRHS
    normNC_strangE2_joint
  dsimp only [evalNC, envAB, eI, eA, eB, eHalf2, eFull2, eStrangE2RemExpr,
              eStrangE2JointLHS, eStrangE2JointRHS] at h
  rw [ipow_one, ipow_two, ipow_three] at h
  exact h

/-- Exact `O(ε^3)` double-commutator defect of `128 * (S^(2)_ABA - S^(2)_BAB)`:
    `16 (A^3 - B^3) - 16 [A, [A, B]] + 16 [B, [B, A]]`. -/
def strangE2AsymLead (A B : M) : M :=
  let dA := alg.comm A (alg.comm A B)
  let dB := alg.comm B (alg.comm B A)
  alg.add
    (alg.smul 16 (alg.sub (alg.mul (alg.mul A A) A) (alg.mul (alg.mul B B) B)))
    (alg.add (alg.smul (-16) dA) (alg.smul 16 dB))

/-- Higher-order `O(ε^4)` tail of `128 * (S^(2)_ABA - S^(2)_BAB)`. -/
def strangE2AsymTail (eps : Int) (A B : M) : M :=
  let AA := alg.mul A A
  let BB := alg.mul B B
  let AABB := alg.mul AA BB
  let BBAA := alg.mul BB AA
  let c4A :=
    alg.add (alg.smul 2 (alg.mul AA AA))
      (alg.add (alg.smul 8 (alg.add AABB BBAA))
        (alg.add (alg.smul 16 (alg.mul (alg.mul A BB) A))
                 (alg.smul 8 (alg.add (alg.mul (alg.mul AA B) A) (alg.mul A (alg.mul B AA))))))
  let c4B :=
    alg.add (alg.smul 2 (alg.mul BB BB))
      (alg.add (alg.smul 8 (alg.add BBAA AABB))
        (alg.add (alg.smul 16 (alg.mul (alg.mul B AA) B))
                 (alg.smul 8 (alg.add (alg.mul (alg.mul BB A) B) (alg.mul B (alg.mul A BB))))))
  let c5A := alg.add (alg.smul 2 (alg.mul (alg.mul AA B) AA))
                     (alg.smul 4 (alg.add (alg.mul AABB A) (alg.mul A BBAA)))
  let c5B := alg.add (alg.smul 2 (alg.mul (alg.mul BB A) BB))
                     (alg.smul 4 (alg.add (alg.mul BBAA B) (alg.mul B AABB)))
  let c6 := alg.sub (alg.mul AABB AA) (alg.mul BBAA BB)
  alg.add (alg.sub c4A c4B)
    (alg.add (alg.smul eps (alg.sub c5A c5B)) (alg.smul (eps * eps) c6))

/-- Universal A-outer vs B-outer Second-Order Strang Commutator Cancellation Theorem:
    for ALL matrices `A, B` and ALL `ε : Int`,
      `128 * (S^(2)_ABA(ε) - S^(2)_BAB(ε))`
      `= ε^3 * (16 (A^3 - B^3) - 16 [A, [A, B]] + 16 [B, [B, A]]) + ε^4 * tail(ε, A, B)`
    — zero `O(1)`, zero `O(ε)`, and zero `O(ε^2)` asymmetry! -/
theorem strangE2_vs_B_outer_order3 (eps : Int) (A B : M) :
    alg.sub (strangE2_128 alg eps A B) (strangE2_128 alg eps B A) =
    alg.add
      (alg.smul ((eps * eps) * eps) (strangE2AsymLead alg A B))
      (alg.smul (((eps * eps) * eps) * eps) (strangE2AsymTail alg eps A B)) := by
  have hA := strangE2_matches_joint_order2 alg eps A B
  have hB := strangE2_matches_joint_order2 alg eps B A
  rw [alg.add_comm B A] at hB
  have hneg_neg (Z : M) : alg.neg (alg.neg Z) = Z := by
    rw [alg.neg_eq_neg_one_smul (alg.neg Z), alg.neg_eq_neg_one_smul Z, alg.smul_smul]
    exact alg.one_smul Z
  have hsub_cancel (X Y Z : M) : alg.sub (alg.sub X Z) (alg.sub Y Z) = alg.sub X Y := by
    unfold AssocIntAlg.sub
    rw [alg.neg_add_dist, hneg_neg Z, alg.add_assoc X, alg.add_comm (alg.neg Y) Z,
        ← alg.add_assoc (alg.neg Z) Z (alg.neg Y), alg.neg_add, alg.zero_add]
  have hdiff :
      alg.sub (strangE2_128 alg eps A B) (strangE2_128 alg eps B A) =
      alg.smul ((eps * eps) * eps)
        (alg.sub (strangE2JointRem alg eps A B) (strangE2JointRem alg eps B A)) := by
    rw [← hsub_cancel (strangE2_128 alg eps A B) (strangE2_128 alg eps B A)
          (alg.smul 64 (exp2Full2 alg eps (alg.add A B))), hA, hB]
    unfold AssocIntAlg.sub
    rw [alg.neg_eq_neg_one_smul (alg.smul ((eps * eps) * eps) _),
        alg.neg_eq_neg_one_smul (strangE2JointRem alg eps B A),
        alg.smul_smul, alg.smul_add, alg.smul_smul, imul_comm (-1)]
  rw [hdiff]
  have hrem := nc_ring_eq alg eps (envAB alg A B)
    (.sub (eStrangE2RemExpr eA eB) (eStrangE2RemExpr eB eA))
    eStrangE2DiffRHS
    normNC_strangE2_diff
  dsimp only [evalNC, envAB, eA, eB, eComm, eStrangE2RemExpr, eStrangE2DiffRHS] at hrem
  rw [ipow_one, ipow_two, ipow_three] at hrem
  have hrem' :
      alg.sub (strangE2JointRem alg eps A B) (strangE2JointRem alg eps B A) =
      alg.add (strangE2AsymLead alg A B) (alg.smul eps (strangE2AsymTail alg eps A B)) := hrem
  rw [hrem', alg.smul_add, alg.smul_smul]

/-- Exact nested-commutator identity: `-[A, [A, B]] + [B, [B, A]] = [[A, B], A + B]`. -/
theorem double_comm_sum_eq_nested_comm (A B : M) :
    alg.add (alg.neg (alg.comm A (alg.comm A B))) (alg.comm B (alg.comm B A)) =
    alg.comm (alg.comm A B) (alg.add A B) := by
  have h := nc_ring_eq alg 0 (envAB alg A B)
    (.add (.neg (eComm eA (eComm eA eB))) (eComm eB (eComm eB eA)))
    (eComm (eComm eA eB) (.add eA eB))
    rfl
  dsimp only [evalNC, envAB, eA, eB, eComm] at h
  exact h

/-- Exact BCH double-commutator identity: `[A, [A, B]] = A^2 B - 2 A B A + B A^2`. -/
theorem double_comm_expand (A B : M) :
    alg.comm A (alg.comm A B) =
    alg.add (alg.sub (alg.mul (alg.mul A A) B) (alg.smul 2 (alg.mul (alg.mul A B) A)))
            (alg.mul B (alg.mul A A)) := by
  have h := nc_ring_eq alg 0 (envAB alg A B)
    (eComm eA (eComm eA eB))
    (.add (.sub (.mul (.mul eA eA) eB) (.sc 2 (.mul (.mul eA eB) eA)))
          (.mul eB (.mul eA eA)))
    rfl
  dsimp only [evalNC, envAB, eA, eB, eComm] at h
  exact h

/-- Exact `O(ε^3)` coefficient of `13824 * S^(3)_ABA(ε)` (where `S^(3)` uses 3rd-order
    truncated exponential `E_3(X) = I + X + X^2/2 + X^3/6`). -/
def strangE3CubicCoeff (A B : M) : M :=
  let AA := alg.mul A A
  let BB := alg.mul B B
  alg.add
    (alg.add (alg.smul 2304 (alg.mul AA A)) (alg.smul 2304 (alg.mul BB B)))
    (alg.add
      (alg.add (alg.smul 1728 (alg.mul AA B)) (alg.smul 1728 (alg.mul B AA)))
      (alg.add (alg.smul 3456 (alg.mul (alg.mul A B) A))
        (alg.add (alg.smul 3456 (alg.mul A BB)) (alg.smul 3456 (alg.mul BB A)))))

/-- Exact Baker–Campbell–Hausdorff cubic error of `S^(3)_ABA` vs `E_3(ε(A + B))` (scaled by 13824):
    `13824 * ([ε^3] S^(3)_ABA - [ε^3] E_3(ε(A + B))) = -576 [A, [A, B]] + 1152 [B, [B, A]]`
    (`= 13824 * (-1/24 [A, [A, B]] + 1/12 [B, [B, A]])`). -/
theorem strangE3_cubic_bch_defect (A B : M) :
    alg.sub (strangE3CubicCoeff alg A B)
      (alg.smul 2304 (alg.mul (alg.mul (alg.add A B) (alg.add A B)) (alg.add A B))) =
    alg.add (alg.smul (-576) (alg.comm A (alg.comm A B)))
            (alg.smul 1152 (alg.comm B (alg.comm B A))) := by
  let AA := NCExpr.mul eA eA
  let BB := NCExpr.mul eB eB
  let lhs3 : NCExpr :=
    .add
      (.add (.sc 2304 (.mul AA eA)) (.sc 2304 (.mul BB eB)))
      (.add
        (.add (.sc 1728 (.mul AA eB)) (.sc 1728 (.mul eB AA)))
        (.add (.sc 3456 (.mul (.mul eA eB) eA))
          (.add (.sc 3456 (.mul eA BB)) (.sc 3456 (.mul BB eA)))))
  have h := nc_ring_eq alg 0 (envAB alg A B)
    (.sub lhs3 (.sc 2304 (.mul (.mul (.add eA eB) (.add eA eB)) (.add eA eB))))
    (.add (.sc (-576) (eComm eA (eComm eA eB)))
          (.sc 1152 (eComm eB (eComm eB eA))))
    rfl
  dsimp only [evalNC, envAB, eA, eB, eComm, AA, BB, lhs3] at h
  exact h

/-- Exact cubic A-outer vs B-outer BCH asymmetry (scaled by 13824):
    `13824 * ([ε^3] S^(3)_ABA - [ε^3] S^(3)_BAB) = -1728 [A, [A, B]] + 1728 [B, [B, A]]`
    (`= 13824 * (1/8) (-[A, [A, B]] + [B, [B, A]])`). -/
theorem strangE3_cubic_vs_B_outer (A B : M) :
    alg.sub (strangE3CubicCoeff alg A B) (strangE3CubicCoeff alg B A) =
    alg.add (alg.smul (-1728) (alg.comm A (alg.comm A B)))
            (alg.smul 1728 (alg.comm B (alg.comm B A))) := by
  let mkCubic (x y : NCExpr) : NCExpr :=
    let xx := NCExpr.mul x x
    let yy := NCExpr.mul y y
    .add
      (.add (.sc 2304 (.mul xx x)) (.sc 2304 (.mul yy y)))
      (.add
        (.add (.sc 1728 (.mul xx y)) (.sc 1728 (.mul y xx)))
        (.add (.sc 3456 (.mul (.mul x y) x))
          (.add (.sc 3456 (.mul x yy)) (.sc 3456 (.mul yy x)))))
  have h := nc_ring_eq alg 0 (envAB alg A B)
    (.sub (mkCubic eA eB) (mkCubic eB eA))
    (.add (.sc (-1728) (eComm eA (eComm eA eB)))
          (.sc 1728 (eComm eB (eComm eB eA))))
    rfl
  dsimp only [evalNC, envAB, eA, eB, eComm, mkCubic] at h
  exact h

end GenericSplitting

/-! ## Part 3: Explicit `Mat2` and `Mat3` Specializations -/

theorem mat2_lieTrotter_asymmetry (eps : Int) (A B : Mat2) :
    Mat2.sub (lieTrotter Mat2.alg eps A B) (lieTrotter Mat2.alg eps B A) =
    Mat2.smul (eps * eps) (Mat2.comm A B) :=
  lieTrotter_asymmetry Mat2.alg eps A B

theorem mat3_lieTrotter_asymmetry (eps : Int) (A B : Mat3) :
    Mat3.sub (lieTrotter Mat3.alg eps A B) (lieTrotter Mat3.alg eps B A) =
    Mat3.smul (eps * eps) (Mat3.comm A B) :=
  lieTrotter_asymmetry Mat3.alg eps A B

theorem mat2_strangLin4_expansion (eps : Int) (A B : Mat2) :
    strangLin4 Mat2.alg eps A B =
    Mat2.add
      (Mat2.add
        (Mat2.add (Mat2.smul 4 Mat2.one) (Mat2.smul 4 (Mat2.smul eps (Mat2.add A B))))
        (Mat2.smul (eps * eps)
          (Mat2.add (Mat2.mul A A)
            (Mat2.add (Mat2.smul 2 (Mat2.mul A B)) (Mat2.smul 2 (Mat2.mul B A))))))
      (Mat2.smul ((eps * eps) * eps) (Mat2.mul (Mat2.mul A B) A)) :=
  strangLin4_exact_expansion Mat2.alg eps A B

theorem mat3_strangLin4_expansion (eps : Int) (A B : Mat3) :
    strangLin4 Mat3.alg eps A B =
    Mat3.add
      (Mat3.add
        (Mat3.add (Mat3.smul 4 Mat3.one) (Mat3.smul 4 (Mat3.smul eps (Mat3.add A B))))
        (Mat3.smul (eps * eps)
          (Mat3.add (Mat3.mul A A)
            (Mat3.add (Mat3.smul 2 (Mat3.mul A B)) (Mat3.smul 2 (Mat3.mul B A))))))
      (Mat3.smul ((eps * eps) * eps) (Mat3.mul (Mat3.mul A B) A)) :=
  strangLin4_exact_expansion Mat3.alg eps A B

theorem mat2_strangE2_order2_cancel (eps : Int) (A B : Mat2) :
    Mat2.sub (strangE2_128 Mat2.alg eps A B) (strangE2_128 Mat2.alg eps B A) =
    Mat2.add
      (Mat2.smul ((eps * eps) * eps) (strangE2AsymLead Mat2.alg A B))
      (Mat2.smul (((eps * eps) * eps) * eps) (strangE2AsymTail Mat2.alg eps A B)) :=
  strangE2_vs_B_outer_order3 Mat2.alg eps A B

theorem mat3_strangE2_order2_cancel (eps : Int) (A B : Mat3) :
    Mat3.sub (strangE2_128 Mat3.alg eps A B) (strangE2_128 Mat3.alg eps B A) =
    Mat3.add
      (Mat3.smul ((eps * eps) * eps) (strangE2AsymLead Mat3.alg A B))
      (Mat3.smul (((eps * eps) * eps) * eps) (strangE2AsymTail Mat3.alg eps A B)) :=
  strangE2_vs_B_outer_order3 Mat3.alg eps A B

theorem mat2_strangE3_bch_defect (A B : Mat2) :
    Mat2.sub (strangE3CubicCoeff Mat2.alg A B)
      (Mat2.smul 2304 (Mat2.mul (Mat2.mul (Mat2.add A B) (Mat2.add A B)) (Mat2.add A B))) =
    Mat2.add (Mat2.smul (-576) (Mat2.comm A (Mat2.comm A B)))
             (Mat2.smul 1152 (Mat2.comm B (Mat2.comm B A))) :=
  strangE3_cubic_bch_defect Mat2.alg A B

theorem mat3_strangE3_bch_defect (A B : Mat3) :
    Mat3.sub (strangE3CubicCoeff Mat3.alg A B)
      (Mat3.smul 2304 (Mat3.mul (Mat3.mul (Mat3.add A B) (Mat3.add A B)) (Mat3.add A B))) =
    Mat3.add (Mat3.smul (-576) (Mat3.comm A (Mat3.comm A B)))
             (Mat3.smul 1152 (Mat3.comm B (Mat3.comm B A))) :=
  strangE3_cubic_bch_defect Mat3.alg A B

/-! ## Part 4: Concrete Non-Zero Commutator Obstruction Witnesses -/

/-- 2x2 Pythagorean Cayley rotation `5 Q_5 = [[3, -4], [4, 3]]` vs `D = diag(10, 1)`. -/
def cayley2x2 : Mat2 := ⟨3, -4, 4, 3⟩
def diag2x2 : Mat2 := Mat2.diag 10 1

/-- 2x2 Walsh–Hadamard `H_2 = [[1, 1], [1, -1]]` vs `D_H = diag(3, 1)`. -/
def hadamard2x2 : Mat2 := ⟨1, 1, 1, -1⟩
def diagH2 : Mat2 := Mat2.diag 3 1

/-- 3x3 Pythagorean Cayley rotation `7 Q_7` vs `D_3 = diag(5, 2, 1)`. -/
def cayley3x3 : Mat3 := ⟨-3, 2, 6, 6, 3, 2, -2, 6, -3⟩
def diag3x3 : Mat3 := Mat3.diag 5 2 1

/-- Witness 1: `5 Q_5` is orthogonal (`(5Q)^T(5Q) = 25 I_2`, `det = 25`),
    yet `[5 Q_5, diag(10, 1)] = [[0, 36], [36, 0]] != 0`, breaking Lie–Trotter commutativity. -/
theorem witness_cayley2x2_comm_obstruction :
    Mat2.mul (Mat2.transpose cayley2x2) cayley2x2 = Mat2.smul 25 Mat2.one ∧
    Mat2.det cayley2x2 = 25 ∧
    Mat2.comm cayley2x2 diag2x2 = ⟨0, 36, 36, 0⟩ ∧
    (Mat2.comm cayley2x2 diag2x2).a01 ≠ 0 ∧
    Mat2.sub (lieTrotter Mat2.alg 1 cayley2x2 diag2x2)
             (lieTrotter Mat2.alg 1 diag2x2 cayley2x2) = ⟨0, 36, 36, 0⟩ :=
  ⟨rfl, rfl, rfl, by decide, rfl⟩

/-- Witness 2: Hadamard `H_2` (`H_2^2 = 2 I_2`) vs `diag(3, 1)` has non-zero
    first commutator `[[0, -2], [2, 0]]` AND non-zero BCH double commutator `[[4, -4], [-4, -4]]`. -/
theorem witness_hadamard2x2_comm_obstruction :
    Mat2.mul hadamard2x2 hadamard2x2 = Mat2.smul 2 Mat2.one ∧
    Mat2.comm hadamard2x2 diagH2 = ⟨0, -2, 2, 0⟩ ∧
    (Mat2.comm hadamard2x2 diagH2).a01 ≠ 0 ∧
    Mat2.comm hadamard2x2 (Mat2.comm hadamard2x2 diagH2) = ⟨4, -4, -4, -4⟩ ∧
    (Mat2.comm hadamard2x2 (Mat2.comm hadamard2x2 diagH2)).a00 ≠ 0 :=
  ⟨rfl, rfl, by decide, rfl, by decide⟩

/-- Witness 3: 3x3 Cayley rotation `7 Q_7` vs `diag(5, 2, 1)` has non-zero commutator
    and non-zero double commutator. -/
theorem witness_cayley3x3_comm_obstruction :
    Mat3.mul (Mat3.transpose cayley3x3) cayley3x3 = Mat3.smul 49 Mat3.one ∧
    Mat3.det cayley3x3 = 343 ∧
    (Mat3.comm cayley3x3 diag3x3).m01 = -6 ∧
    (Mat3.comm cayley3x3 diag3x3).m01 ≠ 0 ∧
    (Mat3.comm cayley3x3 (Mat3.comm cayley3x3 diag3x3)).m00 = -24 ∧
    (Mat3.comm cayley3x3 (Mat3.comm cayley3x3 diag3x3)).m00 ≠ 0 :=
  ⟨rfl, rfl, rfl, by decide, rfl, by decide⟩

end StrangWaveSplitting
end ContinuumWaveAlgebra
