/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import QIncidenceMatroid.Defs

@[expose] public section

/-!
# Reflective Commutative-Ring Polynomial Checker

Expands multivariate ring expressions over `Cert.Laws R` into sorted monomials
accumulated in a prefix tree and verifies zero identities by kernel reduction
(`decide +kernel`) with zero axioms.
-/

namespace QIncidenceMatroid

open Cert.Laws

abbrev Env (R : Type) := Nat → R
abbrev Mon := List Nat

def product {R : Type} [Mul R] [OfNat R 1] (v : Env R) : Mon → R
  | .nil => 1
  | i :: m => v i * product v m

def insertVar (i : Nat) : Mon → Mon
  | .nil => [i]
  | j :: m =>
    match Nat.ble i j with
    | true => i :: j :: m
    | false => j :: insertVar i m

theorem productInsert {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (i : Nat) (m : Mon) :
    product v (insertVar i m) = v i * product v m := by
  induction m with
  | nil => rfl
  | cons j m ih =>
    unfold insertVar
    cases Nat.ble i j with
    | true => rfl
    | false =>
      change v j * product v (insertVar i m) = v i * (v j * product v m)
      rw [ih, mulSwap]

def joinMon : Mon → Mon → Mon
  | .nil, n => n
  | i :: m, n => insertVar i (joinMon m n)

theorem productJoin {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (m n : Mon) :
    product v (joinMon m n) = product v m * product v n := by
  induction m with
  | nil => exact (oneMul _).symm
  | cons i m ih =>
    rw [joinMon, productInsert, ih, product, mulAssoc]

inductive Terms where
  | nil
  | term : Int → Mon → Terms → Terms

namespace Terms

def val {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) : Terms → R
  | nil => 0
  | term c m p => lift c * product v m + val v p

def plus : Terms → Terms → Terms
  | nil, q => q
  | term c m p, q => term c m (plus p q)

def scale (a : Int) (m : Mon) : Terms → Terms
  | nil => nil
  | term c n p => term (a * c) (joinMon m n) (scale a m p)

def times : Terms → Terms → Terms
  | nil, _ => nil
  | term c m p, q => plus (scale c m q) (times p q)

theorem valPlus {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (p q : Terms) : val v (plus p q) = val v p + val v q := by
  induction p with
  | nil => exact (zeroAdd _).symm
  | term c m p ih => rw [plus, val, ih, val, addAssoc]

theorem valScale {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (a : Int) (m : Mon) (p : Terms) :
    val v (scale a m p) = lift a * product v m * val v p := by
  induction p with
  | nil => exact (mulZero _).symm
  | term c n p ih =>
    rw [scale, val, ih, productJoin, liftMul, val, mulAdd,
        mulAssoc (lift a), mulAssoc (lift a), mulSwap (lift c), mulAssoc (lift a)]

theorem valTimes {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (p q : Terms) : val v (times p q) = val v p * val v q := by
  induction p with
  | nil => exact (zeroMul _).symm
  | term c m p ih => rw [times, valPlus, valScale, ih, val, addMul]

end Terms

inductive Tree where
  | leaf : Int → Tree
  | fork : Nat → Tree → Tree → Tree

namespace Tree

def val {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) : Tree → R
  | leaf c => lift c
  | fork i p q => v i * val v p + val v q

def single (a : Int) : Mon → Tree
  | .nil => leaf a
  | i :: m => fork i (single a m) (leaf 0)

def addTerm (a : Int) : Tree → Mon → Tree
  | leaf c, .nil => leaf (a + c)
  | leaf c, i :: m => fork i (single a m) (leaf c)
  | fork j p q, .nil => fork j p (addTerm a q .nil)
  | fork j p q, i :: m =>
    match Nat.beq i j with
    | true => fork j (addTerm a p m) q
    | false =>
      match Nat.ble i j with
      | true => fork i (single a m) (fork j p q)
      | false => fork j p (addTerm a q (i :: m))

def collect : Terms → Tree
  | .nil => leaf 0
  | .term c m p => addTerm c (collect p) m

def zero : Tree → Bool
  | leaf c => decide (c = 0)
  | fork _ p q => zero p && zero q

theorem valSingle {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (a : Int) (m : Mon) :
    val v (single a m) = lift a * product v m := by
  induction m with
  | nil => exact (mulOne (lift a)).symm
  | cons i m ih =>
    change v i * val v (single a m) + lift 0 = lift a * (v i * product v m)
    rw [liftZero, addZero, ih, mulSwap]

theorem valAddTerm {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (a : Int) (t : Tree) (m : Mon) :
    val v (addTerm a t m) = lift a * product v m + val v t := by
  induction t generalizing m with
  | leaf c =>
    cases m with
    | nil => rw [product, mulOne]; exact liftAdd a c
    | cons i m => rw [addTerm, val, val, valSingle, product, mulSwap, val]
  | fork j p q hp hq =>
    cases m with
    | nil => rw [addTerm, val, hq, val, addSwap]
    | cons i m =>
      unfold addTerm
      cases e : Nat.beq i j with
      | true =>
        have h := Nat.eq_of_beq_eq_true e
        change val v (fork j (addTerm a p m) q) = _
        rw [val, hp, h, product, mulAdd, mulSwap (v j) (lift a), addAssoc, val]
      | false =>
        cases Nat.ble i j with
        | true =>
          change val v (fork i (single a m) (fork j p q)) = _
          rw [val, valSingle, product, mulSwap]
        | false =>
          change val v (fork j p (addTerm a q (i :: m))) = _
          rw [val, hq, val, addSwap]

theorem valCollect {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (p : Terms) : val v (collect p) = p.val v := by
  induction p with
  | nil => exact liftZero
  | term c m p ih => rw [collect, valAddTerm, ih]; rfl

theorem valZero {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (t : Tree) (h : zero t = true) : val v t = 0 := by
  induction t with
  | leaf c => rw [val, of_decide_eq_true h, liftZero]
  | fork i p q hp hq =>
    unfold zero at h
    cases e : zero p with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      rw [val, hp e, hq h, mulZero, addZero]

end Tree

inductive Expr where
  | var : Nat → Expr
  | zero
  | one
  | plus : Expr → Expr → Expr
  | neg : Expr → Expr
  | times : Expr → Expr → Expr

instance : Add Expr := ⟨.plus⟩
instance : Mul Expr := ⟨.times⟩
instance : Neg Expr := ⟨.neg⟩
instance : Sub Expr := ⟨fun x y => x + -y⟩
instance : OfNat Expr 0 := ⟨.zero⟩
instance : OfNat Expr 1 := ⟨.one⟩

namespace Expr

def eval {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1]
    (v : Env R) : Expr → R
  | var i => v i
  | zero => 0
  | one => 1
  | plus p q => eval v p + eval v q
  | neg p => -eval v p
  | times p q => eval v p * eval v q

def expand : Expr → Terms
  | var i => .term 1 [i] .nil
  | one => .term 1 .nil .nil
  | zero => .nil
  | plus p q => .plus (expand p) (expand q)
  | neg p => .scale (-1) .nil (expand p)
  | times p q => .times (expand p) (expand q)

theorem valExpand {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (e : Expr) : (expand e).val v = eval v e := by
  induction e with
  | var i =>
    change lift 1 * (v i * 1) + 0 = v i
    rw [liftOne, addZero, oneMul, mulOne]
  | one => change lift 1 * 1 + 0 = (1 : R); rw [liftOne, mulOne, addZero]
  | zero => rfl
  | plus p q hp hq => rw [expand, Terms.valPlus, hp, hq]; rfl
  | neg p hp =>
    rw [expand, Terms.valScale, liftNegOne, product, mulOne, negMul, oneMul, hp]; rfl
  | times p q hp hq => rw [expand, Terms.valTimes, hp, hq]; rfl

theorem identity {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Cert.Laws R]
    (v : Env R) (p q : Expr)
    (h : (Tree.collect (expand (p - q))).zero = true) : eval v p = eval v q := by
  have e := Tree.valZero v _ h
  rw [Tree.valCollect, valExpand] at e
  exact (inverse (eval v p) (-eval v q) e).trans (negNeg _)

end Expr

def env {R : Type} [OfNat R 0] : List R → Env R
  | .nil, _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => env xs n

end QIncidenceMatroid
