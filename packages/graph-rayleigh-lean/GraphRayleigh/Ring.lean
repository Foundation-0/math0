/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import GraphRayleigh.ZeroAxiomArith

@[expose] public section

/-! A small reifier for the pure-`Init` polynomial checker.
`iring [x, y]` names the opaque atoms of an integer identity. Type class
resolution builds syntax trees along with their evaluation proofs. -/
open GraphRayleigh.Arith

namespace GraphRayleigh.Reflection

def read : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, i + 1 => read xs i

class Index (xs : List Int) (a : Int) (i : outParam Nat) : Prop where
  eq : read xs i = a

instance {xs a} : Index (a :: xs) a 0 := ⟨rfl⟩
instance (priority := low) {xs a i b} [h : Index xs a i] :
    Index (b :: xs) a (i + 1) := ⟨h.eq⟩

class Code (xs : List Int) (a : Int) (e : outParam RingExpr) : Prop where
  eq : evalExpr (read xs) e = a

instance (priority := high) {xs a i} [h : Index xs a i] :
    Code xs a (.var i) := ⟨h.eq⟩

instance {xs} : Code xs 0 (.const 0) := ⟨rfl⟩
instance {xs} : Code xs 1 (.const 1) := ⟨rfl⟩
instance {xs} : Code xs 2 (.const 2) := ⟨rfl⟩

private theorem congr₂ (op : Int → Int → Int) {a b c d : Int} (h : a = b) (k : c = d) :
    op a c = op b d := by rw [h, k]

variable {xs : List Int} {a b : Int} {e f : RingExpr}
    [ha : Code xs a e] [hb : Code xs b f]

instance : Code xs (a + b) (.add e f) := ⟨congr₂ (· + ·) ha.eq hb.eq⟩
instance : Code xs (a - b) (.sub e f) := ⟨congr₂ (· - ·) ha.eq hb.eq⟩
instance : Code xs (a * b) (.mul e f) := ⟨congr₂ (· * ·) ha.eq hb.eq⟩
instance : Code xs (-a) (.neg e) := ⟨congrArg Neg.neg ha.eq⟩

theorem certify (env : List Int) {x y : Int} {u v : RingExpr}
    [hx : Code env x u] [hy : Code env y v] (h : normExpr u = normExpr v) : x = y :=
  hx.eq.symm.trans ((ring_eq _ u v h).trans hy.eq)

macro "iring " xs:term : tactic => `(tactic| refine certify $xs ?_ <;> rfl)

end GraphRayleigh.Reflection

end
