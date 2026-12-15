/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import QIncidenceMatroid.Defs

@[expose] public section

/-!
# Constructive Integer Ring Arithmetic

Derives the commutative ring laws on `Int` directly from `Int.subNatNat` without
invoking propositional extensionality (`propext`) or any other axiom.
-/

namespace QIncidenceMatroid

namespace Z
open Int (subNatNat negSucc)

theorem diffStep (a b : Nat) : subNatNat (a + 1) (b + 1) = subNatNat a b := by
  unfold subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem diffShift (a b n : Nat) : subNatNat (a + n) (b + n) = subNatNat a b := by
  induction n with
  | zero => rfl
  | succ n ih => exact (diffStep (a + n) (b + n)).trans ih

theorem diffZero (a : Nat) : subNatNat a 0 = (a : Int) := by
  unfold subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]
  rfl

theorem zeroDiff (a : Nat) : subNatNat 0 a = -(a : Int) := by
  cases a <;> rfl

theorem addComm (x y : Int) : x + y = y + x := by
  cases x <;> cases y
  case ofNat.ofNat a b => exact congrArg Int.ofNat (Nat.add_comm a b)
  case negSucc.negSucc a b => exact congrArg (fun n => negSucc n.succ) (Nat.add_comm a b)
  all_goals rfl

theorem addZero (x : Int) : x + 0 = x := by cases x <;> rfl

theorem zeroAdd (x : Int) : 0 + x = x := (addComm _ _).trans (addZero x)

theorem negNeg (x : Int) : - -x = x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc => rfl

theorem diffNeg (a b : Nat) : -subNatNat a b = subNatNat b a := by
  induction a generalizing b with
  | zero => rw [zeroDiff, negNeg, diffZero]
  | succ a ih =>
    cases b with
    | zero => rw [diffZero, zeroDiff]
    | succ b => rw [diffStep, diffStep, ih]

theorem addDiff (a b c : Nat) :
    (a : Int) + subNatNat b c = subNatNat (a + b) c := by
  induction b generalizing c with
  | zero =>
    cases c with
    | zero => rw [diffZero, diffZero]; rfl
    | succ => rfl
  | succ b ih =>
    cases c with
    | zero => rw [diffZero, diffZero]; rfl
    | succ c => rw [diffStep, Nat.add_succ, diffStep, ih]

theorem negAddDiff (a b c : Nat) :
    negSucc a + subNatNat b c = subNatNat b (c + (a + 1)) := by
  induction b generalizing c with
  | zero =>
    cases c with
    | zero => rw [Nat.zero_add]; rfl
    | succ c =>
      rw [Nat.succ_add, Nat.add_succ c a, Nat.add_comm c a]
      rfl
  | succ b ih =>
    cases c with
    | zero => rw [diffZero, Nat.zero_add]; rfl
    | succ c => rw [diffStep, Nat.succ_add, diffStep, ih]

def pos : Int → Nat
  | .ofNat n => n
  | .negSucc _ => 0

def neg : Int → Nat
  | .ofNat _ => 0
  | .negSucc n => n + 1

theorem parts (x : Int) : subNatNat (pos x) (neg x) = x := by
  cases x with
  | ofNat n => exact diffZero n
  | negSucc => rfl

theorem moveDiff (x : Int) (a b : Nat) :
    x + subNatNat a b = subNatNat (pos x + a) (neg x + b) := by
  cases x with
  | ofNat n => unfold neg pos; rw [Nat.zero_add, ← addDiff]; rfl
  | negSucc n => unfold neg pos; rw [Nat.zero_add, Nat.add_comm (n + 1), negAddDiff]

theorem addAssoc (x y z : Int) : x + y + z = x + (y + z) := by
  have swap (a b : Nat) (s t : Int) :
      s + (t + subNatNat a b) = t + (s + subNatNat a b) := by
    rw [moveDiff, moveDiff, moveDiff, moveDiff, ← Nat.add_assoc, ← Nat.add_assoc,
        Nat.add_comm (pos s), Nat.add_comm (neg s), Nat.add_assoc, Nat.add_assoc]
  rw [addComm (x + y), addComm y z, ← parts y, swap _ _ z x]

theorem addSwap (x y z : Int) : x + (y + z) = y + (x + z) := by
  rw [← addAssoc, addComm x, addAssoc]

theorem negCancel (x : Int) : -x + x = 0 := by
  have h (n : Nat) : subNatNat n n = 0 := by
    have e := diffShift 0 0 n
    rw [Nat.zero_add] at e
    exact e
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact h (n + 1)
  | negSucc n => exact h (n + 1)

theorem inverse (x y : Int) (h : x + y = 0) : x = -y := by
  rw [← zeroAdd (-y), ← h, addAssoc, addComm y, negCancel, addZero]

theorem negSum (x y : Int) : -(x + y) = -x + -y := by
  symm
  apply inverse
  rw [addAssoc, addSwap (-y), ← addAssoc, negCancel, zeroAdd, negCancel]

theorem mulComm (x y : Int) : x * y = y * x := by
  cases x <;> cases y
  case ofNat.ofNat a b => exact congrArg Int.ofNat (Nat.mul_comm a b)
  case ofNat.negSucc a b => exact congrArg Int.negOfNat (Nat.mul_comm a (b + 1))
  case negSucc.ofNat a b => exact congrArg Int.negOfNat (Nat.mul_comm (a + 1) b)
  case negSucc.negSucc a b => exact congrArg Int.ofNat (Nat.mul_comm (a + 1) (b + 1))

theorem mulZero (x : Int) : x * 0 = 0 := by cases x <;> rfl

theorem zeroMul (x : Int) : 0 * x = 0 := (mulComm _ _).trans (mulZero x)

theorem mulOne (x : Int) : x * 1 = x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n + 1))

theorem oneMul (x : Int) : 1 * x = x := (mulComm _ _).trans (mulOne x)

theorem scaleDiff (n a b : Nat) :
    (n : Int) * subNatNat a b = subNatNat (n * a) (n * b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact (zeroDiff (n * (b + 1))).symm
  | succ a ih =>
    cases b with
    | zero => rw [diffZero, Nat.mul_zero, diffZero]; rfl
    | succ b => rw [diffStep, Nat.mul_succ, Nat.mul_succ, diffShift, ih]

theorem negScale (n : Nat) (x : Int) : -(n : Int) * x = -((n : Int) * x) := by
  cases n with
  | zero => change 0 * x = -(0 * x); rw [zeroMul]; rfl
  | succ n =>
    cases x with
    | ofNat => rfl
    | negSucc k => exact (negNeg (↑((n + 1) * (k + 1)))).symm

theorem diffAdd (a b c d : Nat) :
    subNatNat a b + subNatNat c d = subNatNat (a + c) (b + d) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    cases b with
    | zero => rw [Nat.zero_add]; exact zeroAdd _
    | succ b => rw [Nat.add_comm (b + 1)]; exact negAddDiff b c d
  | succ a ih =>
    cases b with
    | zero => rw [diffZero, Nat.zero_add, addDiff]
    | succ b => rw [diffStep, Nat.succ_add, Nat.succ_add, diffStep, ih]

theorem scaleAdd (n : Nat) (x y : Int) :
    (n : Int) * (x + y) = n * x + n * y := by
  rw [← parts x, ← parts y, diffAdd, scaleDiff, scaleDiff, scaleDiff,
      diffAdd, Nat.mul_add, Nat.mul_add]

theorem mulAdd (x y z : Int) : x * (y + z) = x * y + x * z := by
  cases x with
  | ofNat n => exact scaleAdd n y z
  | negSucc n =>
    change -(↑(n + 1) : Int) * (y + z) = -(↑(n + 1) : Int) * y + -(↑(n + 1) : Int) * z
    rw [negScale, negScale, negScale, scaleAdd, negSum]

theorem addMul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [mulComm, mulAdd, mulComm z x, mulComm z y]

theorem negMul (x y : Int) : (-x) * y = -(x * y) := by
  apply inverse
  rw [← addMul, negCancel, zeroMul]

theorem mulNeg (x y : Int) : x * (-y) = -(x * y) := by
  rw [mulComm, negMul, mulComm]

theorem mulAssoc (x y z : Int) : x * y * z = x * (y * z) := by
  have h (n : Nat) : (n : Int) * y * z = n * (y * z) := by
    induction n with
    | zero => change 0 * y * z = 0 * (y * z); rw [zeroMul, zeroMul, zeroMul]
    | succ n ih =>
      change ((n : Int) + 1) * y * z = ((n : Int) + 1) * (y * z)
      rw [addMul, oneMul, addMul, ih, addMul, oneMul]
  cases x with
  | ofNat n => exact h n
  | negSucc n =>
    change -(↑(n + 1) : Int) * y * z = -(↑(n + 1) : Int) * (y * z)
    rw [negMul, negMul, negMul, h]

theorem mulSwap (x y z : Int) : x * (y * z) = y * (x * z) := by
  rw [← mulAssoc, mulComm x, mulAssoc]

theorem square (x : Int) : x ^ 2 = x * x := by
  have h (n : Nat) : n ^ 2 = n * n := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  cases x with
  | ofNat n => exact congrArg Int.ofNat (h n)
  | negSucc n => exact congrArg Int.ofNat (h (n + 1))

end Z

instance : Cert.Laws Int :=
  ⟨Z.addZero, Z.zeroAdd, Z.addAssoc, Z.addSwap, Z.inverse, Z.negNeg,
   Z.mulZero, Z.zeroMul, Z.mulOne, Z.oneMul, Z.mulAssoc, Z.mulSwap,
   Z.mulComm, Z.mulAdd, Z.addMul, Z.negMul, Z.negCancel, id,
   rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end QIncidenceMatroid
