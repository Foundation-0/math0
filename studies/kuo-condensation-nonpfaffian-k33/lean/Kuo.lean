prelude
import Init.Data.Int.Basic
import Init.Data.List.Notation

/-! Derive the ring laws from differences of naturals. Importing the general
integer lemmas would bring in dependencies on propositional extensionality. -/
namespace Kuo
open Int (subNatNat negSucc)

theorem diffStep (a b : Nat) : subNatNat (a+1) (b+1) = subNatNat a b := by
  unfold subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem diffShift (a b n : Nat) : subNatNat (a+n) (b+n) = subNatNat a b := by
  induction n with
  | zero => rfl
  | succ n ih => exact (diffStep (a+n) (b+n)).trans ih

theorem diffZero (a : Nat) : subNatNat a 0 = (a : Int) := by
  unfold subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]
  rfl

theorem zeroDiff (a : Nat) : subNatNat 0 a = -(a : Int) := by
  cases a <;> rfl

theorem addComm (x y : Int) : x+y = y+x := by
  cases x <;> cases y
  case ofNat.ofNat a b => exact congrArg Int.ofNat (Nat.add_comm a b)
  case negSucc.negSucc a b => exact congrArg (fun n => negSucc n.succ) (Nat.add_comm a b)
  all_goals rfl

theorem addZero (x : Int) : x+0 = x := by cases x <;> rfl

theorem zeroAdd (x : Int) : 0+x = x := (addComm _ _).trans (addZero x)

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
    (a : Int) + subNatNat b c = subNatNat (a+b) c := by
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
    negSucc a + subNatNat b c = subNatNat b (c+(a+1)) := by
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
  | .negSucc n => n+1

theorem parts (x : Int) : subNatNat (pos x) (neg x) = x := by
  cases x with
  | ofNat n => exact diffZero n
  | negSucc => rfl

theorem moveDiff (x : Int) (a b : Nat) :
    x + subNatNat a b = subNatNat (pos x+a) (neg x+b) := by
  cases x with
  | ofNat n => unfold neg pos; rw [Nat.zero_add, ← addDiff]; rfl
  | negSucc n => unfold neg pos; rw [Nat.zero_add, Nat.add_comm (n+1), negAddDiff]

theorem addAssoc (x y z : Int) : x+y+z = x+(y+z) := by
  have swap (a b : Nat) (s t : Int) :
      s+(t+subNatNat a b) = t+(s+subNatNat a b) := by
    rw [moveDiff, moveDiff, moveDiff, moveDiff, ← Nat.add_assoc, ← Nat.add_assoc,
        Nat.add_comm (pos s), Nat.add_comm (neg s), Nat.add_assoc, Nat.add_assoc]
  rw [addComm (x+y), addComm y z, ← parts y, swap _ _ z x]

theorem addSwap (x y z : Int) : x+(y+z) = y+(x+z) := by
  rw [← addAssoc, addComm x, addAssoc]

theorem negCancel (x : Int) : -x+x = 0 := by
  have h (n : Nat) : subNatNat n n = 0 := by
    have e := diffShift 0 0 n
    rw [Nat.zero_add] at e
    exact e
  cases x with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => exact h (n+1)
  | negSucc n => exact h (n+1)

theorem inverse (x y : Int) (h : x+y = 0) : x = -y := by
  rw [← zeroAdd (-y), ← h, addAssoc, addComm y, negCancel, addZero]

theorem negSum (x y : Int) : -(x+y) = -x + -y := by
  symm
  apply inverse
  rw [addAssoc, addSwap (-y), ← addAssoc, negCancel, zeroAdd, negCancel]

theorem mulComm (x y : Int) : x*y = y*x := by
  cases x <;> cases y
  case ofNat.ofNat a b => exact congrArg Int.ofNat (Nat.mul_comm a b)
  case ofNat.negSucc a b => exact congrArg Int.negOfNat (Nat.mul_comm a (b+1))
  case negSucc.ofNat a b => exact congrArg Int.negOfNat (Nat.mul_comm (a+1) b)
  case negSucc.negSucc a b => exact congrArg Int.ofNat (Nat.mul_comm (a+1) (b+1))

theorem mulZero (x : Int) : x*0 = 0 := by cases x <;> rfl

theorem zeroMul (x : Int) : 0*x = 0 := (mulComm _ _).trans (mulZero x)

theorem mulOne (x : Int) : x*1 = x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n+1))

theorem oneMul (x : Int) : 1*x = x := (mulComm _ _).trans (mulOne x)

theorem scaleDiff (n a b : Nat) :
    (n : Int) * subNatNat a b = subNatNat (n*a) (n*b) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact (zeroDiff (n*(b+1))).symm
  | succ a ih =>
    cases b with
    | zero => rw [diffZero, Nat.mul_zero, diffZero]; rfl
    | succ b => rw [diffStep, Nat.mul_succ, Nat.mul_succ, diffShift, ih]

theorem negScale (n : Nat) (x : Int) : -(n : Int) * x = -((n : Int)*x) := by
  cases n with
  | zero => change 0*x = -(0*x); rw [zeroMul]; rfl
  | succ n =>
    cases x with
    | ofNat => rfl
    | negSucc k => exact (negNeg (↑((n+1)*(k+1)))).symm

theorem diffAdd (a b c d : Nat) :
    subNatNat a b + subNatNat c d = subNatNat (a+c) (b+d) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    cases b with
    | zero => rw [Nat.zero_add]; exact zeroAdd _
    | succ b => rw [Nat.add_comm (b+1)]; exact negAddDiff b c d
  | succ a ih =>
    cases b with
    | zero => rw [diffZero, Nat.zero_add, addDiff]
    | succ b => rw [diffStep, Nat.succ_add, Nat.succ_add, diffStep, ih]

theorem scaleAdd (n : Nat) (x y : Int) :
    (n : Int)*(x+y) = n*x + n*y := by
  rw [← parts x, ← parts y, diffAdd, scaleDiff, scaleDiff, scaleDiff,
      diffAdd, Nat.mul_add, Nat.mul_add]

theorem mulAdd (x y z : Int) : x*(y+z) = x*y+x*z := by
  cases x with
  | ofNat n => exact scaleAdd n y z
  | negSucc n =>
    change -(↑(n+1) : Int)*(y+z) = -(↑(n+1) : Int)*y + -(↑(n+1) : Int)*z
    rw [negScale, negScale, negScale, scaleAdd, negSum]

theorem addMul (x y z : Int) : (x+y)*z = x*z+y*z := by
  rw [mulComm, mulAdd, mulComm z x, mulComm z y]

theorem negMul (x y : Int) : (-x)*y = -(x*y) := by
  apply inverse
  rw [← addMul, negCancel, zeroMul]

theorem mulNeg (x y : Int) : x*(-y) = -(x*y) := by
  rw [mulComm, negMul, mulComm]

theorem mulAssoc (x y z : Int) : x*y*z = x*(y*z) := by
  have h (n : Nat) : (n : Int)*y*z = n*(y*z) := by
    induction n with
    | zero => change 0*y*z = 0*(y*z); rw [zeroMul, zeroMul, zeroMul]
    | succ n ih =>
      change ((n : Int)+1)*y*z = ((n : Int)+1)*(y*z)
      rw [addMul, oneMul, addMul, ih, addMul, oneMul]
  cases x with
  | ofNat n => exact h n
  | negSucc n =>
    change -(↑(n+1) : Int)*y*z = -(↑(n+1) : Int)*(y*z)
    rw [negMul, negMul, negMul, h]

theorem mulSwap (x y z : Int) : x*(y*z) = y*(x*z) := by
  rw [← mulAssoc, mulComm x, mulAssoc]

theorem square (x : Int) : x^2 = x*x := by
  have h (n : Nat) : n^2 = n*n := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  cases x with
  | ofNat n => exact congrArg Int.ofNat (h n)
  | negSucc n => exact congrArg Int.ofNat (h (n+1))
end Kuo

/-! A small polynomial identity checker. Expand into a list of terms, sort the
variables in each monomial, then accumulate coefficients in a prefix tree.
Correctness needs no ordering invariant. Even a badly ordered tree that passes
the final zero test denotes zero. -/
namespace Kuo
abbrev Env := Nat → Int
abbrev Mon := List Nat

def product (v : Env) : Mon → Int
  | .nil => 1
  | i::m => v i * product v m

def insertVar (i : Nat) : Mon → Mon
  | .nil => (i :: .nil)
  | j::m => match Nat.ble i j with
    | true => i::j::m
    | false => j::insertVar i m

theorem productInsert (v : Env) (i : Nat) (m : Mon) :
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
  | i::m, n => insertVar i (joinMon m n)

theorem productJoin (v : Env) (m n : Mon) :
    product v (joinMon m n) = product v m * product v n := by
  induction m with
  | nil => exact (oneMul _).symm
  | cons i m ih =>
    rw [joinMon, productInsert, ih, product, mulAssoc]

inductive Terms where
  | nil
  | term : Int → Mon → Terms → Terms

namespace Terms
def val (v : Env) : Terms → Int
  | nil => 0
  | term c m p => c * product v m + val v p

def plus : Terms → Terms → Terms
  | nil, q => q
  | term c m p, q => term c m (plus p q)

def scale (a : Int) (m : Mon) : Terms → Terms
  | nil => nil
  | term c n p => term (a*c) (joinMon m n) (scale a m p)

def times : Terms → Terms → Terms
  | nil, _ => nil
  | term c m p, q => plus (scale c m q) (times p q)

theorem valPlus (v : Env) (p q : Terms) : val v (plus p q) = val v p + val v q := by
  induction p with
  | nil => exact (zeroAdd _).symm
  | term c m p ih => rw [plus, val, ih, val, addAssoc]

theorem valScale (v : Env) (a : Int) (m : Mon) (p : Terms) :
    val v (scale a m p) = a * product v m * val v p := by
  induction p with
  | nil => exact (mulZero _).symm
  | term c n p ih =>
    rw [scale, val, ih, productJoin, val, mulAdd, mulAssoc a, mulAssoc a, mulSwap c, mulAssoc a]

theorem valTimes (v : Env) (p q : Terms) : val v (times p q) = val v p * val v q := by
  induction p with
  | nil => exact (zeroMul _).symm
  | term c m p ih => rw [times, valPlus, valScale, ih, val, addMul]
end Terms

inductive Tree where
  | leaf : Int → Tree
  | fork : Nat → Tree → Tree → Tree

namespace Tree
def val (v : Env) : Tree → Int
  | leaf c => c
  | fork i p q => v i * val v p + val v q

def single (a : Int) : Mon → Tree
  | .nil => leaf a
  | i::m => fork i (single a m) (leaf 0)

def addTerm (a : Int) : Tree → Mon → Tree
  | leaf c, .nil => leaf (a+c)
  | leaf c, i::m => fork i (single a m) (leaf c)
  | fork j p q, .nil => fork j p (addTerm a q .nil)
  | fork j p q, i::m => match Nat.beq i j with
    | true => fork j (addTerm a p m) q
    | false => match Nat.ble i j with
      | true => fork i (single a m) (fork j p q)
      | false => fork j p (addTerm a q (i::m))

def collect : Terms → Tree
  | .nil => leaf 0
  | .term c m p => addTerm c (collect p) m

def zero : Tree → Bool
  | leaf c => decide (c = 0)
  | fork _ p q => zero p && zero q

theorem valSingle (v : Env) (a : Int) (m : Mon) :
    val v (single a m) = a * product v m := by
  induction m with
  | nil => exact (mulOne a).symm
  | cons i m ih =>
    change v i * val v (single a m) + 0 = a * (v i * product v m)
    rw [addZero, ih, mulSwap]

theorem valAddTerm (v : Env) (a : Int) (t : Tree) (m : Mon) :
    val v (addTerm a t m) = a * product v m + val v t := by
  induction t generalizing m with
  | leaf c =>
    cases m with
    | nil => rw [product, mulOne]; rfl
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
        rw [val, hp, h, product, mulAdd, mulSwap (v j) a, addAssoc, val]
      | false =>
        cases Nat.ble i j with
        | true =>
          change val v (fork i (single a m) (fork j p q)) = _
          rw [val, valSingle, product, mulSwap]
        | false =>
          change val v (fork j p (addTerm a q (i::m))) = _
          rw [val, hq, val, addSwap]

theorem valCollect (v : Env) (p : Terms) : val v (collect p) = p.val v := by
  induction p with
  | nil => rfl
  | term c m p ih => rw [collect, valAddTerm, ih]; rfl

theorem valZero (v : Env) (t : Tree) (h : zero t = true) : val v t = 0 := by
  induction t with
  | leaf c => exact of_decide_eq_true h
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
  | plus : Expr → Expr → Expr
  | neg : Expr → Expr
  | times : Expr → Expr → Expr

instance : Add Expr := ⟨.plus⟩
instance : Mul Expr := ⟨.times⟩
instance : Neg Expr := ⟨.neg⟩
instance : Sub Expr := ⟨fun x y => x + -y⟩
instance : OfNat Expr 0 := ⟨.zero⟩

namespace Expr
def eval (v : Env) : Expr → Int
  | var i => v i
  | zero => 0
  | plus p q => eval v p + eval v q
  | neg p => -eval v p
  | times p q => eval v p * eval v q

def expand : Expr → Terms
  | var i => .term 1 (i :: .nil) .nil
  | zero => .nil
  | plus p q => .plus (expand p) (expand q)
  | neg p => .scale (-1) .nil (expand p)
  | times p q => .times (expand p) (expand q)

theorem valExpand (v : Env) (e : Expr) : (expand e).val v = eval v e := by
  induction e with
  | var i =>
    change 1 * (v i * 1) + 0 = v i
    rw [addZero, oneMul, mulOne]
  | zero => rfl
  | plus p q hp hq => rw [expand, Terms.valPlus, hp, hq]; rfl
  | neg p hp =>
    rw [expand, Terms.valScale, product, mulOne, negMul, oneMul, hp]; rfl
  | times p q hp hq => rw [expand, Terms.valTimes, hp, hq]; rfl

theorem identity (v : Env) (p q : Expr)
    (h : (Tree.collect (expand (p-q))).zero = true) : eval v p = eval v q := by
  have e := Tree.valZero v _ h
  rw [Tree.valCollect, valExpand] at e
  exact (inverse (eval v p) (-eval v q) e).trans (negNeg _)
end Expr

def env : List Int → Env
  | .nil, _ => 0
  | x::_, 0 => x
  | _::xs, n+1 => env xs n
end Kuo

namespace Kuo
section
variable {R : Type} [Add R] [Mul R] [Sub R]

def det2 (a b c d : R) := a*d - b*c

def det3 (a b c d e f g h i : R) :=
  a*det2 e f h i - b*det2 d f g i + c*det2 d e g h

def det4 (a b c d e f g h i j k l m n o p : R) :=
  a*det3 f g h j k l n o p - b*det3 e g h i k l m o p +
  c*det3 e f h i j l m n p - d*det3 e f g i j k m n o

def pf4 (a b c d e f : R) := a*f - b*e + c*d

/-- Upper triangle in row order. Expand on vertex 1. -/
def pf6 (a b c d e f g h i j k l m n o : R) :=
  a*pf4 j k l m n o - b*pf4 g h i m n o + c*pf4 f h i k l o -
  d*pf4 f g i j l n + e*pf4 f g h j k m

def skewDet4 [Neg R] [OfNat R 0] (a b c d e f : R) :=
  det4 0 a b c (-a) 0 d e (-b) (-d) 0 f (-c) (-e) (-f) 0

def det5 (x11 x12 x13 x14 x15
          x21 x22 x23 x24 x25
          x31 x32 x33 x34 x35
          x41 x42 x43 x44 x45
          x51 x52 x53 x54 x55 : R) :=
  x11*det4 x22 x23 x24 x25 x32 x33 x34 x35 x42 x43 x44 x45 x52 x53 x54 x55 -
  x12*det4 x21 x23 x24 x25 x31 x33 x34 x35 x41 x43 x44 x45 x51 x53 x54 x55 +
  x13*det4 x21 x22 x24 x25 x31 x32 x34 x35 x41 x42 x44 x45 x51 x52 x54 x55 -
  x14*det4 x21 x22 x23 x25 x31 x32 x33 x35 x41 x42 x43 x45 x51 x52 x53 x55 +
  x15*det4 x21 x22 x23 x24 x31 x32 x33 x34 x41 x42 x43 x44 x51 x52 x53 x54

def det6 (x11 x12 x13 x14 x15 x16
          x21 x22 x23 x24 x25 x26
          x31 x32 x33 x34 x35 x36
          x41 x42 x43 x44 x45 x46
          x51 x52 x53 x54 x55 x56
          x61 x62 x63 x64 x65 x66 : R) :=
  x11*det5 x22 x23 x24 x25 x26 x32 x33 x34 x35 x36 x42 x43 x44 x45 x46 x52 x53 x54 x55 x56 x62 x63 x64 x65 x66 -
  x12*det5 x21 x23 x24 x25 x26 x31 x33 x34 x35 x36 x41 x43 x44 x45 x46 x51 x53 x54 x55 x56 x61 x63 x64 x65 x66 +
  x13*det5 x21 x22 x24 x25 x26 x31 x32 x34 x35 x36 x41 x42 x44 x45 x46 x51 x52 x54 x55 x56 x61 x62 x64 x65 x66 -
  x14*det5 x21 x22 x23 x25 x26 x31 x32 x33 x35 x36 x41 x42 x43 x45 x46 x51 x52 x53 x55 x56 x61 x62 x63 x65 x66 +
  x15*det5 x21 x22 x23 x24 x26 x31 x32 x33 x34 x36 x41 x42 x43 x44 x46 x51 x52 x53 x54 x56 x61 x62 x63 x64 x66 -
  x16*det5 x21 x22 x23 x24 x25 x31 x32 x33 x34 x35 x41 x42 x43 x44 x45 x51 x52 x53 x54 x55 x61 x62 x63 x64 x65

def skewDet6 [Neg R] [OfNat R 0] (a b c d e f g h i j k l m n o : R) :=
  det6 0 a b c d e
    (-a) 0 f g h i
    (-b) (-f) 0 j k l
    (-c) (-g) (-j) 0 m n
    (-d) (-h) (-k) (-m) 0 o
    (-e) (-i) (-l) (-n) (-o) 0
end

open Expr (var)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem dodgson3 (a b c d e f g h i : Int) :
    det3 a b c d e f g h i * e =
    det2 a b d e * det2 e f h i - det2 b c e f * det2 d e g h :=
  Expr.identity (env [a,b,c,d,e,f,g,h,i])
    (det3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) * var 4)
    (det2 (var 0) (var 1) (var 3) (var 4) * det2 (var 4) (var 5) (var 7) (var 8) -
     det2 (var 1) (var 2) (var 4) (var 5) * det2 (var 3) (var 4) (var 6) (var 7)) (by decide +kernel)

theorem dodgson4 (a b c d e f g h i j k l m n o p : Int) :
    det4 a b c d e f g h i j k l m n o p * det2 f g j k =
    det3 a b c e f g i j k * det3 f g h j k l n o p -
    det3 b c d f g h j k l * det3 e f g i j k m n o := by
  let D (a b c d e f g h i : Nat) :=
    det3 (var a) (var b) (var c) (var d) (var e) (var f) (var g) (var h) (var i)
  exact Expr.identity (env [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p])
    (det4 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14) (var 15) *
      det2 (var 5) (var 6) (var 9) (var 10))
    (D 0 1 2 4 5 6 8 9 10 * D 5 6 7 9 10 11 13 14 15 -
     D 1 2 3 5 6 7 9 10 11 * D 4 5 6 8 9 10 12 13 14) (by decide +kernel)

theorem pfSquare4 (a b c d e f : Int) :
    skewDet4 a b c d e f = (pf4 a b c d e f)^2 := by
  rw [square]
  let P := pf4 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
  exact Expr.identity (env [a,b,c,d,e,f])
    (skewDet4 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)) (P*P) (by decide +kernel)

/-- Subscripts denote deleted vertices. The common pair 5,6 has entry o. -/
theorem plucker6 (a b c d e f g h i j k l m n o : Int) :
    pf6 a b c d e f g h i j k l m n o * o =
    pf4 j k l m n o * pf4 a d e h i o -
    pf4 g h i m n o * pf4 b d e k l o +
    pf4 f h i k l o * pf4 c d e m n o := by
  let P (x y z s t : Nat) := pf4 (var x) (var y) (var z) (var s) (var t) (var 14)
  exact Expr.identity (env [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o])
    (pf6 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14) * var 14)
    (P 9 10 11 12 13 * P 0 3 4 7 8 - P 6 7 8 12 13 * P 1 3 4 10 11 +
     P 5 7 8 10 11 * P 2 3 4 12 13) (by decide +kernel)

/- Each first-row minor is minus the product of two Pfaffians.
Checking one cofactor at a time bounds the size of the reduction. -/
def minor12 {R : Type} [Add R] [Mul R] [Sub R] [Neg R] [OfNat R 0]
    (a b c d e f g h i j k l m n o : R) :=
  det5 (-a) f g h i
       (-b) 0 j k l
       (-c) (-j) 0 m n
       (-d) (-k) (-m) 0 o
       (-e) (-l) (-n) (-o) 0

theorem minor12Factor (a b c d e f g h i j k l m n o : Int) :
    minor12 a b c d e f g h i j k l m n o =
    -(pf4 j k l m n o * pf6 a b c d e f g h i j k l m n o) :=
  Expr.identity (env [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o])
    (minor12 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))
    (-(pf4 (var 9) (var 10) (var 11) (var 12) (var 13) (var 14) *
      pf6 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))) (by decide +kernel)

def minor13 {R : Type} [Add R] [Mul R] [Sub R] [Neg R] [OfNat R 0]
    (a b c d e f g h i j k l m n o : R) :=
  det5 (-a) 0 g h i
       (-b) (-f) j k l
       (-c) (-g) 0 m n
       (-d) (-h) (-m) 0 o
       (-e) (-i) (-n) (-o) 0

theorem minor13Factor (a b c d e f g h i j k l m n o : Int) :
    minor13 a b c d e f g h i j k l m n o =
    -(pf4 g h i m n o * pf6 a b c d e f g h i j k l m n o) :=
  Expr.identity (env [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o])
    (minor13 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))
    (-(pf4 (var 6) (var 7) (var 8) (var 12) (var 13) (var 14) *
      pf6 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))) (by decide +kernel)

def minor14 {R : Type} [Add R] [Mul R] [Sub R] [Neg R] [OfNat R 0]
    (a b c d e f g h i j k l m n o : R) :=
  det5 (-a) 0 f h i
       (-b) (-f) 0 k l
       (-c) (-g) (-j) m n
       (-d) (-h) (-k) 0 o
       (-e) (-i) (-l) (-o) 0

theorem minor14Factor (a b c d e f g h i j k l m n o : Int) :
    minor14 a b c d e f g h i j k l m n o =
    -(pf4 f h i k l o * pf6 a b c d e f g h i j k l m n o) :=
  Expr.identity (env [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o])
    (minor14 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))
    (-(pf4 (var 5) (var 7) (var 8) (var 10) (var 11) (var 14) *
      pf6 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))) (by decide +kernel)

def minor15 {R : Type} [Add R] [Mul R] [Sub R] [Neg R] [OfNat R 0]
    (a b c d e f g h i j k l m n o : R) :=
  det5 (-a) 0 f g i
       (-b) (-f) 0 j l
       (-c) (-g) (-j) 0 n
       (-d) (-h) (-k) (-m) o
       (-e) (-i) (-l) (-n) 0

theorem minor15Factor (a b c d e f g h i j k l m n o : Int) :
    minor15 a b c d e f g h i j k l m n o =
    -(pf4 f g i j l n * pf6 a b c d e f g h i j k l m n o) :=
  Expr.identity (env [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o])
    (minor15 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))
    (-(pf4 (var 5) (var 6) (var 8) (var 9) (var 11) (var 13) *
      pf6 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))) (by decide +kernel)

def minor16 {R : Type} [Add R] [Mul R] [Sub R] [Neg R] [OfNat R 0]
    (a b c d e f g h i j k l m n o : R) :=
  det5 (-a) 0 f g h
       (-b) (-f) 0 j k
       (-c) (-g) (-j) 0 m
       (-d) (-h) (-k) (-m) 0
       (-e) (-i) (-l) (-n) (-o)

theorem minor16Factor (a b c d e f g h i j k l m n o : Int) :
    minor16 a b c d e f g h i j k l m n o =
    -(pf4 f g h j k m * pf6 a b c d e f g h i j k l m n o) :=
  Expr.identity (env [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o])
    (minor16 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))
    (-(pf4 (var 5) (var 6) (var 7) (var 9) (var 10) (var 12) *
      pf6 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))) (by decide +kernel)

theorem subMul (x y z : Int) : (x-y)*z = x*z-y*z := by
  change (x + -y)*z = x*z + -(y*z)
  rw [addMul, negMul]

theorem subNeg (x y : Int) : x - -y = x+y := by
  change x + - -y = x+y
  rw [negNeg]

theorem pfSquare6 (a b c d e f g h i j k l m n o : Int) :
    skewDet6 a b c d e f g h i j k l m n o = (pf6 a b c d e f g h i j k l m n o)^2 := by
  let P := pf6 a b c d e f g h i j k l m n o
  change 0 * det5 0 f g h i (-f) 0 j k l (-g) (-j) 0 m n (-h) (-k) (-m) 0 o
    (-i) (-l) (-n) (-o) 0 - a * minor12 a b c d e f g h i j k l m n o +
    b * minor13 a b c d e f g h i j k l m n o - c * minor14 a b c d e f g h i j k l m n o +
    d * minor15 a b c d e f g h i j k l m n o - e * minor16 a b c d e f g h i j k l m n o = P^2
  rw [zeroMul, minor12Factor, minor13Factor, minor14Factor, minor15Factor, minor16Factor,
      mulNeg, mulNeg, mulNeg, mulNeg, mulNeg, subNeg, subNeg, subNeg, zeroAdd, square]

  rw [← mulAssoc a, ← mulAssoc b, ← mulAssoc c, ← mulAssoc d, ← mulAssoc e]
  change _ = (a*pf4 j k l m n o - b*pf4 g h i m n o + c*pf4 f h i k l o -
    d*pf4 f g i j l n + e*pf4 f g h j k m)*P
  rw [addMul _ _ P, subMul, addMul _ _ P, subMul]
  rfl
end Kuo

namespace Kuo
abbrev Sign (x : Int) := x = 1 ∨ x = -1
abbrev Twice (x : Int) := x = 0 ∨ x = 2 ∨ x = -2
abbrev Four (x : Int) := x = 0 ∨ x = 4 ∨ x = -4

theorem signMul {x y : Int} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  cases hx <;> cases hy <;> subst x <;> subst y <;> decide

theorem signSub {x y : Int} (hx : Sign x) (hy : Sign y) : Twice (x-y) := by
  cases hx <;> cases hy <;> subst x <;> subst y <;> decide

theorem minorEven {a b c d : Int} (ha : Sign a) (hb : Sign b) (hc : Sign c) (hd : Sign d) :
    Twice (det2 a b c d) :=
  signSub (signMul ha hd) (signMul hb hc)

theorem twiceCases {x : Int} {P : Int → Prop} (h : Twice x)
    (a : P 0) (b : P 2) (c : P (-2)) : P x :=
  h.elim (fun e => e.symm ▸ a) fun t => t.elim (fun e => e.symm ▸ b) (fun e => e.symm ▸ c)

theorem fourCases {x : Int} {P : Int → Prop} (h : Four x)
    (a : P 0) (b : P 4) (c : P (-4)) : P x :=
  h.elim (fun e => e.symm ▸ a) fun t => t.elim (fun e => e.symm ▸ b) (fun e => e.symm ▸ c)

theorem minorProduct {x y : Int} (hx : Twice x) (hy : Twice y) : Four (x*y) := by
  apply twiceCases (P := fun t => Four (t*y)) hx
  all_goals apply twiceCases (P := fun t => Four (_*t)) hy <;> decide

theorem signedMinor {x y : Int} (hx : Sign x) (hy : Twice y) : Twice (x*y) := by
  cases hx <;> subst x
  all_goals apply twiceCases (P := fun t => Twice (_*t)) hy <;> decide

theorem divisible {x : Int} (hx : Four x) : 4 ∣ x :=
  fourCases (P := fun t => 4 ∣ t) hx ⟨0,rfl⟩ ⟨1,rfl⟩ ⟨-1,rfl⟩

theorem divisibleSub {x y : Int} (hx : 4 ∣ x) (hy : 4 ∣ y) : 4 ∣ x-y := by
  cases hx with
  | intro a ha =>
    cases hy with
    | intro b hb =>
      refine ⟨a-b, ?_⟩
      rw [ha, hb]
      change 4*a + -(4*b) = 4*(a + -b)
      rw [mulAdd, mulNeg]

theorem undoSign {x s : Int} (hs : Sign s) : x*s*s = x := by
  rw [mulAssoc, show s*s = 1 by cases hs <;> subst s <;> rfl, mulOne]

theorem divisibleSigned {x s : Int} (hs : Sign s) (h : 4 ∣ x*s) : 4 ∣ x := by
  cases h with
  | intro q h =>
    exact ⟨q*s, by rw [← mulAssoc, ← h, undoSign hs]⟩

/-- Laplace expansion is a signed sum of three even cofactors of size at most two. -/
theorem laplaceRange {x y z : Int} (hx : Twice x) (hy : Twice y) (hz : Twice z) :
    x-y+z ≠ 8 ∧ x-y+z ≠ -8 := by
  apply twiceCases (P := fun t => t-y+z ≠ 8 ∧ t-y+z ≠ -8) hx
  all_goals
    apply twiceCases (P := fun t => _-t+z ≠ 8 ∧ _-t+z ≠ -8) hy
  all_goals
    apply twiceCases (P := fun t => _+t ≠ 8 ∧ _+t ≠ -8) hz <;> decide

theorem condenseRange {x y : Int} (hx : Four x) (hy : Four y) :
    x-y ≠ 8 ∧ x-y ≠ -8 → Four (x-y) := by
  apply fourCases (P := fun t => t-y ≠ 8 ∧ t-y ≠ -8 → Four (t-y)) hx
  all_goals
    apply fourCases (P := fun t => _-t ≠ 8 ∧ _-t ≠ -8 → Four (_-t)) hy <;> decide

theorem signedRange {x s : Int} (hs : Sign s) (h : x ≠ 8 ∧ x ≠ -8) :
    x*s ≠ 8 ∧ x*s ≠ -8 := by
  cases hs <;> subst s
  case inl => rw [mulOne]; exact h
  case inr =>
    rw [mulNeg, mulOne]
    exact ⟨fun e => h.2 ((negNeg x).symm.trans (congrArg Neg.neg e)),
           fun e => h.1 ((negNeg x).symm.trans (congrArg Neg.neg e))⟩

theorem signedFour {x s : Int} (hs : Sign s) (hx : Four x) : Four (x*s) := by
  cases hs <;> subst s
  all_goals apply fourCases (P := fun t => Four (t*_)) hx <;> decide

/-- In black-then-white order the graph has skew block matrix [0 A; -Aᵀ 0]. -/
theorem blockPfaffian (a b c d e f g h i : Int) :
    pf6 0 0 a b c 0 d e f g h i 0 0 0 = -det3 a b c d e f g h i :=
  Expr.identity (env [a,b,c,d,e,f,g,h,i])
    (pf6 0 0 (Expr.var 0) (Expr.var 1) (Expr.var 2) 0 (Expr.var 3) (Expr.var 4) (Expr.var 5) (Expr.var 6) (Expr.var 7) (Expr.var 8) 0 0 0)
    (-(det3 (Expr.var 0) (Expr.var 1) (Expr.var 2) (Expr.var 3) (Expr.var 4) (Expr.var 5) (Expr.var 6) (Expr.var 7) (Expr.var 8)))
    (by decide +kernel)

section
variable {a b c d e f g h i : Int}
variable (ha : Sign a) (hb : Sign b) (hc : Sign c) (hd : Sign d) (he : Sign e)
         (hf : Sign f) (hg : Sign g) (hh : Sign h) (hi : Sign i)
include ha hb hc hd he hf hg hh hi

theorem k33Divisible : 4 ∣ det3 a b c d e f g h i := by
  apply divisibleSigned he
  rw [dodgson3]
  exact divisibleSub
    (divisible (minorProduct (minorEven ha hb hd he) (minorEven he hf hh hi)))
    (divisible (minorProduct (minorEven hb hc he hf) (minorEven hd he hg hh)))

theorem k33Values : Four (det3 a b c d e f g h i) := by
  have bound := laplaceRange (signedMinor ha (minorEven he hf hh hi))
    (signedMinor hb (minorEven hd hf hg hi)) (signedMinor hc (minorEven hd he hg hh))
  have tight := signedRange he bound
  change det3 a b c d e f g h i * e ≠ 8 ∧ det3 a b c d e f g h i * e ≠ -8 at tight
  rw [dodgson3] at tight
  have result := condenseRange
    (minorProduct (minorEven ha hb hd he) (minorEven he hf hh hi))
    (minorProduct (minorEven hb hc he hf) (minorEven hd he hg hh)) tight
  rw [← dodgson3] at result
  have out := signedFour he result
  rw [undoSign he] at out
  exact out

theorem k33Bound : -4 ≤ det3 a b c d e f g h i ∧ det3 a b c d e f g h i ≤ 4 := by
  apply fourCases (P := fun x => -4 ≤ x ∧ x ≤ 4) (k33Values ha hb hc hd he hf hg hh hi)
  all_goals decide

def perm3 (a b c d e f g h i : Int) := a*(e*i+f*h) + b*(d*i+f*g) + c*(d*h+e*g)

theorem k33Obstruction :
    det3 a b c d e f g h i ≠ 6 ∧ det3 a b c d e f g h i ≠ -6 ∧
    (det3 a b c d e f g h i).natAbs ≠ (perm3 1 1 1 1 1 1 1 1 1).natAbs := by
  apply fourCases (P := fun x => x ≠ 6 ∧ x ≠ -6 ∧
    x.natAbs ≠ (perm3 1 1 1 1 1 1 1 1 1).natAbs) (k33Values ha hb hc hd he hf hg hh hi)
  all_goals decide

theorem nonPfaffian :
    (pf6 0 0 a b c 0 d e f g h i 0 0 0).natAbs ≠ (perm3 1 1 1 1 1 1 1 1 1).natAbs := by
  rw [blockPfaffian]
  apply fourCases (P := fun x => (-x).natAbs ≠ (perm3 1 1 1 1 1 1 1 1 1).natAbs)
    (k33Values ha hb hc hd he hf hg hh hi)
  all_goals decide
end
end Kuo

namespace Kuo
def both (f : Int → Nat) := f 1 + f (-1)

/-- Nine independent binary choices, with one leaf per signing. -/
def census (want : Int) : Nat :=
  both fun a => both fun b => both fun c =>
  both fun d => both fun e => both fun f =>
  both fun g => both fun h => both fun i =>
    if det3 a b c d e f g h i = want then 1 else 0

theorem distribution : census 0 = 320 ∧ census 4 = 96 ∧ census (-4) = 96 ∧
    census 0 + census 4 + census (-4) = 2^9 := by decide +kernel

inductive Slot where
  | first | second | third
  deriving DecidableEq
open Slot

/-- Rotate rows and columns independently so the missing entry comes first. -/
def rotate (origin : Slot) (a b c : Int) : Slot → Int :=
  match origin with
  | first => fun i => match i with | first => a | second => b | third => c
  | second => fun i => match i with | first => c | second => a | third => b
  | third => fun i => match i with | first => b | second => c | third => a

def witness (r c i j : Slot) : Int :=
  rotate r (rotate c 0 1 1 j) (rotate c 1 1 (-1) j) (rotate c (-1) 1 (-1) j) i

theorem support (r c i j : Slot) :
    (witness r c i j = 0 ↔ i = r ∧ j = c) ∧
    (witness r c i j = 0 ∨ Sign (witness r c i j)) := by
  cases r <;> cases c <;> cases i <;> cases j <;> decide

def entries (op : Int → Int → Int → Int → Int → Int → Int → Int → Int → Int)
    (s : Slot → Slot → Int) :=
  op (s first first) (s first second) (s first third)
     (s second first) (s second second) (s second third)
     (s third first) (s third second) (s third third)

theorem deleteEdge (r c : Slot) :
    entries det3 (witness r c) = 4 ∧
    entries perm3 (fun i j => (↑(witness r c i j).natAbs : Int)) = 4 := by
  cases r <;> cases c <;> decide
end Kuo

namespace Kuo

/-- Sign contribution of the shift after adjacent transpositions. -/
def shift : Nat → Int → Int
  | 0, y => y
  | n+1, y => -shift n y

theorem shiftPair (n : Nat) (y : Int) : shift (n+2) y = shift n y :=
  negNeg (shift n y)

theorem shiftEven (k : Nat) (y : Int) : shift (2*k) y = y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, shiftPair, ih]

theorem shiftOdd (k : Nat) (y : Int) : shift (2*k+1) y = -y :=
  congrArg Neg.neg (shiftEven k y)

-- Track the remainder in the defining recursion for natural modulus.
theorem modTwoFuel (fuel n : Nat) (h : n < fuel) :
    shift (Nat.modCore.go 2 (by decide) fuel n h) 1 = shift n 1 := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have e := Nat.div_rec_fuel_lemma (show 0 < 2 by decide) (Nat.le_add_left 2 n) h
        exact (ih ((n+2)-2) e).trans (shiftPair n 1).symm

theorem shiftPower (n : Nat) : shift n 1 = (-1 : Int)^n := by
  have h : shift (n%2) 1 = shift n 1 := by
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change shift (Nat.modCore (n+2) 2) 1 = _
        unfold Nat.modCore
        exact modTwoFuel _ _ (Nat.lt_succ_self (n+2))
  have p : (1 : Nat)^n = 1 := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.pow_succ, Nat.mul_one, ih]
  have b : n%2 < 2 := by
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        change Nat.modCore (n+2) 2 < 2
        unfold Nat.modCore
        exact Nat.modCoreGo_lt (show 0 < 2 by decide) _ (Nat.lt_succ_self (n+2))
  change shift n 1 = if n%2 = 0 then Int.ofNat (1^n) else -Int.ofNat (1^n)
  rw [← h, p]
  cases e : n%2 with
  | zero => rfl
  | succ m =>
    rw [e] at b
    cases m with
    | zero => rfl
    | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 m) b)

/-- Row i chooses i (false) or i+1 (true), modulo m. Column i must
receive exactly one of the preceding shift and the current diagonal. -/
def covers (prev next : Bool) : Bool :=
  (prev && next) || (!prev && !next)

/-- Sum over both choices at every row after the first, including the
closing column. A shifted row after the first contributes one transposition.
The two possible products of edge weights are carried at the leaves. -/
def walks (signed first : Bool) (x y : Int) : Nat → Bool → Int
  | 0, prev => if covers prev first then (if first then y else x) else 0
  | n+1, prev =>
    (if covers prev false then walks signed first x y n false else 0) +
    (if covers prev true then
      (if signed then -walks signed first x y n true else walks signed first x y n true)
     else 0)

theorem diagonalWalk (signed : Bool) (n : Nat) (x y : Int) :
    walks signed false x y n false = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (addZero _).trans ih

theorem shiftedWalk (n : Nat) (x y : Int) : walks false true x y n true = y := by
  induction n with
  | zero => rfl
  | succ n ih => exact (zeroAdd _).trans ih

theorem signedWalk (n : Nat) (x y : Int) : walks true true x y n true = shift n y := by
  induction n with
  | zero => rfl
  | succ n ih => exact (zeroAdd _).trans (congrArg Neg.neg ih)

def cycleSum (signed : Bool) (m : Nat) (x y : Int) :=
  walks signed false x y (m-1) false + walks signed true x y (m-1) true

def cycleDet := cycleSum true
def cyclePerm := cycleSum false

theorem twoProducts (m : Nat) (x y : Int) : cyclePerm m x y = x+y := by
  unfold cyclePerm cycleSum
  rw [diagonalWalk, shiftedWalk]

theorem signedProducts (m : Nat) (x y : Int) : cycleDet m x y = x + shift (m-1) y := by
  unfold cycleDet cycleSum
  rw [diagonalWalk, signedWalk]

theorem uniformCycle (m : Nat) :
    cycleDet m 1 1 = 1 + (-1 : Int)^(m-1) ∧ cyclePerm m 1 1 = 2 := by
  rw [signedProducts, shiftPower, twoProducts]
  exact ⟨rfl,rfl⟩

theorem evenHalf (k : Nat) (x y : Int) : cycleDet (2*k+2) x y = x-y :=
  (signedProducts _ x y).trans (congrArg (fun z => x+z) (shiftOdd k y))

theorem oddHalf (k : Nat) (x y : Int) : cycleDet (2*k+3) x y = x+y :=
  (signedProducts _ x y).trans
    (congrArg (fun z => x+z) ((shiftPair (2*k) y).trans (shiftEven k y)))

theorem needsOdd (k : Nat) {x y : Int} (hx : Sign x) (hy : Sign y) :
    (cycleDet (2*k+2) x y).natAbs = 2 ↔ x*y = -1 := by
  rw [evenHalf]
  cases hx <;> cases hy <;> subst x <;> subst y <;> decide

theorem needsEven (k : Nat) {x y : Int} (hx : Sign x) (hy : Sign y) :
    (cycleDet (2*k+3) x y).natAbs = 2 ↔ x*y = 1 := by
  rw [oddHalf]
  cases hx <;> cases hy <;> subst x <;> subst y <;> decide

theorem cycleFour (a b c d : Int) :
    det2 a b c d = cycleDet 2 (a*d) (b*c) ∧
    a*d+b*c = cyclePerm 2 (a*d) (b*c) := by
  rw [twoProducts, show 2 = 2*0+2 from rfl, evenHalf]
  exact ⟨rfl,rfl⟩

theorem cycleSix (a b c d e f : Int) :
    det3 a b 0 0 c d e 0 f = cycleDet 3 (a*(c*f)) (b*(d*e)) ∧
    perm3 a b 0 0 c d e 0 f = cyclePerm 3 (a*(c*f)) (b*(d*e)) := by
  rw [twoProducts, show 3 = 2*0+3 from rfl, oddHalf]
  unfold det3 det2 perm3
  rw [mulZero, zeroMul, zeroMul, zeroMul, addZero, addZero, zeroAdd, addZero]
  change a*(c*f + 0) - b*(0 + -(d*e)) = _ ∧ _
  rw [addZero, zeroAdd, mulNeg, subNeg]
  exact ⟨rfl,rfl⟩

theorem smallCycles :
    det2 (1 : Int) 1 1 1 = 0 ∧ cyclePerm 2 1 1 = 2 ∧
    det3 (1 : Int) 1 0 0 1 1 1 0 1 = 2 ∧ perm3 1 1 0 0 1 1 1 0 1 = 2 := by decide
end Kuo

#print axioms Kuo.diffStep
#print axioms Kuo.diffShift
#print axioms Kuo.diffZero
#print axioms Kuo.zeroDiff
#print axioms Kuo.addComm
#print axioms Kuo.addZero
#print axioms Kuo.zeroAdd
#print axioms Kuo.negNeg
#print axioms Kuo.diffNeg
#print axioms Kuo.addDiff
#print axioms Kuo.negAddDiff
#print axioms Kuo.parts
#print axioms Kuo.moveDiff
#print axioms Kuo.addAssoc
#print axioms Kuo.addSwap
#print axioms Kuo.negCancel
#print axioms Kuo.inverse
#print axioms Kuo.negSum
#print axioms Kuo.mulComm
#print axioms Kuo.mulZero
#print axioms Kuo.zeroMul
#print axioms Kuo.mulOne
#print axioms Kuo.oneMul
#print axioms Kuo.scaleDiff
#print axioms Kuo.negScale
#print axioms Kuo.diffAdd
#print axioms Kuo.scaleAdd
#print axioms Kuo.mulAdd
#print axioms Kuo.addMul
#print axioms Kuo.negMul
#print axioms Kuo.mulNeg
#print axioms Kuo.mulAssoc
#print axioms Kuo.mulSwap
#print axioms Kuo.square
#print axioms Kuo.productInsert
#print axioms Kuo.productJoin
#print axioms Kuo.Terms.valPlus
#print axioms Kuo.Terms.valScale
#print axioms Kuo.Terms.valTimes
#print axioms Kuo.Tree.valSingle
#print axioms Kuo.Tree.valAddTerm
#print axioms Kuo.Tree.valCollect
#print axioms Kuo.Tree.valZero
#print axioms Kuo.Expr.valExpand
#print axioms Kuo.Expr.identity
#print axioms Kuo.dodgson3
#print axioms Kuo.dodgson4
#print axioms Kuo.pfSquare4
#print axioms Kuo.plucker6
#print axioms Kuo.minor12Factor
#print axioms Kuo.minor13Factor
#print axioms Kuo.minor14Factor
#print axioms Kuo.minor15Factor
#print axioms Kuo.minor16Factor
#print axioms Kuo.subMul
#print axioms Kuo.subNeg
#print axioms Kuo.pfSquare6
#print axioms Kuo.signMul
#print axioms Kuo.signSub
#print axioms Kuo.minorEven
#print axioms Kuo.twiceCases
#print axioms Kuo.fourCases
#print axioms Kuo.minorProduct
#print axioms Kuo.signedMinor
#print axioms Kuo.divisible
#print axioms Kuo.divisibleSub
#print axioms Kuo.undoSign
#print axioms Kuo.divisibleSigned
#print axioms Kuo.laplaceRange
#print axioms Kuo.condenseRange
#print axioms Kuo.signedRange
#print axioms Kuo.signedFour
#print axioms Kuo.k33Divisible
#print axioms Kuo.k33Values
#print axioms Kuo.k33Bound
#print axioms Kuo.k33Obstruction
#print axioms Kuo.distribution
#print axioms Kuo.support
#print axioms Kuo.deleteEdge
#print axioms Kuo.shiftPair
#print axioms Kuo.shiftEven
#print axioms Kuo.shiftOdd
#print axioms Kuo.modTwoFuel
#print axioms Kuo.shiftPower
#print axioms Kuo.uniformCycle
#print axioms Kuo.evenHalf
#print axioms Kuo.oddHalf
#print axioms Kuo.needsOdd
#print axioms Kuo.needsEven
#print axioms Kuo.cycleFour
#print axioms Kuo.cycleSix
#print axioms Kuo.smallCycles
#print axioms Kuo.blockPfaffian
#print axioms Kuo.nonPfaffian
#print axioms Kuo.diagonalWalk
#print axioms Kuo.shiftedWalk
#print axioms Kuo.signedWalk
#print axioms Kuo.twoProducts
#print axioms Kuo.signedProducts
