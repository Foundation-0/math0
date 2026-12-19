prelude
import Init.Data.Int.Basic
import Init.Data.List.Notation

/-! Derive the ring laws from differences of naturals. Importing the general
integer lemmas would bring in dependencies on propositional extensionality. -/
-- Integer arithmetic adapted from the sibling Kuo study.
namespace Z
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
end Z

namespace Cert

/- A commutative ring with its canonical integer map. Only the laws
used by the polynomial checker and the cancellation arguments are listed. -/
class Laws (R : Type) [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] where
  addZero : ∀ x : R, x+0 = x
  zeroAdd : ∀ x : R, 0+x = x
  addAssoc : ∀ x y z : R, x+y+z = x+(y+z)
  addSwap : ∀ x y z : R, x+(y+z) = y+(x+z)
  inverse : ∀ x y : R, x+y = 0 → x = -y
  negNeg : ∀ x : R, - -x = x
  mulZero : ∀ x : R, x*0 = 0
  zeroMul : ∀ x : R, 0*x = 0
  mulOne : ∀ x : R, x*1 = x
  oneMul : ∀ x : R, 1*x = x
  mulAssoc : ∀ x y z : R, x*y*z = x*(y*z)
  mulSwap : ∀ x y z : R, x*(y*z) = y*(x*z)
  mulComm : ∀ x y : R, x*y = y*x
  mulAdd : ∀ x y z : R, x*(y+z) = x*y+x*z
  addMul : ∀ x y z : R, (x+y)*z = x*z+y*z
  negMul : ∀ x y : R, (-x)*y = -(x*y)
  negCancel : ∀ x : R, -x+x = 0
  lift : Int → R
  liftZero : lift 0 = 0
  liftOne : lift 1 = 1
  liftNegOne : lift (-1) = -1
  liftAdd : ∀ a b, lift (a+b) = lift a + lift b
  liftMul : ∀ a b, lift (a*b) = lift a * lift b

instance : Laws Int :=
  ⟨Z.addZero, Z.zeroAdd, Z.addAssoc, Z.addSwap, Z.inverse, Z.negNeg,
   Z.mulZero, Z.zeroMul, Z.mulOne, Z.oneMul, Z.mulAssoc, Z.mulSwap,
   Z.mulComm, Z.mulAdd, Z.addMul, Z.negMul, Z.negCancel, id,
   rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

open Laws
variable {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
/-! A small polynomial identity checker. Expand into a list of terms, sort the
variables in each monomial, then accumulate coefficients in a prefix tree.
Correctness needs no ordering invariant. Even a badly ordered tree that passes
the final zero test denotes zero. -/
abbrev Env (R : Type) := Nat → R
abbrev Mon := List Nat

def product (v : Env R) : Mon → R
  | .nil => 1
  | i::m => v i * product v m

def insertVar (i : Nat) : Mon → Mon
  | .nil => (i :: .nil)
  | j::m => match Nat.ble i j with
    | true => i::j::m
    | false => j::insertVar i m

theorem productInsert (v : Env R) (i : Nat) (m : Mon) :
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

theorem productJoin (v : Env R) (m n : Mon) :
    product v (joinMon m n) = product v m * product v n := by
  induction m with
  | nil => exact (oneMul _).symm
  | cons i m ih =>
    rw [joinMon, productInsert, ih, product, mulAssoc]

inductive Terms where
  | nil
  | term : Int → Mon → Terms → Terms

namespace Terms
def val (v : Env R) : Terms → R
  | nil => 0
  | term c m p => lift c * product v m + val v p

def plus : Terms → Terms → Terms
  | nil, q => q
  | term c m p, q => term c m (plus p q)

def scale (a : Int) (m : Mon) : Terms → Terms
  | nil => nil
  | term c n p => term (a*c) (joinMon m n) (scale a m p)

def times : Terms → Terms → Terms
  | nil, _ => nil
  | term c m p, q => plus (scale c m q) (times p q)

theorem valPlus (v : Env R) (p q : Terms) : val v (plus p q) = val v p + val v q := by
  induction p with
  | nil => exact (zeroAdd _).symm
  | term c m p ih => rw [plus, val, ih, val, addAssoc]

theorem valScale (v : Env R) (a : Int) (m : Mon) (p : Terms) :
    val v (scale a m p) = lift a * product v m * val v p := by
  induction p with
  | nil => exact (mulZero _).symm
  | term c n p ih =>
    rw [scale, val, ih, productJoin, liftMul, val, mulAdd, mulAssoc (lift a), mulAssoc (lift a), mulSwap (lift c), mulAssoc (lift a)]

theorem valTimes (v : Env R) (p q : Terms) : val v (times p q) = val v p * val v q := by
  induction p with
  | nil => exact (zeroMul _).symm
  | term c m p ih => rw [times, valPlus, valScale, ih, val, addMul]
end Terms

inductive Tree where
  | leaf : Int → Tree
  | fork : Nat → Tree → Tree → Tree

namespace Tree
def val (v : Env R) : Tree → R
  | leaf c => lift c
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

theorem valSingle (v : Env R) (a : Int) (m : Mon) :
    val v (single a m) = lift a * product v m := by
  induction m with
  | nil => exact (mulOne (lift a)).symm
  | cons i m ih =>
    change v i * val v (single a m) + lift 0 = lift a * (v i * product v m)
    rw [liftZero, addZero, ih, mulSwap]

theorem valAddTerm (v : Env R) (a : Int) (t : Tree) (m : Mon) :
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
          change val v (fork j p (addTerm a q (i::m))) = _
          rw [val, hq, val, addSwap]

theorem valCollect (v : Env R) (p : Terms) : val v (collect p) = p.val v := by
  induction p with
  | nil => exact liftZero
  | term c m p ih => rw [collect, valAddTerm, ih]; rfl

theorem valZero (v : Env R) (t : Tree) (h : zero t = true) : val v t = 0 := by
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
def eval (v : Env R) : Expr → R
  | var i => v i
  | zero => 0
  | one => 1
  | plus p q => eval v p + eval v q
  | neg p => -eval v p
  | times p q => eval v p * eval v q

def expand : Expr → Terms
  | var i => .term 1 (i :: .nil) .nil
  | one => .term 1 .nil .nil
  | zero => .nil
  | plus p q => .plus (expand p) (expand q)
  | neg p => .scale (-1) .nil (expand p)
  | times p q => .times (expand p) (expand q)

theorem valExpand (v : Env R) (e : Expr) : (expand e).val v = eval v e := by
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

theorem identity (v : Env R) (p q : Expr)
    (h : (Tree.collect (expand (p-q))).zero = true) : eval v p = eval v q := by
  have e := Tree.valZero v _ h
  rw [Tree.valCollect, valExpand] at e
  exact (inverse (eval v p) (-eval v q) e).trans (negNeg _)
end Expr

def env : List R → Env R
  | .nil, _ => 0
  | x::_, 0 => x
  | _::xs, n+1 => env xs n

open Expr (var)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/- Dimension is indexed by t = n - 2. Powers use the multiplication
recurrence, including for negative bases. -/
def power (q : Int) : Nat → Int
  | 0 => 1
  | t+1 => q * power q t

def geo (q : Int) : Nat → Int
  | 0 => 0
  | t+1 => 1 + q * geo q t

theorem powerNat (q t : Nat) : power q t = ↑(q^t) := by
  induction t with
  | zero => rw [Nat.pow_zero]; rfl
  | succ t ih => rw [power, ih, Nat.pow_succ, Nat.mul_comm]; rfl

theorem geoOne (q : Int) : geo q 1 = 1 := by
  change 1 + q * 0 = 1
  rw [mulZero, addZero]

theorem geoStep (q : Int) (t : Nat) : geo q (t+1) = power q t + geo q t := by
  induction t with
  | zero => rw [geoOne, geo, power, addZero]
  | succ t ih =>
    rw [geo, ih, mulAdd, ← addSwap, power, ← geo, ih]

theorem clearStep (q g : Int) :
    (q-1)*(1+q*g) = q*(1+(q-1)*g)-1 :=
  Expr.identity (env [q,g])
    (((var 0)-1)*(1+(var 0)*(var 1)))
    ((var 0)*(1+((var 0)-1)*(var 1))-1) (by decide +kernel)

theorem geoCleared (q : Int) (t : Nat) : (q-1)*geo q t = power q t - 1 := by
  induction t with
  | zero => rw [geo, mulZero, power]; rfl
  | succ t ih =>
    rw [geo, clearStep, ih, power]
    change q*(1+(power q t + -1))-1 = _
    rw [addSwap, Z.addComm 1, negCancel, addZero]

theorem designStep (q l : Int) :
    (1+q*l)*(1+q*l) = (1+q*l-l)+l*(1+q*(1+q*l)) :=
  Expr.identity (env [q,l])
    ((1+(var 0)*(var 1))*(1+(var 0)*(var 1)))
    ((1+(var 0)*(var 1)-(var 1))+(var 1)*(1+(var 0)*(1+(var 0)*(var 1)))) (by decide +kernel)
theorem cancelTail (a b : Int) :
    a+b-b = a :=
  Expr.identity (env [a,b])
    ((var 0)+(var 1)-(var 1))
    ((var 0)) (by decide +kernel)
theorem cancelHead (a b : Int) :
    a+b-a = b :=
  Expr.identity (env [a,b])
    ((var 0)+(var 1)-(var 0))
    ((var 1)) (by decide +kernel)

theorem design (q : Int) (t : Nat) :
    geo q (t+1)*geo q (t+1) = power q t + geo q t * geo q (t+2) := by
  have h : geo q (t+1)-geo q t = power q t := by rw [geoStep, cancelTail]
  rw [← h]
  exact designStep q (geo q t)

theorem gap (q : Int) (t : Nat) :
    geo q (t+1)^2 - power q t = geo q t * geo q (t+2) := by
  rw [Z.square, design, cancelHead]

theorem planeGap (q : Int) :
    (q+1)*(q+1)-q = q*q+q+1 :=
  Expr.identity (env [q])
    (((var 0)+1)*((var 0)+1)-(var 0))
    ((var 0)*(var 0)+(var 0)+1) (by decide +kernel)
theorem spaceGap (q : Int) :
    (q*q+q+1)*(q*q+q+1)-q*q = (q+1)*(q*q*q+q*q+q+1) :=
  Expr.identity (env [q])
    (((var 0)*(var 0)+(var 0)+1)*((var 0)*(var 0)+(var 0)+1)-(var 0)*(var 0))
    (((var 0)+1)*((var 0)*(var 0)*(var 0)+(var 0)*(var 0)+(var 0)+1)) (by decide +kernel)
theorem fourGap (q : Int) :
    (q*q*q+q*q+q+1)*(q*q*q+q*q+q+1)-q*q*q = (q*q+q+1)*(q*q*q*q+q*q*q+q*q+q+1) :=
  Expr.identity (env [q])
    (((var 0)*(var 0)*(var 0)+(var 0)*(var 0)+(var 0)+1)*((var 0)*(var 0)*(var 0)+(var 0)*(var 0)+(var 0)+1)-(var 0)*(var 0)*(var 0))
    (((var 0)*(var 0)+(var 0)+1)*((var 0)*(var 0)*(var 0)*(var 0)+(var 0)*(var 0)*(var 0)+(var 0)*(var 0)+(var 0)+1)) (by decide +kernel)
theorem planeEdges (q : Int) :
    (q+1)*(q*q+q+1) = q*q*q+(1+1)*q*q+(1+1)*q+1 :=
  Expr.identity (env [q])
    (((var 0)+1)*((var 0)*(var 0)+(var 0)+1))
    ((var 0)*(var 0)*(var 0)+(1+1)*(var 0)*(var 0)+(1+1)*(var 0)+1) (by decide +kernel)
theorem incidencePolynomial (q : Int) :
    q*q*q*q*q*q+q*q*q = q*q*q*(q*q*q+1) :=
  Expr.identity (env [q])
    ((var 0)*(var 0)*(var 0)*(var 0)*(var 0)*(var 0)+(var 0)*(var 0)*(var 0))
    ((var 0)*(var 0)*(var 0)*((var 0)*(var 0)*(var 0)+1)) (by decide +kernel)

theorem nnAdd {x y : Int} (a : Int.NonNeg x) (b : Int.NonNeg y) : Int.NonNeg (x+y) := by
  cases a with | mk i => cases b with | mk j => exact .mk (i+j)

theorem nnMul {x y : Int} (a : Int.NonNeg x) (b : Int.NonNeg y) : Int.NonNeg (x*y) := by
  cases a with | mk i => cases b with | mk j => exact .mk (i*j)

theorem nnSquare (x : Int) : Int.NonNeg (x*x) := by
  cases x with
  | ofNat n => exact .mk (n*n)
  | negSucc n => exact .mk ((n+1)*(n+1))

theorem nnCancel (n : Nat) (x : Int) (h : Int.NonNeg ((↑(n+1) : Int)*x)) :
    Int.NonNeg x := by
  cases x with
  | ofNat i => exact .mk i
  | negSucc i =>
    change Int.NonNeg (Int.negOfNat ((n+1)*(i+1))) at h
    rw [Nat.mul_succ] at h
    cases h

theorem geoNonneg (q : Int) (h : Int.NonNeg q) (n : Nat) : Int.NonNeg (geo q n) := by
  induction n with
  | zero => exact .mk 0
  | succ n ih => exact nnAdd (.mk 1) (nnMul h ih)

theorem nnForm {x : Int} (h : Int.NonNeg x) : Exists (fun m : Nat => x = ↑m) := by
  cases h with | mk i => exact ⟨i,rfl⟩

theorem geoPositive (q : Int) (h : Int.NonNeg q) (n : Nat) :
    Exists (fun m : Nat => geo q (n+1) = ↑(m+1)) := by
  rw [geo, Z.addComm]
  cases nnForm (nnMul h (geoNonneg q h n)) with
  | intro i hi => rw [hi]; exact ⟨i,rfl⟩

theorem gapPositive (q : Int) (h : 1 ≤ q) (t : Nat) :
    0 < geo q (t+2)^2 - power q (t+1) := by
  have hn : Int.NonNeg q := by
    have e : Int.NonNeg (q-1) := h
    have f := nnAdd e (.mk 1)
    change Int.NonNeg (q + -1 + 1) at f
    rw [addAssoc, negCancel, addZero] at f
    exact f
  rw [gap]
  cases geoPositive q hn t with | intro a ha =>
    cases geoPositive q hn (t+2) with | intro b hb =>
      rw [ha,hb]
      change Int.NonNeg (Int.ofNat ((a+1)*(b+1)) - 1)
      rw [Nat.mul_succ]
      change Int.NonNeg ((↑((a+1)*b+a) : Int)+1-1)
      rw [cancelTail]
      exact .mk _


/- Finite sums use the first n entries. No equality of functions is needed. -/
abbrev Vec := Nat → Int
abbrev Matrix := Nat → Nat → Int

def total : Nat → Vec → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

def dot (n : Nat) (x y : Vec) := total n (fun i => x i * y i)
def act (n : Nat) (N : Matrix) (x : Vec) : Vec := fun i => dot n (N i) x
def adj (N : Matrix) : Matrix := fun i j => N j i

theorem sumEq (n : Nat) (f g : Vec) (h : ∀ i, f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih, h]

theorem sumConst (n : Nat) (a : Int) : total n (fun _ => a) = n*a := by
  induction n with
  | zero => exact (zeroMul _).symm
  | succ n ih =>
    rw [total, ih]
    change _ = ((n : Int)+1)*a
    rw [addMul, oneMul]

theorem sumAdd (n : Nat) (f g : Vec) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, total, ih, addAssoc, addSwap (total n g), addAssoc]

theorem sumScale (n : Nat) (a : Int) (f : Vec) :
    total n (fun i => a*f i) = a*total n f := by
  induction n with
  | zero => exact (mulZero _).symm
  | succ n ih => rw [total, total, ih, mulAdd]

theorem sumNonneg (n : Nat) (f : Vec) (h : ∀ i, Int.NonNeg (f i)) :
    Int.NonNeg (total n f) := by
  induction n with
  | zero => exact .mk 0
  | succ n ih => exact nnAdd ih (h n)

theorem sumSwap (m n : Nat) (f : Matrix) :
    total m (fun i => total n (f i)) =
    total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumConst n 0 |>.trans (mulZero _)).symm
  | succ m ih =>
    rw [total, ih]
    exact (sumAdd n (fun j => total m (fun i => f i j)) (f m)).symm

theorem adjoint (n : Nat) (N : Matrix) (x y : Vec) :
    dot n x (act n N y) = dot n y (act n (adj N) x) := by
  let f : Matrix := fun i j => x i * (N i j * y j)
  have h : dot n x (act n N y) = total n (fun i => total n (f i)) :=
    sumEq n _ _ (fun i => (sumScale n (x i) (fun j => N i j * y j)).symm)
  rw [h, sumSwap]
  apply sumEq
  intro j
  change _ = y j * total n (fun i => N i j * x i)
  rw [← sumScale]
  apply sumEq
  intro i
  unfold f
  rw [mulComm (N i j), mulSwap, mulComm (x i)]

theorem dotOnes (n : Nat) (x : Vec) : dot n (fun _ => 1) x = total n x :=
  sumEq n _ _ (fun i => oneMul (x i))

theorem mass (n : Nat) (N : Matrix) (k : Int)
    (reg : ∀ i, act n (adj N) (fun _ => 1) i = k) (y : Vec) :
    total n (act n N y) = k*total n y := by
  rw [← dotOnes, adjoint, ← sumScale]
  apply sumEq
  intro i
  rw [reg, mulComm]

def gram (n : Nat) (d l : Int) (x : Vec) : Vec := fun i => d*x i+l*total n x

theorem constantMode (n : Nat) (d l k c : Int) (h : k*k = d+l*n) (i : Nat) :
    gram n d l (fun _ => c) i = k*k*c := by
  unfold gram
  rw [sumConst, h, addMul, mulAssoc l]

theorem centeredMode (n : Nat) (d l : Int) (x : Vec) (h : total n x = 0) (i : Nat) :
    gram n d l x i = d*x i := by
  unfold gram
  rw [h, mulZero, addZero]

theorem rayleigh (n : Nat) (d l : Int) (x : Vec) :
    dot n x (gram n d l x) = d*dot n x x + l*total n x*total n x := by
  unfold dot
  rw [← sumScale, ← sumScale, ← sumAdd]
  apply sumEq
  intro i
  unfold gram
  rw [mulAdd, mulSwap (x i), mulComm (x i) (l * total n x)]

def HasGram (n : Nat) (N : Matrix) (d l : Int) :=
  ∀ (y : Vec) (i : Nat), act n (adj N) (act n N y) i = gram n d l y i

theorem normImage (n : Nat) (N : Matrix) (d l : Int) (h : HasGram n N d l) (y : Vec) :
    dot n (act n N y) (act n N y) = d*dot n y y + l*total n y*total n y := by
  rw [adjoint, ← rayleigh]
  exact sumEq n _ _ (fun i => congrArg (fun a => y i*a) (h y i))

theorem traceIdentity (v d l : Int) :
    v*(d+l) = (d+l*v)+(v-1)*d :=
  Expr.identity (env [v,d,l])
    ((var 0)*((var 1)+(var 2)))
    (((var 1)+(var 2)*(var 0))+((var 0)-1)*(var 1)) (by decide +kernel)
theorem secondMoment (v d l : Int) :
    v*((d+l)*(d+l)+(v-1)*l*l) = (d+l*v)*(d+l*v)+(v-1)*d*d :=
  Expr.identity (env [v,d,l])
    ((var 0)*(((var 1)+(var 2))*((var 1)+(var 2))+((var 0)-1)*(var 2)*(var 2)))
    (((var 1)+(var 2)*(var 0))*((var 1)+(var 2)*(var 0))+((var 0)-1)*(var 1)*(var 1)) (by decide +kernel)
theorem ratioCleared (v d l : Int) :
    v*(d+l*v)-v*d = l*v*v :=
  Expr.identity (env [v,d,l])
    ((var 0)*((var 1)+(var 2)*(var 0))-(var 0)*(var 1))
    ((var 2)*(var 0)*(var 0)) (by decide +kernel)

def variance (n : Nat) (x : Vec) := ↑n*dot n x x - total n x*total n x
def cov (n : Nat) (x y : Vec) := ↑n*dot n x y - total n x*total n y

theorem centerSquare (v a x : Int) :
    (v*x-a)*(v*x-a) = v*(v*(x*x))+(-(v*a+v*a))*x+a*a :=
  Expr.identity (env [v,a,x])
    (((var 0)*(var 2)-(var 1))*((var 0)*(var 2)-(var 1)))
    ((var 0)*((var 0)*((var 2)*(var 2)))+(-((var 0)*(var 1)+(var 0)*(var 1)))*(var 2)+(var 1)*(var 1)) (by decide +kernel)
theorem centerSum (v a s : Int) :
    v*(v*s)+(-(v*a+v*a))*a+v*(a*a) = v*(v*s-a*a) :=
  Expr.identity (env [v,a,s])
    ((var 0)*((var 0)*(var 2))+(-((var 0)*(var 1)+(var 0)*(var 1)))*(var 1)+(var 0)*((var 1)*(var 1)))
    ((var 0)*((var 0)*(var 2)-(var 1)*(var 1))) (by decide +kernel)

theorem varianceNonneg (n : Nat) (x : Vec) : Int.NonNeg (variance n x) := by
  cases n with
  | zero => exact .mk 0
  | succ m =>
    let v : Int := ↑(m+1)
    let a := total (m+1) x
    apply nnCancel m
    unfold variance dot
    rw [← centerSum, ← sumConst (m+1) (a*a), ← sumScale _ (-(v*a+v*a)),
        ← sumScale _ v, ← sumScale _ v, ← sumAdd, ← sumAdd]
    apply sumNonneg
    intro i
    rw [← centerSquare]
    exact nnSquare _


def quad (a b u w c : Int) := a*a*u + b*b*w + (a*b+a*b)*c
def linear (a b : Int) (x y : Vec) : Vec := fun i => a*x i+b*y i

theorem linearSquare (a b x y : Int) :
    (a*x+b*y)*(a*x+b*y) = a*a*(x*x)+b*b*(y*y)+(a*b+a*b)*(x*y) :=
  Expr.identity (env [a,b,x,y])
    (((var 0)*(var 2)+(var 1)*(var 3))*((var 0)*(var 2)+(var 1)*(var 3)))
    ((var 0)*(var 0)*((var 2)*(var 2))+(var 1)*(var 1)*((var 3)*(var 3))+((var 0)*(var 1)+(var 0)*(var 1))*((var 2)*(var 3))) (by decide +kernel)
theorem varianceExpand (a b v s t e x y : Int) :
    v*(a*a*s+b*b*t+(a*b+a*b)*e)-(a*x+b*y)*(a*x+b*y) = a*a*(v*s-x*x)+b*b*(v*t-y*y)+(a*b+a*b)*(v*e-x*y) :=
  Expr.identity (env [a,b,v,s,t,e,x,y])
    ((var 2)*((var 0)*(var 0)*(var 3)+(var 1)*(var 1)*(var 4)+((var 0)*(var 1)+(var 0)*(var 1))*(var 5))-((var 0)*(var 6)+(var 1)*(var 7))*((var 0)*(var 6)+(var 1)*(var 7)))
    ((var 0)*(var 0)*((var 2)*(var 3)-(var 6)*(var 6))+(var 1)*(var 1)*((var 2)*(var 4)-(var 7)*(var 7))+((var 0)*(var 1)+(var 0)*(var 1))*((var 2)*(var 5)-(var 6)*(var 7))) (by decide +kernel)

theorem psd (n : Nat) (x y : Vec) (a b : Int) :
    Int.NonNeg (quad a b (variance n x) (variance n y) (cov n x y)) := by
  have h : dot n (linear a b x y) (linear a b x y) =
      a*a*dot n x x+b*b*dot n y y+(a*b+a*b)*dot n x y := by
    unfold dot
    rw [← sumScale, ← sumScale, ← sumScale, ← sumAdd, ← sumAdd]
    exact sumEq n _ _ (fun i => linearSquare a b (x i) (y i))
  have e := varianceNonneg n (linear a b x y)
  unfold variance at e
  rw [h] at e
  unfold linear at e
  rw [sumAdd, sumScale, sumScale, varianceExpand] at e
  exact e

theorem firstMinor (u w c : Int) :
    (-c)*(-c)*u+u*u*w+((-c)*u+(-c)*u)*c = u*(u*w-c*c) :=
  Expr.identity (env [u,w,c])
    ((-(var 2))*(-(var 2))*(var 0)+(var 0)*(var 0)*(var 1)+((-(var 2))*(var 0)+(-(var 2))*(var 0))*(var 2))
    ((var 0)*((var 0)*(var 1)-(var 2)*(var 2))) (by decide +kernel)
theorem otherMinor (u w c : Int) :
    w*w*u+(-c)*(-c)*w+(w*(-c)+w*(-c))*c = w*(u*w-c*c) :=
  Expr.identity (env [u,w,c])
    ((var 1)*(var 1)*(var 0)+(-(var 2))*(-(var 2))*(var 1)+((var 1)*(-(var 2))+(var 1)*(-(var 2)))*(var 2))
    ((var 1)*((var 0)*(var 1)-(var 2)*(var 2))) (by decide +kernel)
theorem nullMinor (c : Int) :
    1*1*0+(-c)*(-c)*0+(1*(-c)+1*(-c))*c = (1+1)*(0*0-c*c) :=
  Expr.identity (env [c])
    (1*1*0+(-(var 0))*(-(var 0))*0+(1*(-(var 0))+1*(-(var 0)))*(var 0))
    ((1+1)*(0*0-(var 0)*(var 0))) (by decide +kernel)

theorem discriminant (u w c : Int) (hu : Int.NonNeg u) (hw : Int.NonNeg w)
    (h : ∀ a b, Int.NonNeg (quad a b u w c)) : c*c ≤ u*w := by
  cases hu with
  | mk i =>
    cases i with
    | succ i =>
      have e := h (-c) (Int.ofNat (i+1))
      unfold quad at e
      rw [firstMinor] at e
      exact nnCancel i _ e
    | zero =>
      cases hw with
      | mk j =>
        cases j with
        | succ j =>
          have e := h (Int.ofNat (j+1)) (-c)
          unfold quad at e
          rw [otherMinor] at e
          exact nnCancel j _ e
        | zero =>
          have e := h 1 (-c)
          change Int.NonNeg (1*1*0+(-c)*(-c)*0+(1*(-c)+1*(-c))*c) at e
          rw [nullMinor] at e
          exact nnCancel 1 _ e

theorem covarianceBound (n : Nat) (x y : Vec) :
    cov n x y * cov n x y ≤ variance n x * variance n y :=
  discriminant _ _ _ (varianceNonneg n x) (varianceNonneg n y) (psd n x y)

def Indicator (x : Vec) := ∀ i, x i = 0 ∨ x i = 1

theorem indicatorNorm (n : Nat) (x : Vec) (h : Indicator x) : dot n x x = total n x := by
  apply sumEq
  intro i
  cases h i with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl

theorem imageVariance (v d l k y : Int) :
    v*(d*y+l*y*y)-k*y*(k*y) = d*(v*y-y*y)+(d+l*v-k*k)*y*y :=
  Expr.identity (env [v,d,l,k,y])
    ((var 0)*((var 1)*(var 4)+(var 2)*(var 4)*(var 4))-(var 3)*(var 4)*((var 3)*(var 4)))
    ((var 1)*((var 0)*(var 4)-(var 4)*(var 4))+((var 1)+(var 2)*(var 0)-(var 3)*(var 3))*(var 4)*(var 4)) (by decide +kernel)
theorem discrepancy (v k x y e : Int) :
    v*e-x*(k*y) = v*e-k*x*y :=
  Expr.identity (env [v,k,x,y,e])
    ((var 0)*(var 4)-(var 2)*((var 1)*(var 3)))
    ((var 0)*(var 4)-(var 1)*(var 2)*(var 3)) (by decide +kernel)

theorem minusSelf (a : Int) : a-a = 0 := (Z.addComm a (-a)).trans (negCancel a)

theorem mixing (n : Nat) (N : Matrix) (d l k : Int)
    (h : HasGram n N d l) (reg : ∀ i, act n (adj N) (fun _ => 1) i = k)
    (balance : k*k = d+l*n) (x y : Vec) (hx : Indicator x) (hy : Indicator y) :
    (↑n*dot n x (act n N y)-k*total n x*total n y)^2 ≤
    (↑n*total n x-total n x*total n x)*(d*(↑n*total n y-total n y*total n y)) := by
  have e := covarianceBound n x (act n N y)
  unfold cov variance at e
  rw [mass n N k reg, normImage n N d l h, indicatorNorm n x hx, indicatorNorm n y hy,
      imageVariance, balance, minusSelf, zeroMul, zeroMul,
      addZero, discrepancy] at e
  rw [Z.square]
  exact e


/- Coordinates, brackets and changes of frame over a commutative ring. -/
structure Pt (S : Type) where
  x : S
  y : S
  z : S

def symbol (i : Nat) : Pt Expr := ⟨var (3*i),var (3*i+1),var (3*i+2)⟩

def inner (a b : Pt R) := a.x*b.x+a.y*b.y+a.z*b.z
def cross (a b : Pt R) : Pt R :=
  ⟨a.y*b.z + -(a.z*b.y), a.z*b.x + -(a.x*b.z), a.x*b.y + -(a.y*b.x)⟩
def det (a b c : Pt R) := inner (cross a b) c
def transform (a b c p : Pt R) : Pt R := ⟨inner a p, inner b p, inner c p⟩
def frame (a b c p : Pt R) : Pt R := ⟨det p b c, det a p c, det a b p⟩

def meet (a b c d : Pt R) := cross (cross a b) (cross c d)

theorem detCycle (a b c : Pt R) :
    det a b c = det b c a :=
  Expr.identity (env [a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z])
    (det (symbol 0) (symbol 1) (symbol 2))
    (det (symbol 1) (symbol 2) (symbol 0)) (by decide +kernel)
theorem detFlip (a b c : Pt R) :
    det a b c = -(det b a c) :=
  Expr.identity (env [a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z])
    (det (symbol 0) (symbol 1) (symbol 2))
    (-(det (symbol 1) (symbol 0) (symbol 2))) (by decide +kernel)
theorem repeated (a b : Pt R) :
    det a b a = 0 :=
  Expr.identity (env [a.x,a.y,a.z,b.x,b.y,b.z])
    (det (symbol 0) (symbol 1) (symbol 0))
    (0) (by decide +kernel)
theorem detMap (a b c p q r : Pt R) :
    det (transform a b c p) (transform a b c q) (transform a b c r) = det a b c * det p q r :=
  Expr.identity (env [a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z,p.x,p.y,p.z,q.x,q.y,q.z,r.x,r.y,r.z])
    (det (transform (symbol 0) (symbol 1) (symbol 2) (symbol 3)) (transform (symbol 0) (symbol 1) (symbol 2) (symbol 4)) (transform (symbol 0) (symbol 1) (symbol 2) (symbol 5)))
    (det (symbol 0) (symbol 1) (symbol 2) * det (symbol 3) (symbol 4) (symbol 5)) (by decide +kernel)
theorem detDual (a b c : Pt R) :
    det (cross b c) (cross c a) (cross a b) = det a b c * det a b c :=
  Expr.identity (env [a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z])
    (det (cross (symbol 1) (symbol 2)) (cross (symbol 2) (symbol 0)) (cross (symbol 0) (symbol 1)))
    (det (symbol 0) (symbol 1) (symbol 2) * det (symbol 0) (symbol 1) (symbol 2)) (by decide +kernel)
theorem pencil (a b c d : Pt R) :
    det (cross a b) (cross c d) (cross a d) = -(det a b d * det a c d) :=
  Expr.identity (env [a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z,d.x,d.y,d.z])
    (det (cross (symbol 0) (symbol 1)) (cross (symbol 2) (symbol 3)) (cross (symbol 0) (symbol 3)))
    (-(det (symbol 0) (symbol 1) (symbol 3) * det (symbol 0) (symbol 2) (symbol 3))) (by decide +kernel)

theorem frameMap (a b c p : Pt R) :
    frame a b c p = transform (cross b c) (cross c a) (cross a b) p := by
  unfold frame
  rw [detCycle p, ← detCycle c a p]
  rfl

theorem detFrame (a b c p q r : Pt R) :
    det (frame a b c p) (frame a b c q) (frame a b c r) =
    (det a b c * det a b c) * det p q r := by
  rw [frameMap, frameMap, frameMap, detMap, detDual]

def Invertible (s : R) := Exists (fun t : R => t*s = 1)

theorem unitMul {s t : R} (a : Invertible s) (b : Invertible t) : Invertible (s*t) := by
  cases a with
  | intro x hx =>
    cases b with
    | intro y hy =>
      exact ⟨x*y, by rw [mulAssoc, mulSwap y, ← mulAssoc, hx, hy, mulOne]⟩

theorem cancelUnit {s x y : R} (u : Invertible s) (h : s*x = s*y) : x = y := by
  cases u with
  | intro t ht =>
    have e := congrArg (fun z => t*z) h
    change t*(s*x) = t*(s*y) at e
    rw [← mulAssoc, ← mulAssoc, ht, oneMul, oneMul] at e
    exact e

theorem unitZero {s x : R} (u : Invertible s) (h : s*x = 0) : x = 0 :=
  cancelUnit u (h.trans (mulZero s).symm)

theorem zeroNeg (x : R) : -x = 0 → x = 0 := by
  intro h
  have e := negCancel x
  rw [h, zeroAdd] at e
  exact e

theorem negZeroR : -(0 : R) = 0 := (inverse 0 0 (addZero _)).symm


/- The six lines are abp, aqc, rbc, psc, qbs, ars.
The exceptional minor is pqr. Columns of a,b,c give the frame. -/
structure Six (a b c p q r s : Pt R) : Prop where
  abp : det a b p = 0
  aqc : det a q c = 0
  rbc : det r b c = 0
  psc : det p s c = 0
  qbs : det q b s = 0
  ars : det a r s = 0

theorem coordinatePair (a b c p s : Pt R) :
    det p b c * det a s c + -(det a p c * det s b c) = det a b c * det p s c :=
  Expr.identity (env [a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z,p.x,p.y,p.z,s.x,s.y,s.z])
    (det (symbol 3) (symbol 1) (symbol 2) * det (symbol 0) (symbol 4) (symbol 2) + -(det (symbol 0) (symbol 3) (symbol 2) * det (symbol 4) (symbol 1) (symbol 2)))
    (det (symbol 0) (symbol 1) (symbol 2) * det (symbol 3) (symbol 4) (symbol 2)) (by decide +kernel)
theorem coordinateOuter (a b c q s : Pt R) :
    det q b c * det a b s + -(det a b q * det s b c) = det a b c * det q b s :=
  Expr.identity (env [a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z,q.x,q.y,q.z,s.x,s.y,s.z])
    (det (symbol 3) (symbol 1) (symbol 2) * det (symbol 0) (symbol 1) (symbol 4) + -(det (symbol 0) (symbol 1) (symbol 3) * det (symbol 4) (symbol 1) (symbol 2)))
    (det (symbol 0) (symbol 1) (symbol 2) * det (symbol 3) (symbol 1) (symbol 4)) (by decide +kernel)
theorem coordinateLast (a b c r s : Pt R) :
    det a r c * det a b s + -(det a b r * det a s c) = det a b c * det a r s :=
  Expr.identity (env [a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z,r.x,r.y,r.z,s.x,s.y,s.z])
    (det (symbol 0) (symbol 3) (symbol 2) * det (symbol 0) (symbol 1) (symbol 4) + -(det (symbol 0) (symbol 1) (symbol 3) * det (symbol 0) (symbol 4) (symbol 2)))
    (det (symbol 0) (symbol 1) (symbol 2) * det (symbol 0) (symbol 3) (symbol 4)) (by decide +kernel)

theorem subZero {x y : R} (e : x + -y = 0) : x = y :=
  (inverse x (-y) e).trans (negNeg y)

theorem negCancelRight (m : R) :
    m + -m = 0 :=
  Expr.identity (env [m])
    ((var 0) + -(var 0))
    (0) (by decide +kernel)
theorem cycleRelation (a b c d e f g h i : R) :
    g*(a*d*e)+ -(g*(b*c*f)) = (e*a)*(d*g + -(c*i)) + (a*c)*(e*i + -(f*h)) + (f*c)*(a*h + -(b*g)) :=
  Expr.identity (env [a,b,c,d,e,f,g,h,i])
    ((var 6)*((var 0)*(var 3)*(var 4))+ -((var 6)*((var 1)*(var 2)*(var 5))))
    (((var 4)*(var 0))*((var 3)*(var 6) + -((var 2)*(var 8))) + ((var 0)*(var 2))*((var 4)*(var 8) + -((var 5)*(var 7))) + ((var 5)*(var 2))*((var 0)*(var 7) + -((var 1)*(var 6)))) (by decide +kernel)

theorem cycleProduct (a b c d e f g h i : R) (u : Invertible g)
    (x : a*h + -(b*g) = 0) (y : c*i + -(d*g) = 0) (z : e*i + -(f*h) = 0) :
    a*d*e = b*c*f := by
  apply cancelUnit u
  apply subZero
  rw [cycleRelation a b c d e f g h i, x, z, subZero y, negCancelRight,
      mulZero, mulZero, mulZero, addZero, addZero]

theorem exceptional (a b c d e f : R) :
    det (Pt.mk a b 0) (Pt.mk c 0 d) (Pt.mk 0 e f) = -(a*d*e + b*c*f) :=
  Expr.identity (env [a,b,c,d,e,f])
    (det (Pt.mk (var 0) (var 1) 0) (Pt.mk (var 2) 0 (var 3)) (Pt.mk 0 (var 4) (var 5)))
    (-((var 0)*(var 3)*(var 4) + (var 1)*(var 2)*(var 5))) (by decide +kernel)
theorem doubleFactor (u : R) :
    -(u+u) = (1+1)*(-u) :=
  Expr.identity (env [u])
    (-((var 0)+(var 0)))
    ((1+1)*(-(var 0))) (by decide +kernel)

theorem scaledObstruction (a b c p q r s : Pt R) (h : Six a b c p q r s)
    (us : Invertible (det s b c)) :
    (det a b c * det a b c) * det p q r =
    (1+1)*(-(det p b c * det a b q * det a r c)) := by
  have x := coordinatePair a b c p s
  have y := coordinateOuter a b c q s
  have z := coordinateLast a b c r s
  rw [h.psc, mulZero] at x
  rw [h.qbs, mulZero] at y
  rw [h.ars, mulZero] at z
  have e := cycleProduct _ _ _ _ _ _ _ _ _ us x y z
  rw [← detFrame]
  unfold frame
  rw [h.abp, h.aqc, h.rbc, exceptional, ← e, doubleFactor]

theorem negativeUnit (x y : R) :
    (-x)*(-y) = x*y :=
  Expr.identity (env [x,y])
    ((-(var 0))*(-(var 1)))
    ((var 0)*(var 1)) (by decide +kernel)

theorem unitNeg {x : R} (h : Invertible x) : Invertible (-x) := by
  cases h with
  | intro y hy => exact ⟨-y,(negativeUnit y x).trans hy⟩

theorem undoScale {d x t w : R} (hd : Invertible d) (hw : Invertible w)
    (e : d*x = t*w) : Exists (fun u => Invertible u ∧ x = t*u) := by
  cases hd with
  | intro i hi =>
    have ui : Invertible i := ⟨d,(mulComm d i).trans hi⟩
    have f := congrArg (fun a => i*a) e
    change i*(d*x) = i*(t*w) at f
    rw [← mulAssoc, hi, oneMul, mulSwap] at f
    exact ⟨i*w, unitMul ui hw, f⟩

theorem frameObstruction (a b c p q r s : Pt R) (h : Six a b c p q r s)
    (base : Invertible (det a b c)) (us : Invertible (det s b c))
    (up : Invertible (det p b c)) (uq : Invertible (det a b q))
    (ur : Invertible (det a r c)) :
    Exists (fun u => Invertible u ∧ det p q r = (1+1)*u) :=
  undoScale (unitMul base base) (unitNeg (unitMul (unitMul up uq) ur))
    (scaledObstruction a b c p q r s h us)


/- Over a field each independent minor is a unit. This is the only
field property beyond the ring laws used below. -/
structure FieldUnits (S : Type) [Mul S] [OfNat S 0] [OfNat S 1] : Prop where
  nontrivial : (1 : S) ≠ 0
  units : ∀ x : S, x ≠ 0 → Invertible x

structure Bases (a b c p q r s : Pt R) : Prop where
  abc : det a b c ≠ 0
  sbc : det s b c ≠ 0
  pbc : det p b c ≠ 0
  abq : det a b q ≠ 0
  arc : det a r c ≠ 0
  abr : det a b r ≠ 0
  abs : det a b s ≠ 0
  acp : det a c p ≠ 0
  acs : det a c s ≠ 0
  apq : det a p q ≠ 0
  apr : det a p r ≠ 0
  aps : det a p s ≠ 0
  aqr : det a q r ≠ 0
  aqs : det a q s ≠ 0
  bcq : det b c q ≠ 0
  bpq : det b p q ≠ 0
  bpr : det b p r ≠ 0
  bps : det b p s ≠ 0
  bqr : det b q r ≠ 0
  brs : det b r s ≠ 0
  cpq : det c p q ≠ 0
  cpr : det c p r ≠ 0
  cqr : det c q r ≠ 0
  cqs : det c q s ≠ 0
  crs : det c r s ≠ 0
  pqs : det p q s ≠ 0
  prs : det p r s ≠ 0
  qrs : det q r s ≠ 0

def colA : Pt R := ⟨1,0,0⟩
def colB : Pt R := ⟨0,1,0⟩
def colC : Pt R := ⟨0,0,1⟩
def colP : Pt R := ⟨1,1,0⟩
def colQ : Pt R := ⟨1,0,1⟩
def colR : Pt R := ⟨0,1,1⟩
def colS : Pt R := ⟨1,1,1⟩

theorem signedOne (K : FieldUnits R) : -(1 : R) ≠ 0 :=
  fun e => K.nontrivial (zeroNeg _ e)

theorem minor_abp : det colA colB colP = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colB colP) (0) (by decide +kernel)

theorem minor_aqc : det colA colQ colC = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colQ colC) (0) (by decide +kernel)

theorem minor_rbc : det colR colB colC = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colR colB colC) (0) (by decide +kernel)

theorem minor_psc : det colP colS colC = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colP colS colC) (0) (by decide +kernel)

theorem minor_qbs : det colQ colB colS = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colQ colB colS) (0) (by decide +kernel)

theorem minor_ars : det colA colR colS = (0 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colR colS) (0) (by decide +kernel)

theorem minor_abc : det colA colB colC = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colB colC) (1) (by decide +kernel)

theorem minor_sbc : det colS colB colC = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colS colB colC) (1) (by decide +kernel)

theorem minor_pbc : det colP colB colC = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colP colB colC) (1) (by decide +kernel)

theorem minor_abq : det colA colB colQ = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colB colQ) (1) (by decide +kernel)

theorem minor_arc : det colA colR colC = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colR colC) (1) (by decide +kernel)

theorem minor_abr : det colA colB colR = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colB colR) (1) (by decide +kernel)

theorem minor_abs : det colA colB colS = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colB colS) (1) (by decide +kernel)

theorem minor_acp : det colA colC colP = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colC colP) (-1) (by decide +kernel)

theorem minor_acs : det colA colC colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colC colS) (-1) (by decide +kernel)

theorem minor_apq : det colA colP colQ = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colP colQ) (1) (by decide +kernel)

theorem minor_apr : det colA colP colR = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colP colR) (1) (by decide +kernel)

theorem minor_aps : det colA colP colS = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colP colS) (1) (by decide +kernel)

theorem minor_aqr : det colA colQ colR = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colQ colR) (-1) (by decide +kernel)

theorem minor_aqs : det colA colQ colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colA colQ colS) (-1) (by decide +kernel)

theorem minor_bcq : det colB colC colQ = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colC colQ) (1) (by decide +kernel)

theorem minor_bpq : det colB colP colQ = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colP colQ) (-1) (by decide +kernel)

theorem minor_bpr : det colB colP colR = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colP colR) (-1) (by decide +kernel)

theorem minor_bps : det colB colP colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colP colS) (-1) (by decide +kernel)

theorem minor_bqr : det colB colQ colR = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colQ colR) (-1) (by decide +kernel)

theorem minor_brs : det colB colR colS = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colB colR colS) (1) (by decide +kernel)

theorem minor_cpq : det colC colP colQ = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colC colP colQ) (-1) (by decide +kernel)

theorem minor_cpr : det colC colP colR = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colC colP colR) (1) (by decide +kernel)

theorem minor_cqr : det colC colQ colR = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colC colQ colR) (1) (by decide +kernel)

theorem minor_cqs : det colC colQ colS = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colC colQ colS) (1) (by decide +kernel)

theorem minor_crs : det colC colR colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colC colR colS) (-1) (by decide +kernel)

theorem minor_pqs : det colP colQ colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colP colQ colS) (-1) (by decide +kernel)

theorem minor_prs : det colP colR colS = (1 : R) :=
  Expr.identity (env [(0 : R)]) (det colP colR colS) (1) (by decide +kernel)

theorem minor_qrs : det colQ colR colS = (-1 : R) :=
  Expr.identity (env [(0 : R)]) (det colQ colR colS) (-1) (by decide +kernel)

theorem minor_pqr : det colP colQ colR = (-(1+1) : R) :=
  Expr.identity (env [(0 : R)]) (det colP colQ colR) (-(1+1)) (by decide +kernel)

theorem sixCanonical :
    Six (colA : Pt R) colB colC colP colQ colR colS := by
  constructor
  case abp => rw [minor_abp (R := R)]
  case aqc => rw [minor_aqc (R := R)]
  case rbc => rw [minor_rbc (R := R)]
  case psc => rw [minor_psc (R := R)]
  case qbs => rw [minor_qbs (R := R)]
  case ars => rw [minor_ars (R := R)]
theorem basesCanonical (K : FieldUnits R) :
    Bases (colA : Pt R) colB colC colP colQ colR colS := by
  constructor
  case abc => rw [minor_abc (R := R)]; exact K.nontrivial
  case sbc => rw [minor_sbc (R := R)]; exact K.nontrivial
  case pbc => rw [minor_pbc (R := R)]; exact K.nontrivial
  case abq => rw [minor_abq (R := R)]; exact K.nontrivial
  case arc => rw [minor_arc (R := R)]; exact K.nontrivial
  case abr => rw [minor_abr (R := R)]; exact K.nontrivial
  case abs => rw [minor_abs (R := R)]; exact K.nontrivial
  case acp => rw [minor_acp (R := R)]; exact signedOne K
  case acs => rw [minor_acs (R := R)]; exact signedOne K
  case apq => rw [minor_apq (R := R)]; exact K.nontrivial
  case apr => rw [minor_apr (R := R)]; exact K.nontrivial
  case aps => rw [minor_aps (R := R)]; exact K.nontrivial
  case aqr => rw [minor_aqr (R := R)]; exact signedOne K
  case aqs => rw [minor_aqs (R := R)]; exact signedOne K
  case bcq => rw [minor_bcq (R := R)]; exact K.nontrivial
  case bpq => rw [minor_bpq (R := R)]; exact signedOne K
  case bpr => rw [minor_bpr (R := R)]; exact signedOne K
  case bps => rw [minor_bps (R := R)]; exact signedOne K
  case bqr => rw [minor_bqr (R := R)]; exact signedOne K
  case brs => rw [minor_brs (R := R)]; exact K.nontrivial
  case cpq => rw [minor_cpq (R := R)]; exact signedOne K
  case cpr => rw [minor_cpr (R := R)]; exact K.nontrivial
  case cqr => rw [minor_cqr (R := R)]; exact K.nontrivial
  case cqs => rw [minor_cqs (R := R)]; exact K.nontrivial
  case crs => rw [minor_crs (R := R)]; exact signedOne K
  case pqs => rw [minor_pqs (R := R)]; exact signedOne K
  case prs => rw [minor_prs (R := R)]; exact K.nontrivial
  case qrs => rw [minor_qrs (R := R)]; exact signedOne K

structure Seven (S : Type) where
  a : Pt S
  b : Pt S
  c : Pt S
  p : Pt S
  q : Pt S
  r : Pt S
  s : Pt S

def Realizes (test : R → Prop) :=
  Exists (fun w : Seven R =>
    Six w.a w.b w.c w.p w.q w.r w.s ∧ Bases w.a w.b w.c w.p w.q w.r w.s ∧
    test (det w.p w.q w.r))

theorem forceTwo (K : FieldUnits R) (a b c p q r s : Pt R)
    (h : Six a b c p q r s) (B : Bases a b c p q r s) :
    det p q r = 0 ↔ (1+1 : R) = 0 := by
  cases frameObstruction a b c p q r s h (K.units _ B.abc) (K.units _ B.sbc)
      (K.units _ B.pbc) (K.units _ B.abq) (K.units _ B.arc) with
  | intro u hu =>
    rw [hu.right, mulComm]
    exact ⟨unitZero hu.left, fun e => by rw [e, mulZero]⟩

theorem canonical (K : FieldUnits R) (test : R → Prop) (h : test (-(1+1))) :
    Realizes test :=
  ⟨⟨colA,colB,colC,colP,colQ,colR,colS⟩, sixCanonical, basesCanonical K,
    by change test (det colP colQ colR); rw [minor_pqr (R := R)]; exact h⟩

theorem fano (K : FieldUnits R) :
    Realizes (fun x : R => x = 0) ↔ (1+1 : R) = 0 := by
  constructor
  case mp =>
    intro h
    cases h with
    | intro w e => exact (forceTwo K _ _ _ _ _ _ _ e.left e.right.left).mp e.right.right
  case mpr =>
    intro e
    apply canonical K
    rw [e, negZeroR]

theorem nonFano (K : FieldUnits R) :
    Realizes (fun x : R => x ≠ 0) ↔ (1+1 : R) ≠ 0 := by
  constructor
  case mp =>
    intro h e
    cases h with
    | intro w f => exact f.right.right ((forceTwo K _ _ _ _ _ _ _ f.left f.right.left).mpr e)
  case mpr => exact fun e => canonical K _ (fun h => e (zeroNeg _ h))

theorem directSumObstruction (K : FieldUnits R)
    (f : Realizes (fun x : R => x = 0)) (g : Realizes (fun x : R => x ≠ 0)) : False :=
  (nonFano K).mp g ((fano K).mp f)

/- Any integer reduction with the usual kernel criterion, including
modulus zero for an injective integer map. -/
def KernelAt (R : Type) [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] [Laws R]
    (p : Int) := ∀ z : Int, (lift z : R) = 0 ↔ p ∣ z

theorem charTest (p : Int) (h : KernelAt R p) : (1+1 : R) = 0 ↔ p ∣ 2 := by
  have e := h (1+1)
  rw [liftAdd, liftOne] at e
  exact e

theorem fanoMod (p : Int) (K : FieldUnits R) (h : KernelAt R p) :
    Realizes (fun x : R => x = 0) ↔ p ∣ 2 :=
  ⟨fun e => (charTest p h).mp ((fano K).mp e), fun e => (fano K).mpr ((charTest p h).mpr e)⟩

theorem nonFanoMod (p : Int) (K : FieldUnits R) (h : KernelAt R p) :
    Realizes (fun x : R => x ≠ 0) ↔ ¬ p ∣ 2 :=
  ⟨fun e d => (nonFano K).mp e ((charTest p h).mpr d),
   fun e => (nonFano K).mpr (fun d => e ((charTest p h).mp d))⟩

theorem charZeroExclusion (K : FieldUnits R) (h : KernelAt R 0)
    (e : Realizes (fun x : R => x = 0)) : False := by
  cases (fanoMod 0 K h).mp e with
  | intro i hi => rw [zeroMul] at hi; cases hi

/- Pappus with both base lines in coordinate planes. Each triple
is arbitrary on its line, even over rings with zero divisors. -/
theorem pappusPolynomial (a b c d e f g h i j k m : R) :
    det (meet (Pt.mk 0 a b) (Pt.mk i 0 j) (Pt.mk g 0 h) (Pt.mk 0 c d)) (meet (Pt.mk 0 a b) (Pt.mk k 0 m) (Pt.mk g 0 h) (Pt.mk 0 e f)) (meet (Pt.mk 0 c d) (Pt.mk k 0 m) (Pt.mk i 0 j) (Pt.mk 0 e f)) = 0 :=
  Expr.identity (env [a,b,c,d,e,f,g,h,i,j,k,m])
    (det (meet (Pt.mk 0 (var 0) (var 1)) (Pt.mk (var 8) 0 (var 9)) (Pt.mk (var 6) 0 (var 7)) (Pt.mk 0 (var 2) (var 3))) (meet (Pt.mk 0 (var 0) (var 1)) (Pt.mk (var 10) 0 (var 11)) (Pt.mk (var 6) 0 (var 7)) (Pt.mk 0 (var 4) (var 5))) (meet (Pt.mk 0 (var 2) (var 3)) (Pt.mk (var 10) 0 (var 11)) (Pt.mk (var 8) 0 (var 9)) (Pt.mk 0 (var 4) (var 5))))
    (0) (by decide +kernel)


def axis (z : R) : Pt R := ⟨0,0,z⟩

theorem axisMinor (a b c p q r : Pt R) :
    det (axis (inner c p)) (transform a b c q) (transform a b c r) = inner c p * det (cross a b) q r :=
  Expr.identity (env [a.x,a.y,a.z,b.x,b.y,b.z,c.x,c.y,c.z,p.x,p.y,p.z,q.x,q.y,q.z,r.x,r.y,r.z])
    (det (axis (inner (symbol 2) (symbol 3))) (transform (symbol 0) (symbol 1) (symbol 2) (symbol 4)) (transform (symbol 0) (symbol 1) (symbol 2) (symbol 5)))
    (inner (symbol 2) (symbol 3) * det (cross (symbol 0) (symbol 1)) (symbol 4) (symbol 5)) (by decide +kernel)

theorem eliminate (a b c d p q r : Pt R) (x : det a b p = 0) (y : det c d p = 0) :
    det (cross a b) (cross c d) (cross a d) * det p q r =
    det a d p * det (meet a b c d) q r := by
  have e : transform (cross a b) (cross c d) (cross a d) p = axis (det a d p) := by
    change Pt.mk (det a b p) (det c d p) (det a d p) = _
    rw [x,y]
    rfl
  rw [← detMap, e]
  exact axisMinor _ _ _ _ _ _

theorem eliminateZero (a b c d p q r : Pt R) (x : det a b p = 0) (y : det c d p = 0)
    (u : Invertible (det a b d)) (v : Invertible (det a c d))
    (e : det (meet a b c d) q r = 0) : det p q r = 0 := by
  have h := eliminate a b c d p q r x y
  rw [e, mulZero, pencil] at h
  exact unitZero (unitNeg (unitMul u v)) h

structure Hexagon (a b c u v w p q r : Pt R) : Prop where
  avp : det a v p = 0
  ubp : det u b p = 0
  awq : det a w q = 0
  ucq : det u c q = 0
  bwr : det b w r = 0
  vcr : det v c r = 0
  avb : Invertible (det a v b)
  aub : Invertible (det a u b)
  awc : Invertible (det a w c)
  auc : Invertible (det a u c)
  bwc : Invertible (det b w c)
  bvc : Invertible (det b v c)

theorem pappusChart (a b c u v w p q r : Pt R) (h : Hexagon a b c u v w p q r)
    (xa : a.x = 0) (xb : b.x = 0) (xc : c.x = 0)
    (yu : u.y = 0) (yv : v.y = 0) (yw : w.y = 0) : det p q r = 0 := by
  apply eliminateZero a v u b p q r h.avp h.ubp h.avb h.aub
  rw [detCycle]
  apply eliminateZero a w u c q _ _ h.awq h.ucq h.awc h.auc
  rw [detCycle]
  apply eliminateZero b w v c r _ _ h.bwr h.vcr h.bwc h.bvc
  rw [detCycle]
  cases a; cases b; cases c; cases u; cases v; cases w
  cases xa; cases xb; cases xc; cases yu; cases yv; cases yw
  exact pappusPolynomial _ _ _ _ _ _ _ _ _ _ _ _

theorem mapHexagon (l m n a b c u v w p q r : Pt R) (d : Invertible (det l m n))
    (h : Hexagon a b c u v w p q r) :
    Hexagon (transform l m n a) (transform l m n b) (transform l m n c)
      (transform l m n u) (transform l m n v) (transform l m n w)
      (transform l m n p) (transform l m n q) (transform l m n r) := by
  constructor
  all_goals rw [detMap]
  case avp => rw [h.avp,mulZero]
  case ubp => rw [h.ubp,mulZero]
  case awq => rw [h.awq,mulZero]
  case ucq => rw [h.ucq,mulZero]
  case bwr => rw [h.bwr,mulZero]
  case vcr => rw [h.vcr,mulZero]
  case avb => exact unitMul d h.avb
  case aub => exact unitMul d h.aub
  case awc => exact unitMul d h.awc
  case auc => exact unitMul d h.auc
  case bwc => exact unitMul d h.bwc
  case bvc => exact unitMul d h.bvc

theorem pappus (a b c u v w p q r : Pt R) (h : Hexagon a b c u v w p q r)
    (line : det b a c = 0) (other : det v u w = 0)
    (sep : Invertible (det b v u)) : det p q r = 0 := by
  have d : Invertible (det (cross b a) (cross v u) (cross b u)) := by
    rw [pencil, detCycle b a u]
    exact unitNeg (unitMul h.aub sep)
  have e := mapHexagon _ _ _ _ _ _ _ _ _ _ _ _ d h
  have f := pappusChart _ _ _ _ _ _ _ _ _ e
    (by change det b a a = 0; rw [detCycle, detCycle, repeated])
    (repeated b a) line
    (by change det v u u = 0; rw [detCycle, detCycle, repeated])
    (repeated v u) other
  rw [detMap] at f
  exact unitZero d f

theorem nonPappus (a b c u v w p q r : Pt R) (h : Hexagon a b c u v w p q r)
    (line : det b a c = 0) (other : det v u w = 0)
    (sep : Invertible (det b v u)) (independent : det p q r ≠ 0) : False :=
  independent (pappus a b c u v w p q r h line other sep)

theorem largeModulus (n : Nat) : ¬ ((↑(n+3) : Int) ∣ 2) := by
  intro h
  cases h with
  | intro i hi =>
    cases i with
    | negSucc j =>
      change (2 : Int) = Int.negOfNat ((n+3)*(j+1)) at hi
      rw [Nat.mul_succ] at hi
      cases hi
    | ofNat j =>
      change (2 : Int) = Int.ofNat ((n+3)*j) at hi
      cases j with
      | zero => rw [Nat.mul_zero] at hi; cases hi
      | succ j => rw [Nat.mul_succ] at hi; cases hi

theorem oddPrimeExclusion (n : Nat) (K : FieldUnits R) (h : KernelAt R ↑(n+3))
    (f : Realizes (fun x : R => x = 0)) : False :=
  largeModulus n ((fanoMod _ K h).mp f)

theorem projectiveModes (q : Int) (t n : Nat) (v : geo q (t+2) = ↑n)
    (N : Matrix) (h : HasGram n N (power q t) (geo q t)) (i : Nat) (x : Vec)
    (centered : total n x = 0) :
    act n (adj N) (act n N (fun _ => 1)) i = geo q (t+1)^2 ∧
    act n (adj N) (act n N x) i = power q t*x i := by
  have e := design q t
  rw [v] at e
  constructor
  case left => rw [h, constantMode n _ _ _ _ e, mulOne, Z.square]
  case right => rw [h, centeredMode _ _ _ _ centered]

theorem ratioBelowOne (q : Int) (t : Nat) (h : 1 ≤ q) :
    power q (t+1) < geo q (t+2)^2 := by
  have e := gapPositive q h t
  change Int.NonNeg ((geo q (t+2)^2 - power q (t+1)) - 1) at e
  change Int.NonNeg (geo q (t+2)^2 + -(power q (t+1)+1))
  rw [Z.negSum, ← addAssoc]
  exact e
/- Relate the recurrence to the built-in signed power, including negative bases. -/
def shift : Nat → Int → Int
  | 0, y => y
  | n+1, y => -shift n y

theorem shiftPair (n : Nat) (y : Int) : shift (n+2) y = shift n y :=
  negNeg (shift n y)

theorem modTwoFuel (y : Int) (fuel n : Nat) (h : n < fuel) :
    shift (Nat.modCore.go 2 (by decide) fuel n h) y = shift n y := by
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
        exact (ih ((n+2)-2) e).trans (shiftPair n y).symm

theorem shiftParity (n : Nat) (y : Int) : shift n y = if n%2 = 0 then y else -y := by
  have h : shift (n%2) y = shift n y := by
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change shift (Nat.modCore (n+2) 2) y = _
        unfold Nat.modCore
        exact modTwoFuel y _ _ (Nat.lt_succ_self (n+2))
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
  rw [← h]
  cases e : n%2 with
  | zero => rfl
  | succ m =>
    rw [e] at b
    cases m with
    | zero => rfl
    | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 m) b)


theorem shiftMul (x y : Int) (n : Nat) : x*shift n y = shift n (x*y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shift, Z.mulNeg, ih]; rfl

theorem negativePower (x : Int) (n : Nat) : power (-x) n = shift n (power x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, negMul, ih, shiftMul]; rfl

theorem powerEq (q : Int) (n : Nat) : power q n = q^n := by
  cases q with
  | ofNat m => exact powerNat m n
  | negSucc m =>
    change power (-(↑(m+1) : Int)) n = _
    rw [negativePower, powerNat, shiftParity]
    rfl

theorem generalGap (q : Int) (m : Nat) :
    geo q (m+2)^2 - q^(m+1) = geo q (m+1) * geo q (m+3) := by
  rw [← powerEq q, gap]

theorem generalPositive (q : Int) (h : 1 ≤ q) (m : Nat) :
    0 < geo q (m+2)^2 - q^(m+1) := by
  rw [← powerEq q]
  exact gapPositive q h m

theorem generalMixing (q : Int) (t n : Nat) (v : geo q (t+2) = ↑n)
    (N : Matrix) (g : HasGram n N (q^t) (geo q t))
    (r : ∀ i, act n (adj N) (fun _ => 1) i = geo q (t+1))
    (x y : Vec) (hx : Indicator x) (hy : Indicator y) :
    (↑n*dot n x (act n N y)-geo q (t+1)*total n x*total n y)^2 ≤
    (↑n*total n x-total n x*total n x)*(q^t*(↑n*total n y-total n y*total n y)) := by
  have e := design q t
  rw [v, powerEq] at e
  exact mixing n N _ _ _ g r e x y hx hy

/- The exceptional minor test survives reduction by any modulus when
the displayed frame coordinates stay units. No field law is used here. -/
theorem frameMod (m : Int) (red : KernelAt R m) (a b c p q r s : Pt R)
    (h : Six a b c p q r s) (base : Invertible (det a b c))
    (us : Invertible (det s b c)) (up : Invertible (det p b c))
    (uq : Invertible (det a b q)) (ur : Invertible (det a r c)) :
    det p q r = 0 ↔ m ∣ 2 := by
  cases frameObstruction a b c p q r s h base us up uq ur with
  | intro u hu =>
    rw [hu.right, mulComm]
    constructor
    case mp => exact fun e => (charTest m red).mp (unitZero hu.left e)
    case mpr =>
      intro e
      rw [(charTest m red).mpr e, mulZero]

theorem pappusInt (a b c d e f g h i j k m : Int) :
    det (meet ⟨0,a,b⟩ ⟨i,0,j⟩ ⟨g,0,h⟩ ⟨0,c,d⟩)
        (meet ⟨0,a,b⟩ ⟨k,0,m⟩ ⟨g,0,h⟩ ⟨0,e,f⟩)
        (meet ⟨0,c,d⟩ ⟨k,0,m⟩ ⟨i,0,j⟩ ⟨0,e,f⟩) = 0 :=
  pappusPolynomial a b c d e f g h i j k m
end Cert

#print axioms Z.diffStep
#print axioms Z.diffShift
#print axioms Z.diffZero
#print axioms Z.zeroDiff
#print axioms Z.addComm
#print axioms Z.addZero
#print axioms Z.zeroAdd
#print axioms Z.negNeg
#print axioms Z.diffNeg
#print axioms Z.addDiff
#print axioms Z.negAddDiff
#print axioms Z.parts
#print axioms Z.moveDiff
#print axioms Z.addAssoc
#print axioms Z.addSwap
#print axioms Z.negCancel
#print axioms Z.inverse
#print axioms Z.negSum
#print axioms Z.mulComm
#print axioms Z.mulZero
#print axioms Z.zeroMul
#print axioms Z.mulOne
#print axioms Z.oneMul
#print axioms Z.scaleDiff
#print axioms Z.negScale
#print axioms Z.diffAdd
#print axioms Z.scaleAdd
#print axioms Z.mulAdd
#print axioms Z.addMul
#print axioms Z.negMul
#print axioms Z.mulNeg
#print axioms Z.mulAssoc
#print axioms Z.mulSwap
#print axioms Z.square
#print axioms Cert.productInsert
#print axioms Cert.productJoin
#print axioms Cert.Terms.valPlus
#print axioms Cert.Terms.valScale
#print axioms Cert.Terms.valTimes
#print axioms Cert.Tree.valSingle
#print axioms Cert.Tree.valAddTerm
#print axioms Cert.Tree.valCollect
#print axioms Cert.Tree.valZero
#print axioms Cert.Expr.valExpand
#print axioms Cert.Expr.identity
#print axioms Cert.powerNat
#print axioms Cert.geoOne
#print axioms Cert.geoStep
#print axioms Cert.clearStep
#print axioms Cert.geoCleared
#print axioms Cert.designStep
#print axioms Cert.cancelTail
#print axioms Cert.cancelHead
#print axioms Cert.design
#print axioms Cert.gap
#print axioms Cert.planeGap
#print axioms Cert.spaceGap
#print axioms Cert.fourGap
#print axioms Cert.planeEdges
#print axioms Cert.incidencePolynomial
#print axioms Cert.nnAdd
#print axioms Cert.nnMul
#print axioms Cert.nnSquare
#print axioms Cert.nnCancel
#print axioms Cert.geoNonneg
#print axioms Cert.nnForm
#print axioms Cert.geoPositive
#print axioms Cert.gapPositive
#print axioms Cert.sumEq
#print axioms Cert.sumConst
#print axioms Cert.sumAdd
#print axioms Cert.sumScale
#print axioms Cert.sumNonneg
#print axioms Cert.sumSwap
#print axioms Cert.adjoint
#print axioms Cert.dotOnes
#print axioms Cert.mass
#print axioms Cert.constantMode
#print axioms Cert.centeredMode
#print axioms Cert.rayleigh
#print axioms Cert.normImage
#print axioms Cert.traceIdentity
#print axioms Cert.secondMoment
#print axioms Cert.ratioCleared
#print axioms Cert.centerSquare
#print axioms Cert.centerSum
#print axioms Cert.varianceNonneg
#print axioms Cert.linearSquare
#print axioms Cert.varianceExpand
#print axioms Cert.psd
#print axioms Cert.firstMinor
#print axioms Cert.otherMinor
#print axioms Cert.nullMinor
#print axioms Cert.discriminant
#print axioms Cert.covarianceBound
#print axioms Cert.indicatorNorm
#print axioms Cert.imageVariance
#print axioms Cert.discrepancy
#print axioms Cert.minusSelf
#print axioms Cert.mixing
#print axioms Cert.detCycle
#print axioms Cert.detFlip
#print axioms Cert.repeated
#print axioms Cert.detMap
#print axioms Cert.detDual
#print axioms Cert.pencil
#print axioms Cert.frameMap
#print axioms Cert.detFrame
#print axioms Cert.unitMul
#print axioms Cert.cancelUnit
#print axioms Cert.unitZero
#print axioms Cert.zeroNeg
#print axioms Cert.negZeroR
#print axioms Cert.coordinatePair
#print axioms Cert.coordinateOuter
#print axioms Cert.coordinateLast
#print axioms Cert.subZero
#print axioms Cert.negCancelRight
#print axioms Cert.cycleRelation
#print axioms Cert.cycleProduct
#print axioms Cert.exceptional
#print axioms Cert.doubleFactor
#print axioms Cert.scaledObstruction
#print axioms Cert.negativeUnit
#print axioms Cert.unitNeg
#print axioms Cert.undoScale
#print axioms Cert.frameObstruction
#print axioms Cert.signedOne
#print axioms Cert.minor_abp
#print axioms Cert.minor_aqc
#print axioms Cert.minor_rbc
#print axioms Cert.minor_psc
#print axioms Cert.minor_qbs
#print axioms Cert.minor_ars
#print axioms Cert.minor_abc
#print axioms Cert.minor_sbc
#print axioms Cert.minor_pbc
#print axioms Cert.minor_abq
#print axioms Cert.minor_arc
#print axioms Cert.minor_abr
#print axioms Cert.minor_abs
#print axioms Cert.minor_acp
#print axioms Cert.minor_acs
#print axioms Cert.minor_apq
#print axioms Cert.minor_apr
#print axioms Cert.minor_aps
#print axioms Cert.minor_aqr
#print axioms Cert.minor_aqs
#print axioms Cert.minor_bcq
#print axioms Cert.minor_bpq
#print axioms Cert.minor_bpr
#print axioms Cert.minor_bps
#print axioms Cert.minor_bqr
#print axioms Cert.minor_brs
#print axioms Cert.minor_cpq
#print axioms Cert.minor_cpr
#print axioms Cert.minor_cqr
#print axioms Cert.minor_cqs
#print axioms Cert.minor_crs
#print axioms Cert.minor_pqs
#print axioms Cert.minor_prs
#print axioms Cert.minor_qrs
#print axioms Cert.minor_pqr
#print axioms Cert.sixCanonical
#print axioms Cert.basesCanonical
#print axioms Cert.forceTwo
#print axioms Cert.canonical
#print axioms Cert.fano
#print axioms Cert.nonFano
#print axioms Cert.directSumObstruction
#print axioms Cert.charTest
#print axioms Cert.fanoMod
#print axioms Cert.nonFanoMod
#print axioms Cert.charZeroExclusion
#print axioms Cert.pappusPolynomial
#print axioms Cert.axisMinor
#print axioms Cert.eliminate
#print axioms Cert.eliminateZero
#print axioms Cert.pappusChart
#print axioms Cert.mapHexagon
#print axioms Cert.pappus
#print axioms Cert.nonPappus
#print axioms Cert.largeModulus
#print axioms Cert.oddPrimeExclusion
#print axioms Cert.projectiveModes
#print axioms Cert.ratioBelowOne
#print axioms Cert.shiftPair
#print axioms Cert.modTwoFuel
#print axioms Cert.shiftParity
#print axioms Cert.shiftMul
#print axioms Cert.negativePower
#print axioms Cert.powerEq
#print axioms Cert.generalGap
#print axioms Cert.generalPositive
#print axioms Cert.generalMixing
#print axioms Cert.frameMod
#print axioms Cert.pappusInt
