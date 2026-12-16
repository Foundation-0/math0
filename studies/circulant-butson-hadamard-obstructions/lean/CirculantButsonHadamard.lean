prelude
import Init.Data.Int.DivMod.Basic
import Init.NotationExtra
import Init.Data.Fin.Basic
import Init.Data.List.Notation
import Init.RCases

set_option Elab.async false

/- Integer arithmetic and polynomial reflection adapted from the sibling
   Kuo condensation study. All proofs below use only Init. -/
namespace CBH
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
end CBH

/-! A small polynomial identity checker. Expand into a list of terms, sort the
variables in each monomial, then accumulate coefficients in a prefix tree.
Correctness needs no ordering invariant. Even a badly ordered tree that passes
the final zero test denotes zero. -/
namespace CBH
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
  | lit : Int → Expr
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
  | lit a => a
  | var i => v i
  | zero => 0
  | plus p q => eval v p + eval v q
  | neg p => -eval v p
  | times p q => eval v p * eval v q

def expand : Expr → Terms
  | lit a => .term a .nil .nil
  | var i => .term 1 (i :: .nil) .nil
  | zero => .nil
  | plus p q => .plus (expand p) (expand q)
  | neg p => .scale (-1) .nil (expand p)
  | times p q => .times (expand p) (expand q)

theorem valExpand (v : Env) (e : Expr) : (expand e).val v = eval v e := by
  induction e with
  | lit a => exact (addZero (a*1)).trans (mulOne a)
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

/- Division with remainder, keeping the recursive computations synchronized. -/
variable {n p : Nat}

theorem nAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem nDistrib (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem restore {a b : Nat} (h : b ≤ a) : b + (a-b) = a := by
  induction b generalizing a with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ a => rw [Nat.succ_sub_succ, Nat.succ_add, ih (Nat.le_of_succ_le_succ h)]

theorem divCore (hp : 0 < p) (fuel a : Nat) (ha : a < fuel) :
    p * Nat.div.go p hp fuel a ha + Nat.modCore.go p hp fuel a ha = a := by
  induction fuel generalizing a with
  | zero => exact False.elim (Nat.not_succ_le_zero _ ha)
  | succ f ih =>
    rw [Nat.div.go.eq_1, Nat.modCore.go.eq_1]
    cases Nat.lt_or_ge a p with
    | inl h => rw [dite_eq_right (Nat.not_le_of_lt h), dite_eq_right (Nat.not_le_of_lt h), Nat.mul_zero, Nat.zero_add]
    | inr h =>
      rw [dite_eq_left h, dite_eq_left h, Nat.mul_succ, Nat.add_comm _ p, Nat.add_assoc, ih, restore h]

theorem modSmall {a : Nat} (h : a < p) : a % p = a := by
  cases a with
  | zero => rfl
  | succ a => exact (Nat.mod.eq_2 p a).trans (ite_eq_right (Nat.not_le_of_lt h))

theorem division (hp : 0 < p) (a : Nat) : p*(a/p) + a%p = a := by
  change p * Nat.div a p + Nat.mod a p = a
  rw [Nat.div.eq_1, dite_eq_left hp]
  have e := divCore hp (a+1) a (Nat.lt_succ_self _)
  cases a with
  | zero => rw [Nat.div.go.eq_1, dite_eq_right (Nat.not_le_of_lt hp), Nat.mul_zero]; rfl
  | succ a =>
    rw [Nat.mod.eq_2]
    cases Nat.lt_or_ge (a+1) p with
    | inl h =>
      rw [ite_eq_right (Nat.not_le_of_lt h), Nat.div.go.eq_1, dite_eq_right (Nat.not_le_of_lt h),
        Nat.mul_zero, Nat.zero_add]
    | inr h => rw [ite_eq_left h, Nat.modCore.eq_1, dite_eq_left hp]; exact e

theorem divUnique {q r a : Nat} (hr : r < p) (e : p*q+r = a) :
    a / p = q ∧ a % p = r := by
  have hp := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  have ha := division hp a
  have bound {s t u v : Nat} (hu : u < p) (he : p*s+u = p*t+v) : t ≤ s := by
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_not_ge
    intro h
    have g := Nat.le_trans (Nat.mul_le_mul_left p h) (Nat.le_add_right (p*t) v)
    rw [← he, Nat.mul_succ] at g
    exact Nat.not_le_of_lt (Nat.add_lt_add_left hu _) g
  have eq := Nat.le_antisymm (bound hr (e.trans ha.symm))
    (bound (Nat.mod_lt a hp) (ha.trans e.symm))
  rw [eq] at ha
  have same := ha.trans e.symm
  exact ⟨eq, Nat.le_antisymm (Nat.le_of_not_lt fun h =>
    Nat.ne_of_lt (Nat.add_lt_add_left h _) same.symm) (Nat.le_of_not_lt fun h =>
    Nat.ne_of_lt (Nat.add_lt_add_left h _) same)⟩

theorem dropMul (hp : 0 < p) (a b : Nat) : (p*a+b)%p = b%p := by
  apply (divUnique (q := a+b/p) (Nat.mod_lt b hp) _).2
  rw [Nat.mul_add, Nat.add_assoc, division hp]

theorem dropPeriod (hp : 0 < p) (a : Nat) : (p+a)%p = a%p := by
  have e := dropMul hp 1 a
  rw [Nat.mul_one] at e
  exact e

theorem modLeft (hp : 0 < p) (a b : Nat) : (a%p+b)%p = (a+b)%p := by
  have e := dropMul hp (a/p) (a%p+b)
  rw [← Nat.add_assoc, division hp] at e
  exact e.symm

theorem modRight (hp : 0 < p) (a b : Nat) : (a+b%p)%p = (a+b)%p := by
  rw [Nat.add_comm, modLeft hp, Nat.add_comm]

theorem mulMod (hp : 0 < p) (a b : Nat) : (a%p*b)%p = (a*b)%p := by
  have e := dropMul hp (a/p*b) (a%p*b)
  rw [← nAssoc, ← nDistrib, division hp] at e
  exact e.symm

theorem periodZero (hp : 0 < p) (a : Nat) : (p*a)%p = 0 := by
  exact dropMul hp a 0

/- Finite sums, change of variables and the cyclic group. -/
def sum : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m+1, f => f ⟨0, Nat.zero_lt_succ m⟩ + sum m (fun i => f i.succ)

theorem sumEq {f g : Fin n → Int} (e : ∀ i, f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, e, ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => e _)]

theorem sumConst (m : Nat) (x : Int) : sum m (fun _ => x) = m*x := by
  induction m with
  | zero => exact (zeroMul x).symm
  | succ m ih =>
    change x + sum m (fun _ => x) = ((m : Int)+1)*x
    rw [ih, addMul, oneMul, addComm]

theorem sumZero (m : Nat) : sum m (fun _ => 0) = 0 := (sumConst m 0).trans (mulZero _)

theorem shuffle (a b c d : Int) : a+b+(c+d) = a+c+(b+d) := by
  rw [addAssoc, addSwap b, addAssoc]

theorem sumAdd (f g : Fin n → Int) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, sum, ih (fun i => f i.succ) (fun i => g i.succ), shuffle]

theorem sumNeg (f : Fin n → Int) : sum n (fun i => -f i) = -sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih (fun i => f i.succ), negSum]

theorem sumSub (f g : Fin n → Int) :
    sum n (fun i => f i - g i) = sum n f - sum n g :=
  (sumAdd f (fun i => -g i)).trans (congrArg (fun v => sum n f + v) (sumNeg g))

theorem sumScale (a : Int) (f : Fin n → Int) : sum n (fun i => a*f i) = a*sum n f := by
  induction n with
  | zero => exact (mulZero _).symm
  | succ n ih => rw [sum, sum, ih (fun i => f i.succ), mulAdd]

theorem sumRight (f : Fin n → Int) (a : Int) : sum n (fun i => f i*a) = sum n f*a := by
  rw [mulComm (sum n f), ← sumScale]
  exact sumEq fun _ => mulComm _ _

theorem sumSwap (f : Fin n → Fin p → Int) :
    sum n (fun i => sum p (f i)) = sum p (fun j => sum n (fun i => f i j)) := by
  induction n with
  | zero => exact (sumZero _).symm
  | succ n ih =>
    rw [sum, ih (fun i => f i.succ), ← sumAdd]
    rfl

theorem finExt {i j : Fin n} (h : i.val = j.val) : i = j := by
  cases i; cases j; cases h; rfl

def spike (i j : Fin n) (x : Int) := if j.val = i.val then x else 0

theorem nonzeroSucc (a : Nat) : a.succ ≠ 0 := fun e => Nat.not_succ_le_zero a (Nat.le_of_eq e)

theorem sumSpike (i : Fin n) (x : Int) : sum n (fun j => spike i j x) = x := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ i.isLt)
  | succ n ih =>
    rw [sum]
    cases i with
    | mk v hv =>
      cases v with
      | zero =>
        have z : sum n (fun j => spike (n := n+1) ⟨0,hv⟩ j.succ x) = 0 := by
          apply Eq.trans _ (sumZero n)
          apply sumEq
          intro j
          exact ite_eq_right (nonzeroSucc j.val)
        rw [z, addZero]; exact ite_eq_left rfl
      | succ v =>
        let i : Fin n := ⟨v,Nat.lt_of_succ_lt_succ hv⟩
        have z : spike (n := n+1) ⟨v+1,hv⟩ ⟨0,Nat.zero_lt_succ _⟩ x = 0 :=
          ite_eq_right (Ne.symm (nonzeroSucc v))
        rw [z, zeroAdd]
        apply Eq.trans _ (ih i)
        apply sumEq
        intro j
        change (if j.val.succ = v.succ then x else 0) = (if j.val = v then x else 0)
        cases Nat.decEq j.val v with
        | isTrue e => rw [ite_eq_left (congrArg Nat.succ e), ite_eq_left e]
        | isFalse h => rw [ite_eq_right (fun e => h (Nat.succ.inj e)), ite_eq_right h]

def Bijective (f : Fin n → Fin n) :=
  (∀ i j, f i = f j → i = j) ∧ (∀ j, ∃ i, f i = j)

theorem spikePull {f : Fin n → Fin n} (hf : Bijective f) (j : Fin n) (x : Int) :
    sum n (fun i => spike j (f i) x) = x := by
  obtain ⟨k,hk⟩ := hf.2 j
  apply Eq.trans _ (sumSpike k x)
  apply sumEq
  intro i
  unfold spike
  cases Nat.decEq i.val k.val with
  | isTrue e => rw [finExt e, hk, ite_eq_left rfl, ite_eq_left rfl]
  | isFalse h =>
    rw [ite_eq_right (fun e => h (congrArg Fin.val (hf.1 i k ((finExt e).trans hk.symm)))),
        ite_eq_right h]

theorem reindex {f : Fin n → Fin n} (hf : Bijective f) (g : Fin n → Int) :
    sum n (fun i => g (f i)) = sum n g := by
  have e (i : Fin n) : g (f i) = sum n (fun j => spike j (f i) (g j)) := by
    apply Eq.trans (sumSpike (f i) _).symm
    apply sumEq
    intro j
    unfold spike
    cases Nat.decEq j.val (f i).val with
    | isTrue h => rw [finExt h]
    | isFalse h => rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [sumEq e, sumSwap (fun i j => spike j (f i) (g j))]
  exact sumEq fun j => spikePull hf j _

def res (hp : 0 < p) (a : Nat) : Fin p := ⟨a%p,Nat.mod_lt a hp⟩
def plus (i j : Fin p) := res i.pos (i.val+j.val)
def opp (i : Fin p) := res i.pos (p-i.val)
def diff (i j : Fin p) := plus i (opp j)
def shift (i : Fin p) (a : Nat) := res i.pos (i.val+a)
def origin (hp : 0 < p) : Fin p := ⟨0,hp⟩

theorem reprFin (i : Fin p) : res i.pos i.val = i := finExt (modSmall i.isLt)
theorem plusRes (hp : 0 < p) (a b : Nat) :
    plus (res hp a) (res hp b) = res hp (a+b) :=
  finExt ((modLeft hp a (b%p)).trans (modRight hp a b))

theorem plusComm (i j : Fin p) : plus i j = plus j i :=
  finExt (congrArg (fun a => a%p) (Nat.add_comm i.val j.val))

theorem plusAssoc (i j k : Fin p) : plus (plus i j) k = plus i (plus j k) := by
  apply finExt
  change ((i.val+j.val)%p+k.val)%p = (i.val+(j.val+k.val)%p)%p
  rw [modLeft i.pos, modRight i.pos, Nat.add_assoc]

theorem plusZero (i : Fin p) : plus i (origin i.pos) = i := reprFin i

theorem plusOpp (i : Fin p) : plus i (opp i) = origin i.pos := by
  apply finExt
  change (i.val+(p-i.val)%p)%p = 0
  rw [modRight i.pos, restore (Nat.le_of_lt i.isLt)]
  exact dropPeriod i.pos 0

theorem undo (i j : Fin p) : diff (plus i j) j = i := by
  unfold diff
  rw [plusAssoc, plusOpp, plusZero]

theorem redo (i j : Fin p) : plus (diff i j) j = i := by
  unfold diff
  rw [plusAssoc, plusComm (opp j), plusOpp, plusZero]

theorem plusBij (j : Fin p) : Bijective (fun i => plus i j) := by
  constructor
  · intro i k h
    exact (undo i j).symm.trans ((congrArg (fun t => diff t j) h).trans (undo k j))
  · exact fun i => ⟨diff i j, redo i j⟩

theorem diffEq (i j k : Fin p) : diff i j = k ↔ i = plus k j :=
  ⟨fun h => (redo i j).symm.trans (congrArg (fun t => plus t j) h),
   fun h => (congrArg (fun t => diff t j) h).trans (undo k j)⟩

theorem shiftPlus (i : Fin p) (a : Nat) : shift i a = plus i (res i.pos a) :=
  finExt (modRight i.pos i.val a).symm

theorem shiftVal (i j : Fin p) : shift i j.val = plus i j := rfl

theorem sumShift (f : Fin p → Int) (d : Nat) :
    sum p (fun i => f (shift i d)) = sum p f := by
  cases p with
  | zero => rfl
  | succ p =>
    apply Eq.trans _ (reindex (plusBij (res (Nat.zero_lt_succ p) d)) f)
    exact sumEq fun i => congrArg f (shiftPlus i d)

/- Real circulants. Rows are indexed by their right shifts. -/
abbrev IsPmOne (x : Int) := x = 1 ∨ x = -1
def rowSum (n : Nat) (c : Fin n → Int) := sum n c
def autocorr (n : Nat) (c : Fin n → Int) (d : Nat) :=
  sum n fun j => c j * c (shift j d)
def circulantGram (n : Nat) (c : Fin n → Int) (a b : Fin n) :=
  sum n fun k => c (diff k a) * c (diff k b)
def IsRealCirculantHadamard (n : Nat) (c : Fin n → Int) :=
  1 ≤ n ∧ (∀ j, IsPmOne (c j)) ∧ autocorr n c 0 = n ∧
  ∀ d, 1 ≤ d → d < n → autocorr n c d = 0

variable {c : Fin n → Int}

theorem signSq {x : Int} (h : IsPmOne x) : x*x = 1 := by
  cases h with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl

theorem autocorr_zero_eq_n (h : ∀ j, IsPmOne (c j)) : autocorr n c 0 = n := by
  apply Eq.trans _ ((sumConst n 1).trans (mulOne _))
  apply sumEq
  intro i
  have e : shift i 0 = i := reprFin i
  rw [e, signSq (h i)]

theorem circulantGram_eq_autocorr (c : Fin n → Int) (a b : Fin n) :
    circulantGram n c a b = autocorr n c (diff a b).val := by
  unfold circulantGram autocorr
  rw [← reindex (plusBij a) (fun k => c (diff k a) * c (diff k b))]
  apply sumEq
  intro j
  rw [undo, shiftVal, diff, plusAssoc]
  rfl

theorem diffZeroIff (a b : Fin n) : (diff a b).val = 0 ↔ a = b := by
  have z : plus (origin a.pos) b = b := (plusComm _ _).trans (plusZero b)
  constructor
  · intro h
    exact ((diffEq a b (origin a.pos)).mp (finExt h)).trans z
  · intro h
    exact congrArg Fin.val ((diffEq a b (origin a.pos)).mpr (h.trans z.symm))

theorem gram_iff (c : Fin n → Int) :
    (∀ a b, circulantGram n c a b = if a = b then (n : Int) else 0) ↔
    (∀ d : Fin n, autocorr n c d.val = if d.val = 0 then (n : Int) else 0) := by
  have e (a b : Fin n) : (if (diff a b).val = 0 then (n : Int) else 0) =
      (if a = b then (n : Int) else 0) := by
    cases decEq a b with
    | isTrue h => rw [ite_eq_left h, ite_eq_left ((diffZeroIff a b).mpr h)]
    | isFalse h => rw [ite_eq_right h, ite_eq_right (fun g => h ((diffZeroIff a b).mp g))]
  constructor
  · intro h d
    have t := (h d (origin d.pos)).trans (e d _).symm
    have g := (diffEq d (origin d.pos) d).mpr (plusZero d).symm
    rw [circulantGram_eq_autocorr, g] at t
    exact t
  · intro h a b
    rw [circulantGram_eq_autocorr, h, e]

theorem row_sum_sq_eq_sum_autocorr (c : Fin n → Int) :
    rowSum n c * rowSum n c = sum n (fun d => autocorr n c d.val) := by
  unfold rowSum autocorr
  rw [sumSwap (fun d j => c j * c (shift j d.val)), ← sumRight]
  apply sumEq
  intro j
  rw [sumScale]
  apply congrArg
  symm
  apply Eq.trans _ (reindex (plusBij j) c)
  exact sumEq fun i => congrArg c (plusComm j i)

theorem ryser_row_sum_sq (h : IsRealCirculantHadamard n c) :
    rowSum n c * rowSum n c = n := by
  rw [row_sum_sq_eq_sum_autocorr]
  apply Eq.trans _ (sumSpike (origin h.1) n)
  apply sumEq
  intro i
  change autocorr n c i.val = if i.val = 0 then (n : Int) else 0
  cases Nat.eq_zero_or_pos i.val with
  | inl e => rw [e, ite_eq_left rfl, h.2.2.1]
  | inr e => rw [ite_eq_right (Nat.ne_of_gt e), h.2.2.2 _ e i.isLt]

theorem absProduct (x y : Int) : (x*y).natAbs = x.natAbs*y.natAbs := by
  have e (a : Nat) : (Int.negOfNat a).natAbs = a := by cases a <;> rfl
  cases x <;> cases y
  case ofNat.negSucc a b => exact e (a*(b+1))
  case negSucc.ofNat a b => exact e ((a+1)*b)
  all_goals rfl

theorem ryser_order_is_square (h : IsRealCirculantHadamard n c) : ∃ m : Nat, n = m*m :=
  ⟨(rowSum n c).natAbs, (congrArg Int.natAbs (ryser_row_sum_sq h).symm).trans (absProduct _ _)⟩

def posCount (c : Fin n → Int) := sum n (fun i => if c i = 1 then 1 else 0)
def negCount (c : Fin n → Int) := sum n (fun i => if c i = -1 then 1 else 0)

def env2 (x y : Int) : Env := fun i => if i = 0 then x else y
open Expr (var lit)

theorem balanceAlg (x y : Int) :
    2*x = (x+y)+(x-y) ∧ 4*x*y = (x+y)*(x+y) - (x-y)*(x-y) := by
  exact ⟨Expr.identity (env2 x y) (lit 2*(var 0)) (((var 0)+(var 1))+((var 0)-(var 1))) (by decide +kernel),
    Expr.identity (env2 x y) (lit 4*(var 0)*(var 1)) (((var 0)+(var 1))*((var 0)+(var 1))-((var 0)-(var 1))*((var 0)-(var 1))) (by decide +kernel)⟩

theorem subDef {x y : Int} : x-y = x + -y := rfl

theorem shift_weight_balance (h : IsRealCirculantHadamard n c) :
    posCount c + negCount c = n ∧ posCount c - negCount c = rowSum n c ∧
    2*posCount c = n + rowSum n c ∧ 4*posCount c*negCount c = (n : Int)*(n-1) := by
  have a : posCount c + negCount c = n := by
    unfold posCount negCount
    rw [← sumAdd]
    apply Eq.trans _ ((sumConst n 1).trans (mulOne _))
    apply sumEq
    intro i
    cases h.2.1 i with
    | inl e => rw [e]; rfl
    | inr e => rw [e]; rfl
  have b : posCount c - negCount c = rowSum n c := by
    unfold posCount negCount
    rw [← sumSub]
    apply sumEq
    intro i
    cases h.2.1 i with
    | inl e => rw [e]; rfl
    | inr e => rw [e]; rfl
  have t := balanceAlg (posCount c) (negCount c)
  rw [a,b,ryser_row_sum_sq h] at t
  refine ⟨a,b,t.1,?_⟩
  rw [t.2, subDef, subDef, mulAdd, mulNeg, mulOne]

theorem pairFour {x y : Int} (hx : IsPmOne x) (hy : IsPmOne y) :
    1-x-y+x*y = 4*((if x = -1 then (1 : Int) else 0)*(if y = -1 then 1 else 0)) := by
  cases hx <;> cases hy <;> subst x <;> subst y <;> rfl

theorem autocorr_one_mod_four (_hn : 1 ≤ n) (h : ∀ j, IsPmOne (c j)) :
    (4 : Int) ∣ (n - 2*rowSum n c + autocorr n c 1) := by
  let f := fun j => if c j = -1 then (1 : Int) else 0
  refine ⟨sum n (fun j => f j * f (shift j 1)), ?_⟩
  have e := sumEq fun i => pairFour (h i) (h (shift i 1))
  rw [sumAdd, sumSub, sumSub, sumConst, mulOne, sumShift, sumScale] at e
  have t (x y : Int) : x-2*y = x-y-y :=
    Expr.identity (env2 x y) (var 0-lit 2*var 1) (var 0-var 1-var 1) (by decide +kernel)
  rw [t]
  exact e

theorem ryser_row_sum_even_of_gt_one (hn : 1 < n) (h : IsRealCirculantHadamard n c) :
    (2 : Int) ∣ rowSum n c := by
  obtain ⟨w,hw⟩ := autocorr_one_mod_four h.1 h.2.1
  rw [h.2.2.2 1 (Nat.le_refl _) hn, addZero] at hw
  have g : (n : Int) = 2*(2*w+rowSum n c) := by
    rw [mulAdd, ← mulAssoc, ← show (4 : Int) = 2*2 from rfl, ← hw,
        subDef, addAssoc, negCancel, addZero]
  have e := congrArg Int.natAbs ((ryser_row_sum_sq h).trans g)
  rw [absProduct, absProduct] at e
  let a := (rowSum n c).natAbs
  have u : (a%2*(a%2))%2 = 0 := by
    rw [mulMod (by decide : 0 < 2), Nat.mul_comm, mulMod (by decide : 0 < 2)]
    exact (congrArg (fun k => k%2) e).trans (periodZero (by decide : 0 < 2) _)
  have z : a%2 = 0 := by
    generalize ea : a%2 = r at u ⊢
    have hr := Nat.mod_lt a (by decide : 0 < 2)
    rw [ea] at hr
    cases r with
    | zero => rfl
    | succ r =>
      have er := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hr))
      rw [er] at u
      contradiction
  have k := division (by decide : 0 < 2) a
  rw [z, Nat.add_zero] at k
  have ev (x : Int) (t : Nat) (ht : 2*t = x.natAbs) : (2 : Int) ∣ x := by
    cases x with
    | ofNat b => exact ⟨↑t, congrArg Int.ofNat ht.symm⟩
    | negSucc b =>
      refine ⟨-(↑t : Int), ?_⟩
      rw [mulNeg]
      exact congrArg (fun j : Nat => -(j : Int)) ht.symm
  exact ev _ _ k

theorem ryser_four_dvd_of_gt_one (hn : 1 < n) (h : IsRealCirculantHadamard n c) : 4 ∣ n := by
  obtain ⟨t,ht⟩ := ryser_row_sum_even_of_gt_one hn h
  have e := ryser_row_sum_sq h
  rw [ht, mulAssoc, mulSwap t, ← mulAssoc] at e
  exact ⟨(t*t).natAbs, (congrArg Int.natAbs e.symm).trans (absProduct 4 (t*t))⟩

theorem ryser_four_times_sq_barrier (hn : 1 < n) (h : IsRealCirculantHadamard n c) :
    ∃ k : Nat, 1 ≤ k ∧ n = 4*k*k := by
  obtain ⟨t,ht⟩ := ryser_row_sum_even_of_gt_one hn h
  have e := ryser_row_sum_sq h
  rw [ht, mulAssoc, mulSwap t, ← mulAssoc, ← mulAssoc] at e
  have a := congrArg Int.natAbs e.symm
  rw [absProduct, absProduct] at a
  refine ⟨t.natAbs, ?_, a⟩
  cases Nat.eq_zero_or_pos t.natAbs with
  | inr b => exact b
  | inl b =>
    rw [b, Nat.mul_zero] at a
    exact False.elim (Nat.not_le_of_lt h.1 (Nat.le_of_eq a))

def RealExists (n : Nat) := ∃ c, IsRealCirculantHadamard n c

theorem no_real_circulant_hadamard_odd_gt_one (hn : 1 < n) (ho : n%2 = 1) : ¬ RealExists n := by
  rintro ⟨c,h⟩
  obtain ⟨k,hk⟩ := ryser_four_dvd_of_gt_one hn h
  have e : n = 2*(2*k) := hk.trans (nAssoc 2 2 k)
  rw [e, periodZero (by decide : 0 < 2)] at ho
  contradiction

theorem no_real_circulant_hadamard_not_four_dvd (hn : 1 < n) (hd : ¬4 ∣ n) : ¬ RealExists n :=
  fun ⟨_,h⟩ => hd (ryser_four_dvd_of_gt_one hn h)

theorem no_real_circulant_hadamard_non_square (hs : ¬∃ k : Nat, n = k*k) : ¬ RealExists n :=
  fun ⟨_,h⟩ => hs (ryser_order_is_square h)

theorem excludedResidue (hn : 1 < n) (h : n%4 ≠ 0) : ¬ RealExists n := by
  apply no_real_circulant_hadamard_not_four_dvd hn
  rintro ⟨k,e⟩
  exact h ((congrArg (fun j => j%4) e).trans (periodZero (by decide : 0 < 4) k))

theorem squareGap (a : Nat) (lo : a*a < n) (hi : n < (a+1)*(a+1)) : ¬ RealExists n := by
  apply no_real_circulant_hadamard_non_square
  rintro ⟨k,e⟩
  rw [e] at lo hi
  cases Nat.lt_or_ge a k with
  | inl h => exact Nat.not_le_of_lt hi (Nat.mul_le_mul h h)
  | inr h => exact Nat.not_le_of_lt lo (Nat.mul_le_mul h h)

theorem no_circulant_hadamard_2 : ¬ RealExists 2 :=
  excludedResidue (by decide) (by decide)

theorem no_circulant_hadamard_3 : ¬ RealExists 3 :=
  excludedResidue (by decide) (by decide)

theorem no_circulant_hadamard_5 : ¬ RealExists 5 :=
  excludedResidue (by decide) (by decide)

theorem no_circulant_hadamard_6 : ¬ RealExists 6 :=
  excludedResidue (by decide) (by decide)

theorem no_circulant_hadamard_7 : ¬ RealExists 7 :=
  excludedResidue (by decide) (by decide)

theorem no_circulant_hadamard_8 : ¬ RealExists 8 :=
  squareGap 2 (by decide) (by decide)

theorem no_circulant_hadamard_9 : ¬ RealExists 9 :=
  excludedResidue (by decide) (by decide)

theorem no_circulant_hadamard_10 : ¬ RealExists 10 :=
  excludedResidue (by decide) (by decide)

theorem no_circulant_hadamard_11 : ¬ RealExists 11 :=
  excludedResidue (by decide) (by decide)

theorem no_circulant_hadamard_12 : ¬ RealExists 12 :=
  squareGap 3 (by decide) (by decide)

theorem no_circulant_hadamard_13 : ¬ RealExists 13 :=
  excludedResidue (by decide) (by decide)

theorem no_circulant_hadamard_14 : ¬ RealExists 14 :=
  excludedResidue (by decide) (by decide)

theorem no_circulant_hadamard_15 : ¬ RealExists 15 :=
  excludedResidue (by decide) (by decide)

def realFour (j : Fin 4) : Int := if j.val = 0 then -1 else 1

theorem realWitness (hn : 1 ≤ n) (hc : ∀ j, IsPmOne (c j))
    (e : ∀ d : Fin n, 1 ≤ d.val → autocorr n c d.val = 0) :
    IsRealCirculantHadamard n c :=
  ⟨hn,hc,autocorr_zero_eq_n hc,fun d hd lt => e ⟨d,lt⟩ hd⟩

def finAll : (m : Nat) → (P : Fin m → Prop) → DecidablePred P → Decidable (∀ i, P i)
  | 0, _, _ => .isTrue (fun i => Fin.elim0 i)
  | m+1, P, u =>
    match u ⟨0,Nat.zero_lt_succ m⟩, finAll m (fun i => P i.succ) (fun i => u i.succ) with
    | .isTrue h, .isTrue t => .isTrue (fun
      | ⟨0,_⟩ => h
      | ⟨a+1,ha⟩ => t ⟨a,Nat.lt_of_succ_lt_succ ha⟩)
    | .isFalse h, _ => .isFalse (fun g => h (g _))
    | _, .isFalse t => .isFalse (fun g => t (fun i => g i.succ))

local instance (P : Fin n → Prop) [u : DecidablePred P] : Decidable (∀ i, P i) :=
  finAll n P u

theorem circulant_hadamard_exists_1 : RealExists 1 :=
  ⟨fun _ => 1, realWitness (by decide) (by decide +kernel) (by decide +kernel)⟩

theorem circulant_hadamard_exists_4 : RealExists 4 :=
  ⟨realFour, realWitness (by decide) (by decide +kernel) (by decide +kernel)⟩

/- The Gaussian alphabet. -/
structure GaussInt where
  re : Int
  im : Int

instance : Add GaussInt := ⟨fun x y => ⟨x.re+y.re,x.im+y.im⟩⟩
instance : Neg GaussInt := ⟨fun x => ⟨-x.re,-x.im⟩⟩
instance : Mul GaussInt :=
  ⟨fun x y => ⟨x.re*y.re-x.im*y.im,x.re*y.im+x.im*y.re⟩⟩
instance : OfNat GaussInt 0 := ⟨⟨0,0⟩⟩
instance : OfNat GaussInt 1 := ⟨⟨1,0⟩⟩
def gi : GaussInt := ⟨0,1⟩
def barG (x : GaussInt) : GaussInt := ⟨x.re,-x.im⟩
instance : DecidableEq GaussInt := fun ⟨a,b⟩ ⟨c,d⟩ =>
  match decEq a c, decEq b d with
  | .isTrue h, .isTrue k => .isTrue (by rw [h,k])
  | .isFalse h, _ => .isFalse (fun e => h (congrArg GaussInt.re e))
  | _, .isFalse k => .isFalse (fun e => k (congrArg GaussInt.im e))

abbrev IsGaussUnit (x : GaussInt) := x = 1 ∨ x = -1 ∨ x = gi ∨ x = -gi

def gSum (f : Fin n → GaussInt) : GaussInt :=
  ⟨sum n fun j => (f j).re, sum n fun j => (f j).im⟩

def bh4Autocorr (n : Nat) (c : Fin n → GaussInt) (d : Nat) :=
  gSum fun j => c j * barG (c (shift j d))

def IsBH4Circulant (n : Nat) (c : Fin n → GaussInt) :=
  1 ≤ n ∧ (∀ j, IsGaussUnit (c j)) ∧ bh4Autocorr n c 0 = ⟨n,0⟩ ∧
  ∀ d, 1 ≤ d → d < n → bh4Autocorr n c d = 0

def BH4Exists (n : Nat) := ∃ c, IsBH4Circulant n c
def rowSumRe (c : Fin n → GaussInt) := (gSum c).re
def rowSumIm (c : Fin n → GaussInt) := (gSum c).im

theorem realPart (x y : GaussInt) :
    (x * barG y).re = x.re*y.re + x.im*y.im := by
  change x.re*y.re + -(x.im * -y.im) = _
  rw [mulNeg, negNeg]

theorem bh4_row_sum_norm_sq {w : Fin n → GaussInt} (h : IsBH4Circulant n w) :
    (rowSumRe w)^2 + (rowSumIm w)^2 = n := by
  rw [square, square]
  change rowSum n (fun i => (w i).re) * rowSum n (fun i => (w i).re) +
    rowSum n (fun i => (w i).im) * rowSum n (fun i => (w i).im) = _
  rw [row_sum_sq_eq_sum_autocorr, row_sum_sq_eq_sum_autocorr, ← sumAdd]
  apply Eq.trans _ (sumSpike (origin h.1) n)
  apply sumEq
  intro i
  unfold autocorr
  rw [← sumAdd, ← sumEq (fun j => realPart (w j) (w (shift j i.val)))]
  change (bh4Autocorr n w i.val).re = if i.val = 0 then (n : Int) else 0
  cases Nat.eq_zero_or_pos i.val with
  | inl e => rw [e, ite_eq_left rfl, h.2.2.1]
  | inr e => rw [ite_eq_right (Nat.ne_of_gt e), h.2.2.2 _ e i.isLt]; rfl

theorem absSquare (x : Int) : x^2 = Int.ofNat (x.natAbs*x.natAbs) := by
  rw [square]
  cases x <;> rfl

theorem twoSquaresMod (x y : Nat) : (x*x+y*y)%4 ≠ 3 := by
  have hp : 0 < 4 := by decide
  have small : ∀ a b : Fin 4, (a.val*a.val+b.val*b.val)%4 ≠ 3 := by decide +kernel
  have sq (a : Nat) : (a%4*(a%4))%4 = (a*a)%4 := by
    rw [mulMod hp, Nat.mul_comm, mulMod hp]
  have e := small (res hp x) (res hp y)
  change (x%4*(x%4)+y%4*(y%4))%4 ≠ 3 at e
  rw [← modLeft hp, ← modRight hp, sq, sq, modLeft hp, modRight hp] at e
  exact e

theorem no_bh4_circulant_mod4_eq3 (ho : n%4 = 3) : ¬ BH4Exists n := by
  rintro ⟨w,h⟩
  have e := bh4_row_sum_norm_sq h
  rw [absSquare, absSquare] at e
  have t : (rowSumRe w).natAbs*(rowSumRe w).natAbs +
      (rowSumIm w).natAbs*(rowSumIm w).natAbs = n := congrArg Int.natAbs e
  exact twoSquaresMod _ _ ((congrArg (fun a => a%4) t).trans ho)

def phase4 (e : Nat) : GaussInt :=
  match e%4 with
  | 0 => 1
  | 1 => gi
  | 2 => -1
  | _ => -gi

def frank (j : Fin 16) := phase4 ((j.val/4)*(j.val%4))
def eight (j : Fin 8) := phase4 (match j.val with
  | 2 | 6 => 1
  | 3 | 5 => 2
  | _ => 0)

theorem gaussWitness (w : Fin n → GaussInt) (hn : 1 ≤ n) (hu : ∀ j, IsGaussUnit (w j))
    (hd : bh4Autocorr n w 0 = ⟨n,0⟩)
    (ho : ∀ d : Fin n, 1 ≤ d.val → bh4Autocorr n w d.val = 0) : IsBH4Circulant n w :=
  ⟨hn,hu,hd,fun d hd lt => ho ⟨d,lt⟩ hd⟩

theorem bh4_witness_1 : IsBH4Circulant 1 (fun _ => 1) :=
  gaussWitness (fun _ => 1) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bh4_exists_1 : BH4Exists 1 := ⟨_,bh4_witness_1⟩

theorem bh4_witness_2 : IsBH4Circulant 2 (fun j => phase4 j.val) :=
  gaussWitness (fun j => phase4 j.val) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bh4_exists_2 : BH4Exists 2 := ⟨_,bh4_witness_2⟩

theorem bh4_witness_4 : IsBH4Circulant 4 (fun j => ⟨realFour j,0⟩) :=
  gaussWitness (fun j => ⟨realFour j,0⟩) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bh4_exists_4 : BH4Exists 4 := ⟨_,bh4_witness_4⟩

theorem bh4_witness_4_complex : IsBH4Circulant 4 (fun j => phase4 (if j.val = 3 then 1 else j.val)) :=
  gaussWitness (fun j => phase4 (if j.val = 3 then 1 else j.val)) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bh4_exists_4_complex : BH4Exists 4 := ⟨_,bh4_witness_4_complex⟩

theorem bh4_witness_8 : IsBH4Circulant 8 eight :=
  gaussWitness eight (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bh4_exists_8 : BH4Exists 8 := ⟨_,bh4_witness_8⟩

theorem bh4_witness_16 : IsBH4Circulant 16 frank :=
  gaussWitness frank (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bh4_exists_16 : BH4Exists 16 := ⟨_,bh4_witness_16⟩

theorem bifurcation_order_2 : (¬ RealExists 2) ∧ BH4Exists 2 :=
  ⟨no_circulant_hadamard_2,bh4_exists_2⟩
theorem bifurcation_order_8 : (¬ RealExists 8) ∧ BH4Exists 8 :=
  ⟨no_circulant_hadamard_8,bh4_exists_8⟩

/- Halving a word separates ordinary and twisted correlations. -/
def energy (f : Fin n → Int) := sum n fun i => f i * f i
def lo (i : Fin n) : Fin (n+n) := ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n n)⟩
def hi (i : Fin n) : Fin (n+n) := ⟨n+i.val,Nat.add_lt_add_left i.isLt n⟩
def twist (i : Fin n) (k : Nat) : Int := if i.val+k < n then 1 else -1
def negacyclic (f : Fin n → Int) (k : Nat) :=
  sum n fun i => twist i k * (f i * f (shift i k))

def splitSum (f : Fin (n+n) → Int) (i : Fin n) := f (lo i)+f (hi i)
def splitDiff (f : Fin (n+n) → Int) (i : Fin n) := f (lo i)-f (hi i)

def ix16 (a : Nat) : Fin 16 := res (by decide) a

theorem splitFour (f : Fin 8 → Int) :
    sum 8 f = sum 4 (fun i => f (lo i)) + sum 4 (fun i => f (hi i)) := by
  change f ⟨0,by decide⟩+(f ⟨1,by decide⟩+(f ⟨2,by decide⟩+(f ⟨3,by decide⟩+sum 4 (fun i => f (hi i))))) =
    (f ⟨0,by decide⟩+(f ⟨1,by decide⟩+(f ⟨2,by decide⟩+(f ⟨3,by decide⟩+0)))) + _
  rw [addZero,addAssoc,addAssoc,addAssoc]

theorem splitEight (f : Fin 16 → Int) :
    sum 16 f = sum 8 (fun i => f (lo i)) + sum 8 (fun i => f (hi i)) := by
  change f (ix16 0)+(f (ix16 1)+(f (ix16 2)+(f (ix16 3)+(f (ix16 4)+(f (ix16 5)+(f (ix16 6)+(f (ix16 7)+sum 8 (fun i => f (hi i))))))))) =
    (f (ix16 0)+(f (ix16 1)+(f (ix16 2)+(f (ix16 3)+(f (ix16 4)+(f (ix16 5)+(f (ix16 6)+(f (ix16 7)+0)))))))) + _
  rw [addZero,addAssoc,addAssoc,addAssoc,addAssoc,addAssoc,addAssoc,addAssoc]

abbrev Halves (n : Nat) := ∀ f : Fin (n+n) → Int,
  sum (n+n) f = sum n (fun i => f (lo i)) + sum n (fun i => f (hi i))

abbrev Wrap (n : Nat) := ∀ i k : Fin n,
  (shift (lo i) k.val = lo (shift i k.val) ∧ shift (hi i) k.val = hi (shift i k.val) ∧
   shift (lo i) (k.val+n) = hi (shift i k.val) ∧ shift (hi i) (k.val+n) = lo (shift i k.val) ∧
   twist i k.val = 1) ∨
  (shift (lo i) k.val = hi (shift i k.val) ∧ shift (hi i) k.val = lo (shift i k.val) ∧
   shift (lo i) (k.val+n) = lo (shift i k.val) ∧ shift (hi i) (k.val+n) = hi (shift i k.val) ∧
   twist i k.val = -1)

theorem wrap4 : Wrap 4 := by decide +kernel
theorem wrap8 : Wrap 8 := by decide +kernel

theorem splitCorr (hs : Halves n) (hw : Wrap n) (f : Fin (n+n) → Int) (k : Fin n) :
    autocorr n (splitSum f) k.val = autocorr (n+n) f k.val + autocorr (n+n) f (k.val+n) ∧
    negacyclic (splitDiff f) k.val = autocorr (n+n) f k.val - autocorr (n+n) f (k.val+n) := by
  let eq (i : Fin n) (t : Nat) := f (lo i)*f (shift (lo i) t) + f (hi i)*f (shift (hi i) t)
  have s (t : Nat) : autocorr (n+n) f t = sum n (fun i => eq i t) := by
    unfold autocorr
    rw [hs, ← sumAdd]
  rw [s,s,← sumAdd,← sumSub]
  constructor
  · apply sumEq
    intro i
    unfold splitSum
    dsimp only [eq]
    rcases hw i k with ⟨a,b,c,d,_⟩ | ⟨a,b,c,d,_⟩
    · rw [a,b,c,d,addMul,mulAdd,mulAdd,addComm (f (hi i) * _),shuffle]
    · rw [a,b,c,d,addComm (_ + _) (_ + _),addMul,mulAdd,mulAdd,addComm (f (hi i) * _),shuffle]
  · apply sumEq
    intro i
    have alg (a b c d : Int) : (a-b)*(c-d) = (a*c+b*d)-(a*d+b*c) := by
      change (a + -b)*(c + -d) = _ + -(_ + _)
      rw [addMul,mulAdd,mulAdd,negMul,negMul,mulNeg,mulNeg,negNeg,
          negSum,addComm (-(b*c)),shuffle]
    unfold splitDiff
    dsimp only [eq]
    rcases hw i k with ⟨a,b,c,d,t⟩ | ⟨a,b,c,d,t⟩
    · rw [a,b,c,d,t,oneMul,alg]
    · rw [a,b,c,d,t,negMul,oneMul,alg,subDef,negSum,negNeg,addComm]
      rfl

theorem corr0 (f : Fin n → Int) : autocorr n f 0 = energy f := by
  apply sumEq
  intro i
  rw [show shift i 0 = i from reprFin i]

theorem neg0 (f : Fin n → Int) : negacyclic f 0 = energy f := by
  apply sumEq
  intro i
  unfold twist
  rw [Nat.add_zero,ite_eq_left i.isLt,oneMul,show shift i 0 = i from reprFin i]

def b8 (w : Fin 16 → Int) (i : Fin 8) := splitSum w i / 2
def d8 (w : Fin 16 → Int) (i : Fin 8) := splitDiff w i / 2
abbrev Ternary (x : Int) := x = 0 ∨ IsPmOne x

theorem halfSign {x y : Int} (hx : IsPmOne x) (hy : IsPmOne y) :
    let a := (x+y)/2
    let b := (x-y)/2
    Ternary a ∧ Ternary b ∧ a*b = 0 ∧ a*a+b*b = 1 ∧ x+y = 2*a ∧ x-y = 2*b := by
  cases hx <;> cases hy <;> subst x <;> subst y <;> decide +kernel

theorem doubleProduct {x y a b : Int} (e : x = 2*a) (f : y = 2*b) : x*y = 4*(a*b) := by
  rw [e,f,mulAssoc,mulSwap a,← mulAssoc]
  rfl

theorem fourCancel {a b : Int} (h : 4*a = 4*b) : a = b := by
  have e : 4*(a + -b) = 0 := by rw [mulAdd,mulNeg,h,addComm,negCancel]
  have g := congrArg Int.natAbs e
  rw [absProduct] at g
  have z : (a + -b).natAbs = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left (c := 4) (Nat.le_of_eq g) (by decide))
  have az (x : Int) (hx : x.natAbs = 0) : x = 0 := by
    cases x with
    | ofNat => exact congrArg Int.ofNat hx
    | negSucc k => exact False.elim (nonzeroSucc k hx)
  exact (inverse _ _ (az _ z)).trans (negNeg _)

variable {w : Fin 16 → Int}

theorem split16 (h : IsRealCirculantHadamard 16 w) (k : Fin 8) :
    4*autocorr 8 (b8 w) k.val = autocorr 16 w k.val + autocorr 16 w (k.val+8) ∧
    4*negacyclic (d8 w) k.val = autocorr 16 w k.val - autocorr 16 w (k.val+8) := by
  have t (i : Fin 8) := (halfSign (h.2.1 (lo i)) (h.2.1 (hi i))).2.2.2.2
  have s := splitCorr splitEight wrap8 w k
  rw [← s.1, ← s.2]
  unfold autocorr negacyclic
  rw [← sumScale, ← sumScale]
  constructor
  · exact sumEq fun i => (doubleProduct (t i).1 (t (shift i k.val)).1).symm
  · apply sumEq
    intro i
    rw [mulSwap 4]
    exact congrArg (fun a => twist i k.val * a) (doubleProduct (t i).2 (t (shift i k.val)).2).symm

theorem split16_energy (h : IsRealCirculantHadamard 16 w) :
    energy (b8 w) = 4 ∧ energy (d8 w) = 4 := by
  have e := split16 h ⟨0,by decide⟩
  change 4*autocorr 8 (b8 w) 0 = autocorr 16 w 0 + autocorr 16 w 8 ∧
    4*negacyclic (d8 w) 0 = autocorr 16 w 0 - autocorr 16 w 8 at e
  rw [h.2.2.1,h.2.2.2 8 (by decide) (by decide),corr0,neg0] at e
  exact ⟨fourCancel e.1,fourCancel e.2⟩

theorem split16_vanish (h : IsRealCirculantHadamard 16 w) (k : Nat) (hk : 1 ≤ k) (lt : k < 8) :
    autocorr 8 (b8 w) k = 0 ∧ negacyclic (d8 w) k = 0 := by
  have e := split16 h ⟨k,lt⟩
  have g := h.2.2.2
  have t : k+8 < 16 := Nat.add_lt_add_right lt 8
  change 4*autocorr 8 (b8 w) k = autocorr 16 w k + autocorr 16 w (k+8) ∧
    4*negacyclic (d8 w) k = autocorr 16 w k - autocorr 16 w (k+8) at e
  rw [g k hk (Nat.lt_trans lt (by decide)),g _ (Nat.le_trans hk (Nat.le_add_right _ _)) t] at e
  exact ⟨fourCancel e.1,fourCancel e.2⟩

theorem fold4_energy (h : IsRealCirculantHadamard 16 w) : energy (splitSum (n := 4) (b8 w)) = 4 := by
  have e := (splitCorr splitFour wrap4 (b8 w) ⟨0,by decide⟩).1
  change autocorr 4 (splitSum (n := 4) (b8 w)) 0 = autocorr 8 (b8 w) 0 + autocorr 8 (b8 w) 4 at e
  rw [corr0,corr0,(split16_energy h).1,(split16_vanish h 4 (by decide) (by decide)).1] at e
  exact e

/- Four types of opposite pairs, indexed by 0,1,2,3.
   Their (folded energy, original energy) are (0,0),(1,1),(0,2),(4,2). -/
def kind (x y : Int) : Fin 4 :=
  if x = 0 then (if y = 0 then ⟨0,by decide⟩ else ⟨1,by decide⟩)
  else if y = 0 then ⟨1,by decide⟩ else if x = y then ⟨3,by decide⟩ else ⟨2,by decide⟩

def folded (i : Fin 4) : Int := if i.val = 1 then 1 else if i.val = 3 then 4 else 0
def weight (i : Fin 4) : Int := if i.val = 0 then 0 else if i.val = 1 then 1 else 2

abbrev Axis (x y : Int) := (IsPmOne x ∧ y = 0) ∨ (x = 0 ∧ IsPmOne y)

theorem kindSpec {x y : Int} (hx : Ternary x) (hy : Ternary y) :
    (x+y)*(x+y) = folded (kind x y) ∧ x*x+y*y = weight (kind x y) ∧
    ((kind x y).val = 1 → Axis x y) ∧
    ((kind x y).val = 0 → x = 0 ∧ y = 0) ∧
    ((kind x y).val = 2 ∨ (kind x y).val = 3 → IsPmOne x ∧ IsPmOne y) := by
  rcases hx with h|h|h <;> rcases hy with g|g|g <;> rw [h,g] <;> decide +kernel

set_option synthInstance.maxSize 1024 in
theorem fourKinds : ∀ i j k l : Fin 4,
    folded i+(folded j+(folded k+folded l)) = 4 →
    weight i+(weight j+(weight k+weight l)) = 4 →
    (i.val = 1 ∧ j.val = 1 ∧ k.val = 1 ∧ l.val = 1) ∨
    ((i.val = 0) ∧ (j.val = 0) ∧ (k.val = 2 ∨ k.val = 3) ∧ (l.val = 2 ∨ l.val = 3)) ∨
    ((i.val = 0) ∧ (j.val = 2 ∨ j.val = 3) ∧ (k.val = 0) ∧ (l.val = 2 ∨ l.val = 3)) ∨
    ((i.val = 0) ∧ (j.val = 2 ∨ j.val = 3) ∧ (k.val = 2 ∨ k.val = 3) ∧ (l.val = 0)) ∨
    ((i.val = 2 ∨ i.val = 3) ∧ (j.val = 0) ∧ (k.val = 0) ∧ (l.val = 2 ∨ l.val = 3)) ∨
    ((i.val = 2 ∨ i.val = 3) ∧ (j.val = 0) ∧ (k.val = 2 ∨ k.val = 3) ∧ (l.val = 0)) ∨
    ((i.val = 2 ∨ i.val = 3) ∧ (j.val = 2 ∨ j.val = 3) ∧ (k.val = 0) ∧ (l.val = 0)) := by decide +kernel

theorem edgeParity {x y z t : Int} (u : Axis x y) (v : Axis z t) :
    ∃ a : Int, x*z+y*t = 1+x*x-z*z+2*a := by
  let m := (x*z+y*t-(1+x*x-z*z))/2
  refine ⟨m,?_⟩
  unfold m
  rcases u with ⟨h|h,g⟩|⟨g,h|h⟩ <;> rcases v with ⟨s|s,r⟩|⟨r,s|s⟩ <;>
    rw [h,g,s,r] <;> decide +kernel

theorem axisFlip {x y : Int} (u : Axis x y) : Axis y x := by
  rcases u with ⟨a,b⟩|⟨a,b⟩
  · exact .inr ⟨b,a⟩
  · exact .inl ⟨b,a⟩

theorem axisSq {x y : Int} (u : Axis x y) : y*y = 1-x*x := by
  rcases u with ⟨h|h,g⟩|⟨g,h|h⟩ <;> rw [h,g] <;> decide +kernel

def env : List Int → Env
  | .nil, _ => 0
  | x::_, 0 => x
  | _::xs, n+1 => env xs n

theorem telescope (x y z t a b c d : Int) :
    (1+x-y+2*a)+((1+y-z+2*b)+((1+z-t+2*c)+(1+t-(1-x)+2*d))) =
      1+2*(1+x+a+b+c+d) :=
  Expr.identity (env [x,y,z,t,a,b,c,d])
    ((lit 1+var 0-var 1+lit 2*var 4)+((lit 1+var 1-var 2+lit 2*var 5)+
     ((lit 1+var 2-var 3+lit 2*var 6)+(lit 1+var 3-(lit 1-var 0)+lit 2*var 7))))
    (lit 1+lit 2*(lit 1+var 0+var 4+var 5+var 6+var 7)) (by decide +kernel)

def ix8 (a : Nat) : Fin 8 := res (by decide) a

theorem oddCycle (b : Fin 8 → Int) (u : Axis (b (ix8 0)) (b (ix8 4))) (v : Axis (b (ix8 1)) (b (ix8 5)))
    (s : Axis (b (ix8 2)) (b (ix8 6))) (t : Axis (b (ix8 3)) (b (ix8 7))) :
    ∃ a : Int, autocorr 8 b 1 = 1+2*a := by
  obtain ⟨a,ha⟩ := edgeParity u v
  obtain ⟨e,he⟩ := edgeParity v s
  obtain ⟨g,hg⟩ := edgeParity s t
  obtain ⟨j,hj⟩ := edgeParity t (axisFlip u)
  rw [axisSq u] at hj
  refine ⟨1+b (ix8 0)*b (ix8 0)+a+e+g+j,?_⟩
  unfold autocorr
  rw [splitFour, ← sumAdd]
  change b (ix8 0)*b (ix8 1)+b (ix8 4)*b (ix8 5)+(b (ix8 1)*b (ix8 2)+b (ix8 5)*b (ix8 6)+(b (ix8 2)*b (ix8 3)+b (ix8 6)*b (ix8 7)+(b (ix8 3)*b (ix8 4)+b (ix8 7)*b (ix8 0)+0))) = _
  rw [addZero,ha,he,hg,hj,telescope]

theorem oddNotZero (a : Int) : 1+2*a ≠ 0 := by
  intro h
  have e := congrArg Int.natAbs (inverse _ _ ((addComm _ _).trans h))
  rw [absProduct] at e
  have g : 2*a.natAbs = 1 := e
  have t := congrArg (fun n => n%2) g
  rw [periodZero (by decide : 0 < 2)] at t
  contradiction

theorem fourSigns {a b c d : Int} (ha : IsPmOne a) (hb : IsPmOne b)
    (hc : IsPmOne c) (hd : IsPmOne d) :
    a*b+(b*c+(c*d+ -(d*a))) ≠ 0 ∧
    (a*b+c*d = 0 → a*b*c*d = -1) ∧ (b*c+ -(d*a) = 0 → a*b*c*d = 1) ∧
    (-(d*a)+b*c = 0 → a*b*c*d = 1) := by
  cases ha <;> cases hb <;> cases hc <;> cases hd <;>
    subst a <;> subst b <;> subst c <;> subst d <;> decide +kernel

/- The six possible supports for the twisted part. -/
theorem negForm1 (d : Fin 8 → Int) :
    negacyclic d 1 = (d (ix8 0)*d (ix8 1)) + ((d (ix8 1)*d (ix8 2)) + ((d (ix8 2)*d (ix8 3)) + ((d (ix8 3)*d (ix8 4)) + ((d (ix8 4)*d (ix8 5)) + ((d (ix8 5)*d (ix8 6)) + ((d (ix8 6)*d (ix8 7)) + (-(d (ix8 7)*d (ix8 0)) + (0)))))))) := by
  change 1*(d (ix8 0)*d (ix8 1)) + (1*(d (ix8 1)*d (ix8 2)) + (1*(d (ix8 2)*d (ix8 3)) + (1*(d (ix8 3)*d (ix8 4)) + (1*(d (ix8 4)*d (ix8 5)) + (1*(d (ix8 5)*d (ix8 6)) + (1*(d (ix8 6)*d (ix8 7)) + ((-1)*(d (ix8 7)*d (ix8 0)) + (0)))))))) = _
  repeat first | rw [negMul] | rw [oneMul]

theorem negForm2 (d : Fin 8 → Int) :
    negacyclic d 2 = (d (ix8 0)*d (ix8 2)) + ((d (ix8 1)*d (ix8 3)) + ((d (ix8 2)*d (ix8 4)) + ((d (ix8 3)*d (ix8 5)) + ((d (ix8 4)*d (ix8 6)) + ((d (ix8 5)*d (ix8 7)) + (-(d (ix8 6)*d (ix8 0)) + (-(d (ix8 7)*d (ix8 1)) + (0)))))))) := by
  change 1*(d (ix8 0)*d (ix8 2)) + (1*(d (ix8 1)*d (ix8 3)) + (1*(d (ix8 2)*d (ix8 4)) + (1*(d (ix8 3)*d (ix8 5)) + (1*(d (ix8 4)*d (ix8 6)) + (1*(d (ix8 5)*d (ix8 7)) + ((-1)*(d (ix8 6)*d (ix8 0)) + ((-1)*(d (ix8 7)*d (ix8 1)) + (0)))))))) = _
  repeat first | rw [negMul] | rw [oneMul]

theorem negForm3 (d : Fin 8 → Int) :
    negacyclic d 3 = (d (ix8 0)*d (ix8 3)) + ((d (ix8 1)*d (ix8 4)) + ((d (ix8 2)*d (ix8 5)) + ((d (ix8 3)*d (ix8 6)) + ((d (ix8 4)*d (ix8 7)) + (-(d (ix8 5)*d (ix8 0)) + (-(d (ix8 6)*d (ix8 1)) + (-(d (ix8 7)*d (ix8 2)) + (0)))))))) := by
  change 1*(d (ix8 0)*d (ix8 3)) + (1*(d (ix8 1)*d (ix8 4)) + (1*(d (ix8 2)*d (ix8 5)) + (1*(d (ix8 3)*d (ix8 6)) + (1*(d (ix8 4)*d (ix8 7)) + ((-1)*(d (ix8 5)*d (ix8 0)) + ((-1)*(d (ix8 6)*d (ix8 1)) + ((-1)*(d (ix8 7)*d (ix8 2)) + (0)))))))) = _
  repeat first | rw [negMul] | rw [oneMul]

theorem support01 (d : Fin 8 → Int)
    (u : IsPmOne (d (ix8 0)) ∧ IsPmOne (d (ix8 4))) (v : IsPmOne (d (ix8 1)) ∧ IsPmOne (d (ix8 5)))
    (x : d (ix8 2) = 0 ∧ d (ix8 6) = 0) (y : d (ix8 3) = 0 ∧ d (ix8 7) = 0)
    (h : ∀ k, 1 ≤ k → k < 8 → negacyclic d k = 0) : False := by
  have t := fourSigns u.1 v.1 u.2 v.2
  have a := h 1 (by decide) (by decide)
  rw [negForm1,x.1,x.2,y.1,y.2] at a
  simp only [zeroMul,mulZero,addZero,zeroAdd,show -(0 : Int) = 0 from rfl] at a
  have b := h 3 (by decide) (by decide)
  rw [negForm3,x.1,x.2,y.1,y.2] at b
  simp only [zeroMul,mulZero,addZero,zeroAdd,show -(0 : Int) = 0 from rfl] at b
  exact (by decide : (-1 : Int) ≠ 1) ((t.2.1 a).symm.trans (t.2.2.1 b))

theorem support02 (d : Fin 8 → Int)
    (u : IsPmOne (d (ix8 0)) ∧ IsPmOne (d (ix8 4))) (v : IsPmOne (d (ix8 2)) ∧ IsPmOne (d (ix8 6)))
    (x : d (ix8 1) = 0 ∧ d (ix8 5) = 0) (y : d (ix8 3) = 0 ∧ d (ix8 7) = 0)
    (h : ∀ k, 1 ≤ k → k < 8 → negacyclic d k = 0) : False := by
  have t := fourSigns u.1 v.1 u.2 v.2
  have a := h 2 (by decide) (by decide)
  rw [negForm2,x.1,x.2,y.1,y.2] at a
  simp only [mulZero,addZero,zeroAdd,show -(0 : Int) = 0 from rfl] at a
  exact t.1 a

theorem support03 (d : Fin 8 → Int)
    (u : IsPmOne (d (ix8 0)) ∧ IsPmOne (d (ix8 4))) (v : IsPmOne (d (ix8 3)) ∧ IsPmOne (d (ix8 7)))
    (x : d (ix8 1) = 0 ∧ d (ix8 5) = 0) (y : d (ix8 2) = 0 ∧ d (ix8 6) = 0)
    (h : ∀ k, 1 ≤ k → k < 8 → negacyclic d k = 0) : False := by
  have t := fourSigns u.1 v.1 u.2 v.2
  have a := h 3 (by decide) (by decide)
  rw [negForm3,x.1,x.2,y.1,y.2] at a
  simp only [zeroMul,mulZero,addZero,zeroAdd,show -(0 : Int) = 0 from rfl] at a
  have b := h 1 (by decide) (by decide)
  rw [negForm1,x.1,x.2,y.1,y.2] at b
  simp only [zeroMul,mulZero,addZero,zeroAdd] at b
  exact (by decide : (-1 : Int) ≠ 1) ((t.2.1 a).symm.trans (t.2.2.1 b))

theorem support12 (d : Fin 8 → Int)
    (u : IsPmOne (d (ix8 1)) ∧ IsPmOne (d (ix8 5))) (v : IsPmOne (d (ix8 2)) ∧ IsPmOne (d (ix8 6)))
    (x : d (ix8 0) = 0 ∧ d (ix8 4) = 0) (y : d (ix8 3) = 0 ∧ d (ix8 7) = 0)
    (h : ∀ k, 1 ≤ k → k < 8 → negacyclic d k = 0) : False := by
  have t := fourSigns u.1 v.1 u.2 v.2
  have a := h 1 (by decide) (by decide)
  rw [negForm1,x.1,x.2,y.1,y.2] at a
  simp only [zeroMul,mulZero,addZero,zeroAdd,show -(0 : Int) = 0 from rfl] at a
  have b := h 3 (by decide) (by decide)
  rw [negForm3,x.1,x.2,y.1,y.2] at b
  simp only [zeroMul,mulZero,addZero,zeroAdd,show -(0 : Int) = 0 from rfl] at b
  exact (by decide : (-1 : Int) ≠ 1) ((t.2.1 a).symm.trans (t.2.2.1 b))

theorem support13 (d : Fin 8 → Int)
    (u : IsPmOne (d (ix8 1)) ∧ IsPmOne (d (ix8 5))) (v : IsPmOne (d (ix8 3)) ∧ IsPmOne (d (ix8 7)))
    (x : d (ix8 0) = 0 ∧ d (ix8 4) = 0) (y : d (ix8 2) = 0 ∧ d (ix8 6) = 0)
    (h : ∀ k, 1 ≤ k → k < 8 → negacyclic d k = 0) : False := by
  have t := fourSigns u.1 v.1 u.2 v.2
  have a := h 2 (by decide) (by decide)
  rw [negForm2,x.1,x.2,y.1,y.2] at a
  simp only [mulZero,addZero,zeroAdd,show -(0 : Int) = 0 from rfl] at a
  exact t.1 a

theorem support23 (d : Fin 8 → Int)
    (u : IsPmOne (d (ix8 2)) ∧ IsPmOne (d (ix8 6))) (v : IsPmOne (d (ix8 3)) ∧ IsPmOne (d (ix8 7)))
    (x : d (ix8 0) = 0 ∧ d (ix8 4) = 0) (y : d (ix8 1) = 0 ∧ d (ix8 5) = 0)
    (h : ∀ k, 1 ≤ k → k < 8 → negacyclic d k = 0) : False := by
  have t := fourSigns u.1 v.1 u.2 v.2
  have a := h 1 (by decide) (by decide)
  rw [negForm1,x.1,x.2,y.1,y.2] at a
  simp only [zeroMul,mulZero,addZero,zeroAdd,show -(0 : Int) = 0 from rfl] at a
  have b := h 3 (by decide) (by decide)
  rw [negForm3,x.1,x.2,y.1,y.2] at b
  simp only [zeroMul,mulZero,addZero,zeroAdd,show -(0 : Int) = 0 from rfl] at b
  exact (by decide : (-1 : Int) ≠ 1) ((t.2.1 a).symm.trans (t.2.2.1 b))

theorem complementZero {x y : Int} (hy : Ternary y) (e : x*x+y*y = 1) :
    (x = 0 → IsPmOne y) ∧ (IsPmOne x → y = 0) := by
  constructor
  · intro h
    rcases hy with k|k
    · rw [h,k] at e; contradiction
    · exact k
  · intro h
    rcases hy with k|k
    · exact k
    · rw [signSq h,signSq k] at e; contradiction

theorem no_circulant_hadamard_16 : ¬ ∃ c : Fin 16 → Int, IsRealCirculantHadamard 16 c := by
  rintro ⟨c,h⟩
  let b := b8 c
  let d := d8 c
  let tag := fun i : Fin 4 => kind (b (lo i)) (b (hi i))
  have spec (i : Fin 8) := halfSign (h.2.1 (lo i)) (h.2.1 (hi i))
  have comp (i : Fin 8) : (b i = 0 → IsPmOne (d i)) ∧ (IsPmOne (b i) → d i = 0) :=
    complementZero (spec i).2.1 (spec i).2.2.2.1
  have ks (i : Fin 4) := kindSpec (spec (lo i)).1 (spec (hi i)).1
  have unit (i : Fin 4) (e : (tag i).val = 1) : Axis (b (lo i)) (b (hi i)) :=
    (ks i).2.2.1 e
  have full (i : Fin 4) (e : (tag i).val = 0) : IsPmOne (d (lo i)) ∧ IsPmOne (d (hi i)) :=
    ⟨(comp _).1 ((ks i).2.2.2.1 e).1,(comp _).1 ((ks i).2.2.2.1 e).2⟩
  have empty (i : Fin 4) (e : (tag i).val = 2 ∨ (tag i).val = 3) :
      d (lo i) = 0 ∧ d (hi i) = 0 :=
    ⟨(comp _).2 ((ks i).2.2.2.2 e).1,(comp _).2 ((ks i).2.2.2.2 e).2⟩
  have ef : sum 4 (fun i => folded (tag i)) = 4 :=
    (sumEq (f := fun i => folded (tag i)) (g := fun i => splitSum (n := 4) b i * splitSum (n := 4) b i)
      (fun i => (ks i).1.symm)).trans (fold4_energy h)
  have ew : sum 4 (fun i => weight (tag i)) = 4 := by
    have a : energy b = 4 := (split16_energy h).1
    unfold energy at a
    rw [splitFour,← sumAdd] at a
    apply Eq.trans _ a
    exact sumEq fun i => (ks i).2.1.symm
  have nz (k : Nat) (hk : 1 ≤ k) (lt : k < 8) : negacyclic d k = 0 :=
    (split16_vanish h k hk lt).2
  let i0 : Fin 4 := ⟨0,by decide⟩
  let i1 : Fin 4 := ⟨1,by decide⟩
  let i2 : Fin 4 := ⟨2,by decide⟩
  let i3 : Fin 4 := ⟨3,by decide⟩
  change folded (tag i0)+(folded (tag i1)+(folded (tag i2)+(folded (tag i3)+0))) = 4 at ef
  change weight (tag i0)+(weight (tag i1)+(weight (tag i2)+(weight (tag i3)+0))) = 4 at ew
  rw [addZero] at ef ew
  rcases fourKinds _ _ _ _ ef ew with
    ⟨a,e,g,j⟩ | ⟨a,e,g,j⟩ | ⟨a,e,g,j⟩ | ⟨a,e,g,j⟩ | ⟨a,e,g,j⟩ | ⟨a,e,g,j⟩ | ⟨a,e,g,j⟩
  · obtain ⟨v,hv⟩ := oddCycle b (unit i0 a) (unit i1 e) (unit i2 g) (unit i3 j)
    exact oddNotZero v (hv.symm.trans (split16_vanish h 1 (by decide) (by decide)).1)
  · exact support01 d (full i0 a) (full i1 e) (empty i2 g) (empty i3 j) nz
  · exact support02 d (full i0 a) (full i2 g) (empty i1 e) (empty i3 j) nz
  · exact support03 d (full i0 a) (full i3 j) (empty i1 e) (empty i2 g) nz
  · exact support12 d (full i1 e) (full i2 g) (empty i0 a) (empty i3 j) nz
  · exact support13 d (full i1 e) (full i3 j) (empty i0 a) (empty i2 g) nz
  · exact support23 d (full i2 g) (full i3 j) (empty i0 a) (empty i1 e) nz

theorem real_candidates_through_36 (h : IsRealCirculantHadamard n c) (hn : n ≤ 36) :
    n = 1 ∨ n = 4 ∨ n = 36 := by
  cases Nat.eq_or_lt_of_le h.1 with
  | inl e => exact .inl e.symm
  | inr gt =>
    obtain ⟨k,hk,e⟩ := ryser_four_times_sq_barrier gt h
    have bound : k < 4 := by
      apply Nat.lt_of_not_ge
      intro ge
      have t : 4*4*4 ≤ 4*k*k := Nat.mul_le_mul (Nat.mul_le_mul_left 4 ge) ge
      rw [← e] at t
      exact (by decide : ¬ 4*4*4 ≤ 36) (Nat.le_trans t hn)
    have small : ∀ i : Fin 4, 1 ≤ i.val → 4*i.val*i.val = 4 ∨
        4*i.val*i.val = 16 ∨ 4*i.val*i.val = 36 := by decide +kernel
    rcases small ⟨k,bound⟩ hk with a|a|a
    · exact .inr (.inl (e.trans a))
    · have g : n = 16 := e.trans a
      clear e; subst n
      exact False.elim (no_circulant_hadamard_16 ⟨c,h⟩)
    · exact .inr (.inr (e.trans a))

theorem bifurcation_order_16 : (¬ RealExists 16) ∧ BH4Exists 16 :=
  ⟨no_circulant_hadamard_16,bh4_exists_16⟩

/- Cyclotomic certificates. Use y = x^6 in each residue class modulo six. -/
def power (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => power x n*x

theorem powerAdd (x : Int) (m n : Nat) : power x (m+n) = power x m * power x n := by
  induction n with
  | zero => exact (mulOne _).symm
  | succ n ih => rw [Nat.add_succ,power,ih,power,mulAssoc]

theorem phi16_factor (x : Int) : (power x 8-1)*(power x 8+1) = power x 16-1 := by
  rw [show power x 16 = _ from powerAdd x 8 8]
  exact Expr.identity (env [power x 8]) ((var 0-lit 1)*(var 0+lit 1))
    (var 0*var 0-lit 1) (by decide +kernel)

theorem phi36_factor (x : Int) :
    (power x 12-power x 6+1)*(power x 24+power x 18-power x 6-1) = power x 36-1 := by
  rw [show power x 36 = _ from powerAdd x 24 12,show power x 24 = _ from powerAdd x 12 12,
    show power x 18 = _ from powerAdd x 12 6,show power x 12 = _ from powerAdd x 6 6]
  let a := var 0
  let b := a*a
  exact Expr.identity (env [power x 6])
    ((b-a+lit 1)*(b*b+b*a-a-lit 1)) (b*b*b-lit 1) (by decide +kernel)

theorem turyn_congruences : 2^3%9 = 8 ∧ 3^1%4 = 3 := by decide

def red16 (c : Fin 16 → Int) (r : Fin 8) := splitDiff c r
def block (c : Fin 36 → Int) (r : Fin 6) (k : Nat) := c (res (by decide) (r.val+6*k))
def redA (c : Fin 36 → Int) (r : Fin 6) :=
  block c r 0 - block c r 2 - block c r 3 + block c r 5
def redB (c : Fin 36 → Int) (r : Fin 6) :=
  block c r 1 + block c r 2 - block c r 4 - block c r 5

theorem phi16_reduce (c : Fin 16 → Int) (r : Fin 8) (x : Int) :
    c (lo r)+c (hi r)*power x 8 = red16 c r + c (hi r)*(power x 8+1) :=
  Expr.identity (env [c (lo r),c (hi r),power x 8])
    (var 0+var 1*var 2) (var 0-var 1+var 1*(var 2+lit 1)) (by decide +kernel)

def horner6 {R : Type} [Add R] [Mul R] (a b c d e f y : R) :=
  a+y*(b+y*(c+y*(d+y*(e+y*f))))

def quotient36 {R : Type} [Add R] [Mul R] [Sub R] (c d e f y : R) :=
  (c+d-f)+y*((d+e)+y*((e+f)+y*f))

theorem phi36_reduce (c : Fin 36 → Int) (r : Fin 6) (y : Int) :
    let v := block c r
    horner6 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) y =
      redA c r+y*redB c r+(y*y-y+1)*quotient36 (v 2) (v 3) (v 4) (v 5) y := by
  let v := block c r
  exact Expr.identity (env [v 0,v 1,v 2,v 3,v 4,v 5,y])
    (horner6 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
    ((var 0-var 2-var 3+var 5)+var 6*(var 1+var 2-var 4-var 5)+
    (var 6*var 6-var 6+lit 1)*quotient36 (var 2) (var 3) (var 4) (var 5) (var 6))
    (by decide +kernel)

theorem phi16_ceiling (h : ∀ i, IsPmOne (w i)) (r : Fin 8) :
    (red16 w r).natAbs ≤ 2 ∧ 2 < 4 := by
  unfold red16 splitDiff
  cases h (lo r) with
  | inl e | inr e => rw [e]; cases h (hi r) with
    | inl g | inr g => rw [g]; decide

theorem signedFour {a b c d : Int} (ha : IsPmOne a) (hb : IsPmOne b)
    (hc : IsPmOne c) (hd : IsPmOne d) :
    (a-b-c+d).natAbs ≤ 4 ∧ (a+b-c-d).natAbs ≤ 4 := by
  cases ha <;> cases hb <;> cases hc <;> cases hd <;>
    subst a <;> subst b <;> subst c <;> subst d <;> decide +kernel

theorem phi36_ceiling {v : Fin 36 → Int} (h : ∀ i, IsPmOne (v i)) (r : Fin 6) :
    (redA v r).natAbs ≤ 4 ∧ (redB v r).natAbs ≤ 4 ∧ 4 < 6 :=
  ⟨(signedFour (h _) (h _) (h _) (h _)).1,(signedFour (h _) (h _) (h _) (h _)).2,by decide⟩

def target (a : Fin n) (s : Int) := fun i => spike a i s
def slot (a : Fin 36) := res (p := 6) (by decide) a.val

theorem monomial16 : ∀ a : Fin 16, ∀ s : Int, IsPmOne s →
    (red16 (target a (4*s)) (res (by decide) a.val)).natAbs = 4 := by
  have t : ∀ a : Fin 16, (red16 (target a 4) (res (by decide) a.val)).natAbs = 4 ∧
      (red16 (target a (-4)) (res (by decide) a.val)).natAbs = 4 := by decide +kernel
  intro a s h
  cases h with
  | inl e => rw [e]; exact (t a).1
  | inr e => rw [e]; exact (t a).2

theorem monomial36 : ∀ a : Fin 36, ∀ s : Int, IsPmOne s →
    (redA (target a (6*s)) (slot a)).natAbs = 6 ∨
    (redB (target a (6*s)) (slot a)).natAbs = 6 := by
  have t : ∀ a : Fin 36,
      ((redA (target a 6) (slot a)).natAbs = 6 ∨ (redB (target a 6) (slot a)).natAbs = 6) ∧
      ((redA (target a (-6)) (slot a)).natAbs = 6 ∨ (redB (target a (-6)) (slot a)).natAbs = 6) :=
    by decide +kernel
  intro a s h
  cases h with
  | inl e => rw [e]; exact (t a).1
  | inr e => rw [e]; exact (t a).2

theorem phi16_excludes (h : ∀ i, IsPmOne (w i)) (a : Fin 16) {s : Int} (hs : IsPmOne s) :
    ¬ ∀ r, red16 w r = red16 (target a (4*s)) r := by
  intro e
  have m := monomial16 a s hs
  rw [← e] at m
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (phi16_ceiling h _).1 (by decide : 2 < 4)) m

theorem phi36_excludes {v : Fin 36 → Int} (h : ∀ i, IsPmOne (v i))
    (a : Fin 36) {s : Int} (hs : IsPmOne s) :
    ¬ ∀ r, redA v r = redA (target a (6*s)) r ∧ redB v r = redB (target a (6*s)) r := by
  intro e
  have m := monomial36 a s hs
  rw [← (e _).1,← (e _).2] at m
  have t := phi36_ceiling h (slot a)
  exact m.elim (Nat.ne_of_lt (Nat.lt_of_le_of_lt t.1 t.2.2))
    (Nat.ne_of_lt (Nat.lt_of_le_of_lt t.2.1 t.2.2))

/- Arithmetic of exponents. Euclidean descent constructs the inverse
   of every nonzero residue without assuming a field structure. -/
def IsPrime (p : Nat) := 1 < p ∧ ∀ a : Nat, a ∣ p → a = 1 ∨ a = p
def IsOddPrime (p : Nat) := IsPrime p ∧ p%2 = 1

def times (i j : Fin p) := res i.pos (i.val*j.val)
def sq (i : Fin p) := times i i
def half (hp : 0 < p) := res hp ((p+1)/2)
def oneR (hp : 0 < p) := res hp 1

theorem plusCancel (i j k : Fin p) (h : plus i j = plus k j) : i = k :=
  (plusBij j).1 _ _ h

theorem oppUnique (i j : Fin p) (h : plus i j = origin i.pos) : i = opp j :=
  plusCancel _ _ _ (h.trans ((plusComm _ _).trans (plusOpp j)).symm)

theorem oppOpp (i : Fin p) : opp (opp i) = i := (oppUnique _ _ (plusOpp i)).symm

theorem oppBij (_hp : 0 < p) : Bijective (opp (p := p)) :=
  ⟨fun i j h => (oppOpp i).symm.trans ((congrArg opp h).trans (oppOpp j)),
    fun j => ⟨opp j,oppOpp j⟩⟩

theorem timesComm (i j : Fin p) : times i j = times j i :=
  finExt (congrArg (fun n => n%p) (Nat.mul_comm i.val j.val))

theorem timesRes (hp : 0 < p) (a b : Nat) :
    times (res hp a) (res hp b) = res hp (a*b) := by
  apply finExt
  change (a%p*(b%p))%p = (a*b)%p
  rw [mulMod hp,Nat.mul_comm,mulMod hp,Nat.mul_comm]

theorem timesAssoc (i j k : Fin p) : times (times i j) k = times i (times j k) := by
  apply finExt
  change ((i.val*j.val)%p*k.val)%p = (i.val*((j.val*k.val)%p))%p
  rw [mulMod i.pos,Nat.mul_comm i.val (_%_),mulMod i.pos,Nat.mul_comm _ i.val,nAssoc]

theorem timesOne (i : Fin p) : times i (oneR i.pos) = i := by
  unfold oneR
  have e := timesRes i.pos i.val 1
  rw [Nat.mul_one,reprFin] at e
  exact e

theorem timesPlus (i j k : Fin p) : times i (plus j k) = plus (times i j) (times i k) := by
  have e := timesRes i.pos i.val (j.val+k.val)
  rw [reprFin,Nat.mul_add,← plusRes i.pos (i.val*j.val)] at e
  exact e

theorem timesZero (i : Fin p) : times i (origin i.pos) = origin i.pos := rfl

theorem timesOpp (i j : Fin p) : times i (opp j) = opp (times i j) := by
  apply oppUnique
  rw [plusComm,← timesPlus,plusOpp,timesZero]

theorem primeInverse (h : IsPrime p) (a : Nat) (ha : 0 < a) (lt : a < p) :
    ∃ b : Fin p, times (res (Nat.lt_trans ha lt) a) b = oneR (Nat.lt_trans ha lt) := by
  have hp := Nat.lt_trans ha lt
  induction a using Nat.strongRecOn with
  | ind a ih =>
    have e := division ha p
    cases Nat.eq_zero_or_pos (p%a) with
    | inl z =>
      rw [z,Nat.add_zero] at e
      cases h.2 a ⟨p/a,e.symm⟩ with
      | inl g =>
        refine ⟨oneR hp,?_⟩
        rw [timesOne]
        exact congrArg (res hp) g
      | inr g => exact False.elim (Nat.ne_of_lt lt g)
    | inr pos =>
      have r := Nat.mod_lt p ha
      obtain ⟨v,hv⟩ := ih _ r pos (Nat.lt_trans r lt)
      have t : res hp (p%a) = times (res hp a) (opp (res hp (p/a))) := by
        rw [timesOpp,timesRes]
        apply oppUnique
        rw [plusComm,plusRes,e]
        exact finExt (dropPeriod hp 0)
      refine ⟨times (opp (res hp (p/a))) v,?_⟩
      rw [← timesAssoc,← t]
      exact hv

theorem bijComp {f g : Fin p → Fin p} (hf : Bijective f) (hg : Bijective g) :
    Bijective (fun i => g (f i)) := by
  constructor
  · exact fun i j e => hf.1 _ _ (hg.1 _ _ e)
  · intro j
    obtain ⟨k,hk⟩ := hg.2 j
    obtain ⟨i,hi⟩ := hf.2 k
    exact ⟨i,(congrArg g hi).trans hk⟩

theorem timesBij {a b : Fin p} (e : times a b = oneR a.pos) :
    Bijective (fun i => times i a) := by
  have u (i : Fin p) : times (times i a) b = i := by rw [timesAssoc,e,timesOne]
  constructor
  · intro i j h
    exact (u i).symm.trans ((congrArg (fun t => times t b) h).trans (u j))
  · intro j
    refine ⟨times j b,?_⟩
    change times (times j b) a = j
    rw [timesAssoc,timesComm b,e,timesOne]

theorem halfDouble (h : IsOddPrime p) (hp : 0 < p) :
    plus (half hp) (half hp) = oneR hp := by
  have e := division (by decide : 0 < 2) p
  rw [h.2] at e
  have t : 2*(p/2+1)+0 = p+1 := by rw [Nat.mul_succ,Nat.add_zero]; exact congrArg Nat.succ e
  have d := (divUnique (by decide : 0 < 2) t).1
  unfold half
  rw [plusRes,d,← show 2*(p/2+1) = (p/2+1)+(p/2+1) by
    rw [Nat.succ_mul,Nat.one_mul],show 2*(p/2+1) = p+1 from t]
  exact finExt (dropPeriod hp 1)

theorem squareShift (i j : Fin p) :
    sq (plus i j) = plus (sq i) (plus (times i (plus j j)) (sq j)) := by
  unfold sq
  rw [timesPlus,timesComm _ i,timesPlus,timesComm (plus i j) j,timesPlus,
    timesComm j i,plusAssoc,timesPlus i j j,plusAssoc]

theorem doubleBij (h : IsOddPrime p) (hp : 0 < p) :
    Bijective (fun i : Fin p => plus i i) := by
  have b : times (plus (oneR hp) (oneR hp)) (half hp) = oneR hp := by
    rw [timesComm,timesPlus,timesOne,halfDouble h]
  have t (i : Fin p) : plus i i = times i (plus (oneR hp) (oneR hp)) := by
    rw [timesPlus,timesOne]
  constructor
  · intro i j e
    exact (timesBij b).1 _ _ ((t i).symm.trans (e.trans (t j)))
  · intro j
    obtain ⟨i,e⟩ := (timesBij b).2 j
    exact ⟨i,(t i).trans e⟩

def phaseDiff (i : Fin p) (d : Nat) := diff (sq i) (sq (shift i d))

theorem quad_phase_diff_bijective (h : IsOddPrime p) (d : Nat) (hd : 1 ≤ d) (lt : d < p) :
    Bijective (fun i : Fin p => phaseDiff i d) := by
  have hp := Nat.lt_trans hd lt
  let j := res hp d
  obtain ⟨v,hv⟩ := primeInverse h.1 d hd lt
  have b := bijComp (bijComp (bijComp (timesBij hv) (doubleBij h hp)) (plusBij (sq j))) (oppBij hp)
  have eq (i : Fin p) : phaseDiff i d =
      opp (plus (plus (times i j) (times i j)) (sq j)) := by
    unfold phaseDiff
    rw [shiftPlus,squareShift,timesPlus]
    apply (diffEq _ _ _).mpr
    rw [plusComm,plusAssoc,plusOpp,plusZero]
  constructor
  · intro i k e
    exact b.1 i k ((eq i).symm.trans (e.trans (eq k)))
  · intro k
    obtain ⟨i,e⟩ := b.2 k
    exact ⟨i,(eq i).trans e⟩

/- Cyclic coefficient vectors. Equalities in the group ring are stated
   coefficient by coefficient. ModPhiEq then kills the constant vector. -/
abbrev CycPoly (p : Nat) := Fin p → Int
def zeroP (p : Nat) : CycPoly p := fun _ => 0
def phiP (p : Nat) : CycPoly p := fun _ => 1
def pAdd (f g : CycPoly p) : CycPoly p := fun r => f r + g r
def pNeg (f : CycPoly p) : CycPoly p := fun r => -f r
def conj (f : CycPoly p) : CycPoly p := fun r => f (opp r)
def conv (f g : CycPoly p) : CycPoly p := fun r => sum p fun i => f i * g (diff r i)
def pSum (f : Fin n → CycPoly p) : CycPoly p := fun r => sum n fun i => f i r
def zetaPow (p e : Nat) : CycPoly p := fun r => if r.val = e%p then 1 else 0
def mono (i : Fin p) : CycPoly p := fun r => spike i r 1
def scalar_mul (n : Nat) (f : CycPoly p) : CycPoly p := fun r => (n : Int)*f r
def scalar (p n : Nat) := scalar_mul n (zetaPow p 0)
def ModPhiEq (p : Nat) (f g : CycPoly p) := ∃ k : Int, ∀ r, f r - g r = k

variable {f g u v : CycPoly p}

theorem modOfEq (e : ∀ r, f r = g r) : ModPhiEq p f g := by
  refine ⟨0,fun r => ?_⟩
  rw [e,subDef,addComm,negCancel]

theorem modRefl (f : CycPoly p) : ModPhiEq p f f := modOfEq fun _ => rfl

theorem modSymm (h : ModPhiEq p f g) : ModPhiEq p g f := by
  obtain ⟨a,ha⟩ := h
  refine ⟨-a,fun i => ?_⟩
  rw [← ha i,subDef,subDef,negSum,negNeg,addComm]

theorem modTrans (a : ModPhiEq p f g) (b : ModPhiEq p g v) : ModPhiEq p f v := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  refine ⟨x+y,fun i => ?_⟩
  rw [← hx i,← hy i,subDef,subDef,subDef,addAssoc,← addAssoc (-(g i)),negCancel,zeroAdd]

theorem modAdd (a : ModPhiEq p f g) (b : ModPhiEq p u v) :
    ModPhiEq p (pAdd f u) (pAdd g v) := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨y,hy⟩ := b
  refine ⟨x+y,fun i => ?_⟩
  unfold pAdd
  rw [← hx i,← hy i,subDef,negSum,shuffle]
  rfl

theorem modNeg (a : ModPhiEq p f g) : ModPhiEq p (pNeg f) (pNeg g) := by
  obtain ⟨x,hx⟩ := a
  refine ⟨-x,fun i => ?_⟩
  unfold pNeg
  rw [← hx i,subDef,subDef,negSum]

theorem modConj (a : ModPhiEq p f g) : ModPhiEq p (conj f) (conj g) := by
  obtain ⟨x,hx⟩ := a
  exact ⟨x,fun i => hx (opp i)⟩

theorem diffInv (r i : Fin p) : diff r (diff r i) = i := by
  apply (diffEq _ _ _).mpr
  rw [plusComm,redo]

theorem diffBij (r : Fin p) : Bijective (diff r) := by
  constructor
  · intro i j e
    exact (diffInv r i).symm.trans ((congrArg (diff r) e).trans (diffInv r j))
  · exact fun j => ⟨diff r j,diffInv r j⟩

theorem convComm (f g : CycPoly p) (r : Fin p) : conv f g r = conv g f r := by
  unfold conv
  rw [← reindex (diffBij r) (fun i => g i*f (diff r i))]
  apply sumEq
  intro i
  rw [diffInv,mulComm]

theorem modMulRight (f : CycPoly p) (a : ModPhiEq p u v) :
    ModPhiEq p (conv f u) (conv f v) := by
  obtain ⟨x,hx⟩ := a
  refine ⟨sum p f*x,fun r => ?_⟩
  unfold conv
  rw [← sumSub,← sumRight]
  apply sumEq
  intro i
  rw [← hx (diff r i),subDef,subDef,mulAdd,mulNeg]

theorem modMul (a : ModPhiEq p f g) (b : ModPhiEq p u v) :
    ModPhiEq p (conv f u) (conv g v) :=
  modTrans (modMulRight f b) (modTrans (modOfEq (convComm f v))
    (modTrans (modMulRight v a) (modOfEq (convComm v g))))

theorem modPhiZero (p : Nat) : ModPhiEq p (phiP p) (zeroP p) := ⟨1,fun _ => rfl⟩

theorem convMono (a : Fin p) (f : CycPoly p) (r : Fin p) :
    conv (mono a) f r = f (diff r a) := by
  apply Eq.trans _ (sumSpike a _)
  apply sumEq
  intro i
  unfold mono spike
  cases Nat.decEq i.val a.val with
  | isTrue e => rw [finExt e,ite_eq_left rfl,ite_eq_left rfl,oneMul]
  | isFalse e => rw [ite_eq_right e,ite_eq_right e,zeroMul]

theorem zeta_phiP (a : Nat) (r : Fin p) : conv (zetaPow p a) (phiP p) r = phiP p r :=
  convMono (res r.pos a) (phiP p) r

theorem monoMul (a b r : Fin p) : conv (mono a) (mono b) r = mono (plus a b) r := by
  rw [convMono]
  unfold mono spike
  have t : (diff r a).val = b.val ↔ r.val = (plus a b).val := by
    rw [plusComm a]
    exact ⟨fun e => congrArg Fin.val ((diffEq r a b).mp (finExt e)),
      fun e => congrArg Fin.val ((diffEq r a b).mpr (finExt e))⟩
  cases Nat.decEq (diff r a).val b.val with
  | isTrue e => rw [ite_eq_left e,ite_eq_left (t.mp e)]
  | isFalse h => rw [ite_eq_right h,ite_eq_right (fun e => h (t.mpr e))]

theorem monoStar (a b r : Fin p) : conv (mono a) (conj (mono b)) r = mono (diff a b) r := by
  rw [convMono]
  unfold conj mono spike
  have eq : (opp (diff r a)).val = b.val ↔ r.val = (diff a b).val := by
    constructor
    · intro e
      have t := congrArg opp (finExt e)
      rw [oppOpp] at t
      exact congrArg Fin.val (((diffEq r a _).mp t).trans (plusComm _ _))
    · intro e
      have t : r = plus (opp b) a := (finExt e).trans (plusComm _ _)
      exact congrArg Fin.val ((congrArg opp ((diffEq _ _ _).mpr t)).trans (oppOpp b))
  cases Nat.decEq (opp (diff r a)).val b.val with
  | isTrue e => rw [ite_eq_left e,ite_eq_left (eq.mp e)]
  | isFalse h => rw [ite_eq_right h,ite_eq_right (fun e => h (eq.mpr e))]

def quadChirp (p : Nat) (i : Fin p) := zetaPow p ((i.val*i.val)%p)
def cycAutocorr (p : Nat) (c : Fin p → CycPoly p) (d : Nat) :=
  pSum fun i => conv (c i) (conj (c (shift i d)))
def cycNormSq (p : Nat) (f : CycPoly p) := conv f (conj f)
def cycGram (p : Nat) (c : Fin p → CycPoly p) (a b : Fin p) :=
  pSum fun i => conv (c (diff i a)) (conj (c (diff i b)))

theorem chirpMono (j r : Fin p) : quadChirp p j r = mono (sq j) r := by
  unfold quadChirp zetaPow
  rw [modSmall (Nat.mod_lt _ j.pos)]
  rfl

theorem chirpProduct (i j r : Fin p) :
    conv (quadChirp p i) (conj (quadChirp p j)) r = mono (diff (sq i) (sq j)) r := by
  apply Eq.trans _ (monoStar (sq i) (sq j) r)
  apply sumEq
  intro k
  unfold conj
  rw [chirpMono,chirpMono]

theorem chirpCorr (d : Nat) (r : Fin p) :
    cycAutocorr p (quadChirp p) d r = sum p (fun i => mono (phaseDiff i d) r) :=
  sumEq fun i => chirpProduct i _ r

theorem quad_phase_autocorr_offdiag (h : IsOddPrime p) {d : Nat} (hd : 1 ≤ d) (lt : d < p)
    (r : Fin p) : cycAutocorr p (quadChirp p) d r = phiP p r := by
  rw [chirpCorr,reindex (quad_phase_diff_bijective h d hd lt) (fun i => mono i r)]
  apply Eq.trans _ (sumSpike r 1)
  apply sumEq
  intro i
  unfold mono spike
  cases Nat.decEq r.val i.val with
  | isTrue e => rw [e]
  | isFalse e => rw [ite_eq_right e,ite_eq_right (Ne.symm e)]

theorem quad_phase_zero (h : IsOddPrime p) {d : Nat} (hd : 1 ≤ d) (lt : d < p) :
    ModPhiEq p (cycAutocorr p (quadChirp p) d) (zeroP p) :=
  modTrans (modOfEq (quad_phase_autocorr_offdiag h hd lt)) (modPhiZero p)

theorem quad_phase_autocorr_diag (r : Fin p) :
    cycAutocorr p (quadChirp p) 0 r = scalar p p r := by
  rw [chirpCorr]
  apply Eq.trans _ (sumConst p (zetaPow p 0 r))
  apply sumEq
  intro i
  unfold phaseDiff diff
  rw [show shift i 0 = i from reprFin i,plusOpp]
  rfl

theorem quad_phase_gram_orthogonal (h : IsOddPrime p) (a b : Fin p) :
    ModPhiEq p (cycGram p (quadChirp p) a b) (if a = b then scalar p p else zeroP p) := by
  have e : ModPhiEq p (cycGram p (quadChirp p) a b)
      (cycAutocorr p (quadChirp p) (diff a b).val) := by
    apply modOfEq
    intro r
    unfold cycGram cycAutocorr pSum
    rw [← reindex (plusBij a) (fun i => conv (quadChirp p (diff i a))
      (conj (quadChirp p (diff i b))) r)]
    apply sumEq
    intro i
    dsimp only
    rw [undo,shiftVal,diff,plusAssoc]
    rfl
  apply modTrans e
  cases Nat.eq_zero_or_pos (diff a b).val with
  | inl z =>
    rw [z,ite_eq_left ((diffZeroIff a b).mp z)]
    exact modOfEq quad_phase_autocorr_diag
  | inr pos =>
    rw [ite_eq_right (fun g => Nat.ne_of_gt pos ((diffZeroIff a b).mpr g))]
    exact quad_phase_zero h pos (diff a b).isLt

/- Positive Fourier sign. Completing the square rotates the coefficient
   vector of the Gauss sum, before passing to the cyclotomic quotient. -/
def gaussSum (p : Nat) := pSum (quadChirp p)
def dft (c : Fin p → CycPoly p) (k : Fin p) :=
  pSum fun i => conv (c i) (mono (times i k))
def offset (k : Fin p) := times (half k.pos) k
def phaseFactor (k : Fin p) := zetaPow p (p-(sq (offset k)).val)

theorem completeSquare (h : IsOddPrime p) (i k : Fin p) :
    plus (sq i) (times i k) = plus (opp (sq (offset k))) (sq (plus i (offset k))) := by
  have e : plus (offset k) (offset k) = k := by
    unfold offset
    rw [timesComm,← timesPlus,halfDouble h,timesOne]
  rw [squareShift,e,plusComm (opp _),← plusAssoc,plusAssoc _ (sq (offset k)),plusOpp,plusZero]

theorem quad_phase_dft_shift_gauss (h : IsOddPrime p) (k r : Fin p) :
    dft (quadChirp p) k r = conv (phaseFactor k) (gaussSum p) r := by
  let a := opp (sq (offset k))
  change sum p (fun i => conv (quadChirp p i) (mono (times i k)) r) =
    conv (mono a) (gaussSum p) r
  rw [convMono]
  unfold gaussSum pSum
  rw [← reindex (plusBij (offset k)) (fun i => quadChirp p i (diff r a))]
  apply sumEq
  intro i
  rw [chirpMono,← convMono a (mono _) r,monoMul,← completeSquare h]
  apply Eq.trans _ (monoMul (sq i) _ _)
  apply sumEq
  intro j
  rw [chirpMono]

theorem oppDiff (i j : Fin p) : opp (diff i j) = diff j i := by
  symm
  apply oppUnique
  unfold diff
  rw [plusAssoc,← plusAssoc (opp i),plusComm (opp i),plusOpp,plusComm (origin _),plusZero,plusOpp]

theorem normFormula (f : CycPoly p) (r : Fin p) :
    cycNormSq p f r = sum p (fun i => f i*f (diff i r)) := by
  apply sumEq
  intro i
  unfold conj
  rw [oppDiff]

theorem normRotate {a : Fin p} (e : ∀ r, f r = g (diff r a)) (r : Fin p) :
    cycNormSq p f r = cycNormSq p g r := by
  rw [normFormula,normFormula,← reindex (plusBij a) (fun i => f i*f (diff i r))]
  apply sumEq
  intro i
  have t : diff (diff (plus i a) r) a = diff i r := by
    apply (diffEq _ _ _).mpr
    unfold diff
    rw [plusAssoc,plusComm a,plusAssoc]
  rw [e,e,undo,t]

theorem normSum (c : Fin p → CycPoly p) (r : Fin p) :
    cycNormSq p (pSum c) r = sum p (fun d => cycAutocorr p c d.val r) := by
  change sum p (fun i => (sum p fun j => c j i) * (sum p fun k => c k (opp (diff r i)))) =
    sum p (fun d => sum p (fun j => sum p (fun i => c j i*c (shift j d.val) (opp (diff r i)))))
  rw [sumSwap (fun d j => sum p (fun i => c j i*c (shift j d.val) (opp (diff r i))))]
  have t (j : Fin p) :
      sum p (fun d => sum p (fun i => c j i*c (shift j d.val) (opp (diff r i)))) =
      sum p (fun i => c j i * (sum p fun k => c k (opp (diff r i)))) := by
    rw [sumSwap (fun d i => c j i*c (shift j d.val) (opp (diff r i)))]
    apply sumEq
    intro i
    rw [sumScale]
    apply congrArg
    apply Eq.trans _ (reindex (plusBij j) (fun k => c k (opp (diff r i))))
    apply sumEq
    intro d
    rw [shiftVal,plusComm]
  rw [sumEq t,sumSwap (fun j i => c j i * (sum p fun k => c k (opp (diff r i))))]
  exact sumEq fun i => (sumRight _ _).symm

theorem gauss_norm (h : IsOddPrime p) :
    ModPhiEq p (cycNormSq p (gaussSum p)) (scalar p p) := by
  have hp : 0 < p := Nat.lt_trans (by decide) h.1.1
  let z := origin hp
  refine ⟨sum p (fun d => if d.val = 0 then 0 else 1),fun r => ?_⟩
  unfold gaussSum
  rw [normSum,← sumSpike z (scalar p p r),← sumSub]
  apply sumEq
  intro d
  change cycAutocorr p (quadChirp p) d.val r -
    (if d.val = 0 then scalar p p r else 0) = (if d.val = 0 then 0 else 1)
  cases Nat.eq_zero_or_pos d.val with
  | inl e =>
    rw [e,ite_eq_left rfl,ite_eq_left rfl,quad_phase_autocorr_diag,subDef,addComm,negCancel]
  | inr t =>
    rw [ite_eq_right (Nat.ne_of_gt t),ite_eq_right (Nat.ne_of_gt t),
      quad_phase_autocorr_offdiag h t d.isLt]
    rfl

theorem quad_phase_flat_spectrum (h : IsOddPrime p) (k : Fin p) :
    ModPhiEq p (cycNormSq p (dft (quadChirp p) k)) (scalar p p) := by
  have e (r : Fin p) : dft (quadChirp p) k r = gaussSum p (diff r (opp (sq (offset k)))) :=
    (quad_phase_dft_shift_gauss h k r).trans (convMono (opp (sq (offset k))) (gaussSum p) r)
  exact modTrans (modOfEq (normRotate e)) (gauss_norm h)

theorem quad_phase_parseval (h : IsOddPrime p) :
    ModPhiEq p (pSum (fun k => cycNormSq p (dft (quadChirp p) k))) (scalar p (p*p)) := by
  obtain ⟨x,hx⟩ := gauss_norm h
  refine ⟨(p : Int)*x, fun r => ?_⟩
  have e (k : Fin p) : cycNormSq p (dft (quadChirp p) k) r = cycNormSq p (gaussSum p) r :=
    normRotate (a := opp (sq (offset k))) (fun t =>
      (quad_phase_dft_shift_gauss h k t).trans (convMono (opp (sq (offset k))) (gaussSum p) t)) r
  unfold pSum
  rw [sumEq e,sumConst,← hx r,subDef,subDef,mulAdd,mulNeg]
  unfold scalar scalar_mul
  rw [← mulAssoc]
  rfl

theorem even_phase_constant (m : Nat) (_hm : 1 ≤ m) (i : Fin (2*m)) :
    phaseDiff i m = opp (sq (res i.pos m)) := by
  have e : plus (res i.pos m) (res i.pos m) = origin i.pos := by
    rw [plusRes,← show 2*m = m+m by rw [Nat.succ_mul,Nat.one_mul]]
    exact finExt (dropPeriod i.pos 0)
  unfold phaseDiff
  rw [shiftPlus,squareShift,e,timesZero,plusComm (origin _),plusZero]
  apply (diffEq _ _ _).mpr
  rw [plusComm,plusAssoc,plusOpp,plusZero]

theorem even_naive_quad_chirp_fails (m : Nat) (hm : 1 ≤ m) :
    let hp : 0 < 2*m := Nat.mul_pos (by decide) hm
    let a := opp (sq (res hp m))
    (∀ r, cycAutocorr (2*m) (quadChirp (2*m)) m r = scalar_mul (2*m) (mono a) r) ∧
    ¬ ModPhiEq (2*m) (cycAutocorr (2*m) (quadChirp (2*m)) m) (zeroP (2*m)) := by
  intro hp a
  have e (r : Fin (2*m)) :
      cycAutocorr (2*m) (quadChirp (2*m)) m r = scalar_mul (2*m) (mono a) r := by
    rw [chirpCorr]
    apply Eq.trans _ (sumConst (2*m) (mono a r))
    apply sumEq
    intro i
    rw [even_phase_constant m hm]
  refine ⟨e,?_⟩
  rintro ⟨k,hk⟩
  have lt : 1 < 2*m := Nat.mul_le_mul_left 2 hm
  let b := plus (oneR hp) a
  have ne : b.val ≠ a.val := by
    intro t
    have z : oneR hp = origin hp :=
      plusCancel _ a _ ((finExt t).trans ((plusComm _ _).trans (plusZero a)).symm)
    have g : 1%(2*m) = 0 := congrArg Fin.val z
    rw [modSmall lt] at g
    contradiction
  have eq := (hk a).trans (hk b).symm
  rw [e,e] at eq
  unfold zeroP scalar_mul mono spike at eq
  rw [ite_eq_left rfl,ite_eq_right ne,mulOne,mulZero] at eq
  exact Nat.ne_of_gt hp (congrArg Int.natAbs eq)

def FlatBH (c : Fin p → CycPoly p) :=
  (∀ i, ∃ e, ∀ r, c i r = zetaPow p e r) ∧
  (∀ a b, ModPhiEq p (cycGram p c a b) (if a = b then scalar p p else zeroP p)) ∧
  (∀ k, ModPhiEq p (cycNormSq p (dft c k)) (scalar p p))

theorem bifurcation_all_odd_primes (h : IsOddPrime p) :
    (¬ RealExists p) ∧ FlatBH (quadChirp p) :=
  ⟨no_real_circulant_hadamard_odd_gt_one h.1.1 h.2,
   fun i => ⟨(i.val*i.val)%p,fun _ => rfl⟩,quad_phase_gram_orthogonal h,quad_phase_flat_spectrum h⟩

/- Peak versus mean for any integral list of weights. -/
theorem sumNonneg (f : Fin n → Int) (h : ∀ i, Int.NonNeg (f i)) :
    Int.NonNeg (sum n f) := by
  have addNN {a b : Int} (u : Int.NonNeg a) (v : Int.NonNeg b) : Int.NonNeg (a+b) := by
    cases u with
    | mk x => cases v with
      | mk y => exact Int.NonNeg.mk (x+y)
  induction n with
  | zero => exact Int.NonNeg.mk 0
  | succ n ih => exact addNN (h _) (ih (fun i => f i.succ) fun i => h _)

theorem linf_coherence_lower_bound (w : Fin n → Int) (M B : Int)
    (s : sum n w = M) (h : ∀ j, w j ≤ B) : (n : Int)*B ≥ M := by
  have e := sumNonneg (fun i => B-w i) h
  rw [sumSub,sumConst,s] at e
  exact e

theorem flat_attains_bound (w : Fin n → Int) (B : Int) (h : ∀ i, w i = B) :
    sum n w = (n : Int)*B := (sumEq h).trans (sumConst n B)

theorem diff_formula (i j : Fin n) : (diff i j).val = (i.val+n-j.val)%n := by
  have t : i.val+n-j.val = i.val+(n-j.val) := by
    have g : j.val ≤ i.val+n := Nat.le_trans (Nat.le_of_lt j.isLt) (Nat.le_add_left n i.val)
    have e : j.val+(i.val+n-j.val) = j.val+(i.val+(n-j.val)) := by
      rw [restore g,← Nat.add_assoc,Nat.add_comm j.val,Nat.add_assoc,restore (Nat.le_of_lt j.isLt)]
    exact Nat.le_antisymm (Nat.le_of_not_lt fun h =>
      Nat.ne_of_lt (Nat.add_lt_add_left h _) e.symm) (Nat.le_of_not_lt fun h =>
      Nat.ne_of_lt (Nat.add_lt_add_left h _) e)
  rw [t]
  exact modRight i.pos i.val (n-j.val)

theorem phase_formula (i : Fin p) (d : Nat) :
    (phaseDiff i d).val = ((i.val*i.val)%p+p-((i.val+d)*(i.val+d))%p)%p := by
  unfold phaseDiff
  rw [diff_formula]
  have e : sq (shift i d) = res i.pos ((i.val+d)*(i.val+d)) := timesRes i.pos _ _
  rw [e]
  rfl

/- Algebraic laws of the coefficient rings. -/
theorem gaussExt {x y : GaussInt} (a : x.re = y.re) (b : x.im = y.im) : x = y := by
  cases x; cases y; cases a; cases b; rfl

theorem gaussAddLaws (x y z : GaussInt) :
    x+0 = x ∧ -x+x = 0 ∧ x+y = y+x ∧ (x+y)+z = x+(y+z) :=
  ⟨gaussExt (addZero x.re) (addZero x.im),gaussExt (negCancel x.re) (negCancel x.im),
   gaussExt (addComm x.re y.re) (addComm x.im y.im),
   gaussExt (addAssoc x.re y.re z.re) (addAssoc x.im y.im z.im)⟩

theorem gaussMulLaws (x y : GaussInt) : x*1 = x ∧ x*y = y*x := by
  constructor
  · apply gaussExt
    · change x.re*1-x.im*0 = x.re
      rw [mulOne,mulZero,subDef]
      exact addZero _
    · change x.re*0+x.im*1 = x.im
      rw [mulZero,mulOne,zeroAdd]
  · apply gaussExt
    · change x.re*y.re-x.im*y.im = y.re*x.re-y.im*x.im
      rw [mulComm,mulComm x.im]
    · change x.re*y.im+x.im*y.re = y.re*x.im+y.im*x.re
      rw [mulComm,mulComm x.im,addComm]

theorem gaussDistrib (x y z : GaussInt) : x*(y+z) = x*y+x*z := by
  apply gaussExt
  · change x.re*(y.re+z.re)-x.im*(y.im+z.im) =
      (x.re*y.re-x.im*y.im)+(x.re*z.re-x.im*z.im)
    rw [mulAdd,mulAdd,subDef,negSum,shuffle]
    rfl
  · change x.re*(y.im+z.im)+x.im*(y.re+z.re) =
      (x.re*y.im+x.im*y.re)+(x.re*z.im+x.im*z.re)
    rw [mulAdd,mulAdd,shuffle]

theorem gaussAssoc (x y z : GaussInt) : x*y*z = x*(y*z) := by
  let a := var 0
  let b := var 1
  let c := var 2
  let d := var 3
  let e := var 4
  let f := var 5
  let v := env [x.re,x.im,y.re,y.im,z.re,z.im]
  exact gaussExt
    (Expr.identity v ((a*c-b*d)*e-(a*d+b*c)*f)
      (a*(c*e-d*f)-b*(c*f+d*e)) (by decide +kernel))
    (Expr.identity v ((a*c-b*d)*f+(a*d+b*c)*e)
      (a*(c*f+d*e)+b*(c*e-d*f)) (by decide +kernel))

theorem gaussUnitInverse (x : GaussInt) (h : IsGaussUnit x) : x*barG x = 1 := by
  rcases h with h|h|h|h <;> rw [h] <;> rfl

theorem convAssoc (f g u : CycPoly p) (r : Fin p) :
    conv (conv f g) u r = conv f (conv g u) r := by
  have t (i : Fin p) : conv f g i*u (diff r i) =
      sum p (fun j => f j*g (diff i j)*u (diff r i)) :=
    (sumRight _ _).symm
  change sum p (fun i => conv f g i*u (diff r i)) = _
  rw [sumEq t,sumSwap (fun i j => f j*g (diff i j)*u (diff r i))]
  apply sumEq
  intro j
  rw [← reindex (plusBij j) (fun i => f j*g (diff i j)*u (diff r i))]
  unfold conv
  rw [← sumScale]
  apply sumEq
  intro i
  have e : diff r (plus i j) = diff (diff r j) i := by
    apply (diffEq _ _ _).mpr
    rw [← plusAssoc,redo,redo]
  rw [undo,e,mulAssoc]

theorem convDistrib (f g u : CycPoly p) (r : Fin p) :
    conv f (pAdd g u) r = pAdd (conv f g) (conv f u) r := by
  unfold conv pAdd
  rw [← sumAdd]
  exact sumEq fun i => mulAdd _ _ _

theorem starProduct (f g : CycPoly p) (r : Fin p) :
    conj (conv f g) r = conv (conj f) (conj g) r := by
  unfold conj conv
  rw [← reindex (oppBij r.pos) (fun i => f i*g (diff (opp r) i))]
  apply sumEq
  intro i
  dsimp only
  rw [oppDiff,diff,oppOpp,plusComm]
  rfl

theorem odd_mod_two (t : Int) : (1+2*t)%2 = 1 := by
  cases t with
  | ofNat a =>
    change Int.ofNat ((1+2*a)%2) = 1
    rw [Nat.add_comm, dropMul (by decide : 0 < 2)]
    rfl
  | negSucc a =>
    have e : 1+2*Int.negSucc a = Int.negSucc (2*a) := by
      change 1 + -(↑(2*(a+1)) : Int) = _
      rw [Nat.mul_succ]
      rfl
    rw [e]
    change Int.subNatNat 2 ((2*a)%2+1) = 1
    rw [periodZero (by decide : 0 < 2)]
    rfl

theorem cyclic_parity (b : Fin 8 → Int)
    (h : ∀ i : Fin 4, (splitSum b i)*(splitSum b i) = 1)
    (ht : ∀ i, Ternary (b i)) : autocorr 8 b 1 % 2 = 1 := by
  have t (i : Fin 4) : Axis (b (lo i)) (b (hi i)) := by
    have e := h i
    unfold splitSum at e
    rcases ht (lo i) with x|x|x <;> rcases ht (hi i) with y|y|y <;>
      rw [x,y] at e ⊢ <;> first | contradiction | decide +kernel
  obtain ⟨k,hk⟩ := oddCycle b (t ⟨0,by decide⟩) (t ⟨1,by decide⟩)
    (t ⟨2,by decide⟩) (t ⟨3,by decide⟩)
  rw [hk,odd_mod_two]

theorem even_half_norm (m : Nat) (hm : 1 ≤ m) (r : Fin (2*m)) :
    cycNormSq (2*m) (cycAutocorr (2*m) (quadChirp (2*m)) m) r =
    scalar (2*m) ((2*m)*(2*m)) r := by
  let n := 2*m
  let hp : 0 < n := Nat.mul_pos (by decide) hm
  let a := opp (sq (res hp m))
  let f := cycAutocorr n (quadChirp n) m
  have e (i : Fin n) : f i = (n : Int)*mono a i := (even_naive_quad_chirp_fails m hm).1 i
  have t (i : Fin n) : f i*f (opp (diff r i)) =
      ((n : Int)*n)*(mono a i*mono a (opp (diff r i))) := by
    rw [e,e,mulAssoc,mulSwap (mono a i),← mulAssoc]
  change sum n (fun i => f i*f (opp (diff r i))) = _
  rw [sumEq t,sumScale]
  change ((n : Int)*n)*conv (mono a) (conj (mono a)) r = _
  rw [monoStar,diff,plusOpp]
  rfl

end CBH

#print axioms CBH.diffStep
#print axioms CBH.diffShift
#print axioms CBH.diffZero
#print axioms CBH.zeroDiff
#print axioms CBH.addComm
#print axioms CBH.addZero
#print axioms CBH.zeroAdd
#print axioms CBH.negNeg
#print axioms CBH.diffNeg
#print axioms CBH.addDiff
#print axioms CBH.negAddDiff
#print axioms CBH.parts
#print axioms CBH.moveDiff
#print axioms CBH.addAssoc
#print axioms CBH.addSwap
#print axioms CBH.negCancel
#print axioms CBH.inverse
#print axioms CBH.negSum
#print axioms CBH.mulComm
#print axioms CBH.mulZero
#print axioms CBH.zeroMul
#print axioms CBH.mulOne
#print axioms CBH.oneMul
#print axioms CBH.scaleDiff
#print axioms CBH.negScale
#print axioms CBH.diffAdd
#print axioms CBH.scaleAdd
#print axioms CBH.mulAdd
#print axioms CBH.addMul
#print axioms CBH.negMul
#print axioms CBH.mulNeg
#print axioms CBH.mulAssoc
#print axioms CBH.mulSwap
#print axioms CBH.square
#print axioms CBH.productInsert
#print axioms CBH.productJoin
#print axioms CBH.Terms.valPlus
#print axioms CBH.Terms.valScale
#print axioms CBH.Terms.valTimes
#print axioms CBH.Tree.valSingle
#print axioms CBH.Tree.valAddTerm
#print axioms CBH.Tree.valCollect
#print axioms CBH.Tree.valZero
#print axioms CBH.Expr.valExpand
#print axioms CBH.Expr.identity
#print axioms CBH.nAssoc
#print axioms CBH.nDistrib
#print axioms CBH.restore
#print axioms CBH.divCore
#print axioms CBH.modSmall
#print axioms CBH.division
#print axioms CBH.divUnique
#print axioms CBH.dropMul
#print axioms CBH.dropPeriod
#print axioms CBH.modLeft
#print axioms CBH.modRight
#print axioms CBH.mulMod
#print axioms CBH.periodZero
#print axioms CBH.sumEq
#print axioms CBH.sumConst
#print axioms CBH.sumZero
#print axioms CBH.shuffle
#print axioms CBH.sumAdd
#print axioms CBH.sumNeg
#print axioms CBH.sumSub
#print axioms CBH.sumScale
#print axioms CBH.sumRight
#print axioms CBH.sumSwap
#print axioms CBH.finExt
#print axioms CBH.nonzeroSucc
#print axioms CBH.sumSpike
#print axioms CBH.spikePull
#print axioms CBH.reindex
#print axioms CBH.reprFin
#print axioms CBH.plusRes
#print axioms CBH.plusComm
#print axioms CBH.plusAssoc
#print axioms CBH.plusZero
#print axioms CBH.plusOpp
#print axioms CBH.undo
#print axioms CBH.redo
#print axioms CBH.plusBij
#print axioms CBH.diffEq
#print axioms CBH.shiftPlus
#print axioms CBH.shiftVal
#print axioms CBH.sumShift
#print axioms CBH.signSq
#print axioms CBH.autocorr_zero_eq_n
#print axioms CBH.circulantGram_eq_autocorr
#print axioms CBH.diffZeroIff
#print axioms CBH.gram_iff
#print axioms CBH.row_sum_sq_eq_sum_autocorr
#print axioms CBH.ryser_row_sum_sq
#print axioms CBH.absProduct
#print axioms CBH.ryser_order_is_square
#print axioms CBH.balanceAlg
#print axioms CBH.subDef
#print axioms CBH.shift_weight_balance
#print axioms CBH.pairFour
#print axioms CBH.autocorr_one_mod_four
#print axioms CBH.ryser_row_sum_even_of_gt_one
#print axioms CBH.ryser_four_dvd_of_gt_one
#print axioms CBH.ryser_four_times_sq_barrier
#print axioms CBH.no_real_circulant_hadamard_odd_gt_one
#print axioms CBH.no_real_circulant_hadamard_not_four_dvd
#print axioms CBH.no_real_circulant_hadamard_non_square
#print axioms CBH.excludedResidue
#print axioms CBH.squareGap
#print axioms CBH.no_circulant_hadamard_2
#print axioms CBH.no_circulant_hadamard_3
#print axioms CBH.no_circulant_hadamard_5
#print axioms CBH.no_circulant_hadamard_6
#print axioms CBH.no_circulant_hadamard_7
#print axioms CBH.no_circulant_hadamard_8
#print axioms CBH.no_circulant_hadamard_9
#print axioms CBH.no_circulant_hadamard_10
#print axioms CBH.no_circulant_hadamard_11
#print axioms CBH.no_circulant_hadamard_12
#print axioms CBH.no_circulant_hadamard_13
#print axioms CBH.no_circulant_hadamard_14
#print axioms CBH.no_circulant_hadamard_15
#print axioms CBH.realWitness
#print axioms CBH.circulant_hadamard_exists_1
#print axioms CBH.circulant_hadamard_exists_4
#print axioms CBH.realPart
#print axioms CBH.bh4_row_sum_norm_sq
#print axioms CBH.absSquare
#print axioms CBH.twoSquaresMod
#print axioms CBH.no_bh4_circulant_mod4_eq3
#print axioms CBH.gaussWitness
#print axioms CBH.bh4_witness_1
#print axioms CBH.bh4_exists_1
#print axioms CBH.bh4_witness_2
#print axioms CBH.bh4_exists_2
#print axioms CBH.bh4_witness_4
#print axioms CBH.bh4_exists_4
#print axioms CBH.bh4_witness_4_complex
#print axioms CBH.bh4_exists_4_complex
#print axioms CBH.bh4_witness_8
#print axioms CBH.bh4_exists_8
#print axioms CBH.bh4_witness_16
#print axioms CBH.bh4_exists_16
#print axioms CBH.bifurcation_order_2
#print axioms CBH.bifurcation_order_8
#print axioms CBH.splitFour
#print axioms CBH.splitEight
#print axioms CBH.wrap4
#print axioms CBH.wrap8
#print axioms CBH.splitCorr
#print axioms CBH.corr0
#print axioms CBH.neg0
#print axioms CBH.halfSign
#print axioms CBH.doubleProduct
#print axioms CBH.fourCancel
#print axioms CBH.split16
#print axioms CBH.split16_energy
#print axioms CBH.split16_vanish
#print axioms CBH.fold4_energy
#print axioms CBH.kindSpec
#print axioms CBH.fourKinds
#print axioms CBH.edgeParity
#print axioms CBH.axisFlip
#print axioms CBH.axisSq
#print axioms CBH.telescope
#print axioms CBH.oddCycle
#print axioms CBH.oddNotZero
#print axioms CBH.fourSigns
#print axioms CBH.negForm1
#print axioms CBH.negForm2
#print axioms CBH.negForm3
#print axioms CBH.support01
#print axioms CBH.support02
#print axioms CBH.support03
#print axioms CBH.support12
#print axioms CBH.support13
#print axioms CBH.support23
#print axioms CBH.complementZero
#print axioms CBH.no_circulant_hadamard_16
#print axioms CBH.real_candidates_through_36
#print axioms CBH.bifurcation_order_16
#print axioms CBH.powerAdd
#print axioms CBH.phi16_factor
#print axioms CBH.phi36_factor
#print axioms CBH.turyn_congruences
#print axioms CBH.phi16_reduce
#print axioms CBH.phi36_reduce
#print axioms CBH.phi16_ceiling
#print axioms CBH.signedFour
#print axioms CBH.phi36_ceiling
#print axioms CBH.monomial16
#print axioms CBH.monomial36
#print axioms CBH.phi16_excludes
#print axioms CBH.phi36_excludes
#print axioms CBH.plusCancel
#print axioms CBH.oppUnique
#print axioms CBH.oppOpp
#print axioms CBH.oppBij
#print axioms CBH.timesComm
#print axioms CBH.timesRes
#print axioms CBH.timesAssoc
#print axioms CBH.timesOne
#print axioms CBH.timesPlus
#print axioms CBH.timesZero
#print axioms CBH.timesOpp
#print axioms CBH.primeInverse
#print axioms CBH.bijComp
#print axioms CBH.timesBij
#print axioms CBH.halfDouble
#print axioms CBH.squareShift
#print axioms CBH.doubleBij
#print axioms CBH.quad_phase_diff_bijective
#print axioms CBH.modOfEq
#print axioms CBH.modRefl
#print axioms CBH.modSymm
#print axioms CBH.modTrans
#print axioms CBH.modAdd
#print axioms CBH.modNeg
#print axioms CBH.modConj
#print axioms CBH.diffInv
#print axioms CBH.diffBij
#print axioms CBH.convComm
#print axioms CBH.modMulRight
#print axioms CBH.modMul
#print axioms CBH.modPhiZero
#print axioms CBH.convMono
#print axioms CBH.zeta_phiP
#print axioms CBH.monoMul
#print axioms CBH.monoStar
#print axioms CBH.chirpMono
#print axioms CBH.chirpProduct
#print axioms CBH.chirpCorr
#print axioms CBH.quad_phase_autocorr_offdiag
#print axioms CBH.quad_phase_zero
#print axioms CBH.quad_phase_autocorr_diag
#print axioms CBH.quad_phase_gram_orthogonal
#print axioms CBH.completeSquare
#print axioms CBH.quad_phase_dft_shift_gauss
#print axioms CBH.oppDiff
#print axioms CBH.normFormula
#print axioms CBH.normRotate
#print axioms CBH.normSum
#print axioms CBH.gauss_norm
#print axioms CBH.quad_phase_flat_spectrum
#print axioms CBH.quad_phase_parseval
#print axioms CBH.even_phase_constant
#print axioms CBH.even_naive_quad_chirp_fails
#print axioms CBH.bifurcation_all_odd_primes
#print axioms CBH.sumNonneg
#print axioms CBH.linf_coherence_lower_bound
#print axioms CBH.flat_attains_bound
#print axioms CBH.diff_formula
#print axioms CBH.phase_formula
#print axioms CBH.gaussExt
#print axioms CBH.gaussAddLaws
#print axioms CBH.gaussMulLaws
#print axioms CBH.gaussDistrib
#print axioms CBH.gaussAssoc
#print axioms CBH.gaussUnitInverse
#print axioms CBH.convAssoc
#print axioms CBH.convDistrib
#print axioms CBH.starProduct
#print axioms CBH.odd_mod_two
#print axioms CBH.cyclic_parity
#print axioms CBH.even_half_norm
