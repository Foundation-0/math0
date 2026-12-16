import A278847.Arithmetic
namespace Lift

def elem : List Int → Nat → Int
  | _, 0 => 1
  | [], _+1 => 0
  | x::xs, k+1 => elem xs (k+1) + x * elem xs k

theorem e0 (a : List Int) : elem a 0=1 := by cases a <;> rfl
theorem eStep (x : Int) (a : List Int) (k : Nat) :
    elem (x::a) (k+1)=elem a (k+1)+x*elem a k := rfl

/-- Weighted sum over subsets of k positions, with terminal weight w. -/
def pick : List Int → Nat → Int → Int
  | _, 0, w => w
  | [], _+1, _ => 0
  | x::xs, k+1, w => pick xs (k+1) w + x * pick xs k w

def copies : Nat → Int → Int
  | 0, _ => 0
  | k+1, w => copies k w + w

/-- Match the next labelled position to each possible remaining partner. -/
def matchings : Nat → Int → Int
  | 0, w => w
  | k+1, w => copies (k+1) (matchings k w)

theorem pickEval (a : List Int) (k : Nat) (w : Int) : pick a k w=elem a k*w := by
  induction a generalizing k with
  | nil => cases k with
    | zero => exact (om _).symm
    | succ k => exact (zm _).symm
  | cons x a h =>
    cases k with
    | zero => exact (om _).symm
    | succ k =>
      change pick a (k+1) w+x*pick a k w=_
      rw [h,h,eStep,rd,ma]

theorem copiesEval (k : Nat) (w : Int) : copies k w=Z k*w := by
  induction k with
  | zero => exact (zm _).symm
  | succ k h =>
    change copies k w+w=_
    rw [h,castStep,rd,om]

theorem matchingCount (k : Nat) (w : Int) : matchings k w=fac k*w := by
  induction k with
  | zero => exact (om _).symm
  | succ k h =>
    change copies (k+1) (matchings k w)=_
    rw [copiesEval,h,facStep,ma]

/-- Sum f(i,j) over i+j=n. -/
def diag : Nat → (Nat → Nat → Int) → Int
  | 0, f => f 0 0
  | n+1, f => f 0 (n+1) + diag n (fun i j => f (i+1) j)

theorem front (n : Nat) (f : Nat → Nat → Int) :
    diag (n+1) f=f 0 (n+1)+diag n (fun i j => f (i+1) j) := rfl

theorem back (n : Nat) (f : Nat → Nat → Int) :
    diag (n+1) f=diag n (fun i j => f i (j+1))+f (n+1) 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n h => rw [front,h,front,aa]

theorem reverseSum (n : Nat) (f : Nat → Nat → Int) :
    diag n f=diag n (fun i j => f j i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n h => rw [front,back,h,ac]

theorem sumEq (n : Nat) (f g : Nat → Nat → Int)
    (h : ∀ i j, i+j=n → f i j=g i j) : diag n f=diag n g := by
  induction n generalizing f g with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [front,front,h 0 _ (Nat.zero_add _)]
    exact congrArg (_ + ·) (ih _ _ fun i j e => h _ _ ((Nat.succ_add i j).trans (congrArg Nat.succ e)))

theorem sumAdd (n : Nat) (f g : Nat → Nat → Int) :
    diag n (fun i j => f i j+g i j)=diag n f+diag n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n h =>
    rw [front,front,front,plus4 (f 0 _)]
    exact congrArg (_ + ·) (h (fun i j => f (i+1) j) (fun i j => g (i+1) j))

theorem sumScale (n : Nat) (x : Int) (f : Nat → Nat → Int) :
    diag n (fun i j => x*f i j)=x*diag n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n h =>
    rw [front,front,dist]
    exact congrArg (_ + ·) (h (fun i j => f (i+1) j))

/-- For square inputs, mark i rows taking their row entry and j columns
taking their column entry. Match marked rows to unmarked columns and
unmarked rows to marked columns. Each column choice contributes d. -/
def permanent (a b : List Int) (d : Int) : Int :=
  diag a.length fun i j =>
    matchings i (matchings j (pick a i (pick b j (pow d j))))

def coeff (a b : List Int) (i j : Nat) := fac i*fac j*(elem a i*elem b j)
def term (a b : List Int) (d : Int) (i j : Nat) := pow d j*coeff a b i j

theorem subsetBijection (a b : List Int) (d : Int) (i j : Nat) :
    matchings i (matchings j (pick a i (pick b j (pow d j))))=term a b d i j := by
  unfold term coeff
  rw [matchingCount,matchingCount,pickEval,pickEval,← ma,← ma (elem a i),← ma,mc]

theorem factorization (a b : List Int) (d : Int) :
    permanent a b d=diag a.length (term a b d) :=
  sumEq _ _ _ fun i j _ => subsetBijection a b d i j

theorem coeffFlip (a : List Int) (i j : Nat) : coeff a a i j=coeff a a j i := by
  unfold coeff
  rw [mc (fac i),mc (elem a i)]

theorem signPair (i j m : Nat) (h : i+j=m+m+1) :
    pow (-1) i*pow (-1) j = -1 := by rw [← powAdd,h,parity]

theorem signSquare (i : Nat) : pow (-1) i*pow (-1) i=1 := by rw [← powAdd,evenPow]

theorem skewPair (a : List Int) (i j m : Nat) (h : i+j=m+m+1) :
    term a a (-1) i j=(-1)*term a a (-1) j i := by
  unfold term
  have s := congrArg (· * pow (-1) i) (signPair j i m ((Nat.add_comm _ _).trans h))
  rw [ma,signSquare,mo] at s
  rw [coeffFlip,← ma,s]

theorem skewOdd (a : List Int) (m : Nat) (h : a.length=m+m+1) :
    permanent a a (-1)=0 := by
  rw [factorization]
  let f := term a a (-1)
  have e : diag a.length f=(-1)*diag a.length f := by
    calc
      _ = diag a.length (fun i j => (-1)*f j i) :=
        sumEq _ _ _ fun i j t => skewPair a i j m (t.trans h)
      _ = _ := by rw [sumScale _ _ (fun i j => f j i), ← reverseSum]
  apply selfOpp
  exact (congrArg (diag a.length f + ·) e).trans (opp _)

def powers (r : Nat) : Nat → List Int
  | 0 => []
  | n+1 => pow (Z (n+1)) (2*r)::powers r n

def matrixPer (n r : Nat) (d : Int) := permanent (powers r n) (powers r n) d

theorem powerLength (r n : Nat) : (powers r n).length=n := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg Nat.succ h

theorem oddMatrix (m r : Nat) : matrixPer (m+m+1) r (-1)=0 :=
  skewOdd _ m (powerLength _ _)

theorem above (a : List Int) (k : Nat) : elem a (a.length+k+1)=0 := by
  induction a generalizing k with
  | nil => rfl
  | cons x a h =>
    change elem (x::a) (a.length+1+k+1)=_
    rw [Nat.succ_add,eStep,h k,mz,az]; exact h (k+1)

theorem top (x : Int) (a : List Int) : elem (x::a) (a.length+1)=x*elem a a.length := by
  rw [eStep,above a 0,za]

theorem powerTop (r n : Nat) : elem (powers r n) n=pow (fac n) (2*r) := by
  induction n with
  | zero =>
    change 1=pow 1 (2*r)
    generalize 2*r=k
    induction k with
    | zero => rfl
    | succ k h => rw [powStep,om,← h]
  | succ n h =>
    have t := top (pow (Z (n+1)) (2*r)) (powers r n)
    rw [powerLength,h] at t
    rw [facStep,powMul]
    exact t

/-- Independent Laplace recursion. The continuation receives each
column and the list remaining after its deletion. -/
def choices : List Int → (Int → List Int → Int) → Int
  | [], _ => 0
  | y::ys, f => f y ys + choices ys (fun z zs => f z (y::zs))

def laplace (d : Int) : List Int → List Int → Int
  | [], _ => 1
  | x::xs, ys => choices ys (fun y rest => (x+d*y)*laplace d xs rest)

def agreement (n : Nat) := matrixPer n 1 1=laplace 1 (powers 1 n) (powers 1 n)

set_option maxHeartbeats 2000000 in
theorem laplaceChecks : agreement 1 ∧ agreement 2 ∧ agreement 3 ∧ agreement 4 ∧ agreement 5 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
