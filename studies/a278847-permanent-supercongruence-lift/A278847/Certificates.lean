import A278847.Supercongruence
namespace Lift

def ps : List Int → Nat → Int
  | [], _ => 0
  | x::xs, k => ps xs k+pow x k

/-- The coefficient of degree k-1 in the product of the elementary
generating polynomial and a series P indexed from zero. -/
def conv (a : List Int) (P : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => elem a k*P 0+conv a (fun j => P (j+1)) k

theorem convStep (a : List Int) (P : Nat → Int) (k : Nat) :
    conv a P (k+1)=elem a k*P 0+conv a (fun j => P (j+1)) k := rfl

theorem convAdd (a : List Int) (P Q : Nat → Int) (k : Nat) :
    conv a (fun j => P j+Q j) k=conv a P k+conv a Q k := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    rw [convStep,convStep,convStep,dist,plus4 (elem a k*P 0) (conv _ _ _)]
    rw [ih (fun j => P (j+1)) (fun j => Q (j+1))]

theorem convScale (a : List Int) (P : Nat → Int) (k : Nat) (x : Int) :
    conv a (fun j => x*P j) k=x*conv a P k := by
  induction k generalizing P with
  | zero => exact (mz x).symm
  | succ k ih =>
    rw [convStep,convStep,ml,ih (fun j => P (j+1)),dist]

theorem convCons (x : Int) (a : List Int) (P : Nat → Int) (k : Nat) :
    conv (x::a) P (k+1)=conv a P (k+1)+x*conv a P k := by
  induction k generalizing P with
  | zero =>
    rw [convStep,convStep,e0,e0]
    change _=_+x*0
    rw [mz,az]; rfl
  | succ k ih =>
    rw [convStep,ih,convStep a P (k+1),convStep a P k,eStep,rd,ma x,plus4,dist x]

def signed (a : List Int) (j : Nat) := pow (-1) j*ps a (j+1)
def singlePower (x : Int) (j : Nat) := pow (-1) j*pow x (j+1)

theorem singleStep (x : Int) (j : Nat) :
    singlePower x (j+1)=((-1)*x)*singlePower x j := by
  unfold singlePower
  rw [powStep,powStep x (j+1),four]

theorem convEq (a : List Int) (P Q : Nat → Int) (t : Nat)
    (h : ∀ j, P j=Q j) : conv a P t=conv a Q t := by
  induction t generalizing P Q with
  | zero => rfl
  | succ t ih =>
    rw [convStep,convStep,h,ih _ (fun j => Q (j+1)) (fun j => h (j+1))]

theorem singleConv (x : Int) (a : List Int) (k : Nat) :
    conv (x::a) (singlePower x) (k+1)=x*elem a k := by
  rw [convCons,convStep a (singlePower x) k]
  have h : conv a (fun j => singlePower x (j+1)) k =
      ((-1)*x)*conv a (singlePower x) k := by
    exact (convEq a _ _ _ (singleStep x)).trans (convScale _ _ _ _)
  have u : singlePower x 0=x := (om (x*1)).trans (mo x)
  rw [h,u,ma,aa,ac ((-1)*_),opp,az,mc]

theorem signedConv (x : Int) (a : List Int) (k : Nat) :
    conv (x::a) (signed (x::a)) k =
    conv (x::a) (signed a) k+conv (x::a) (singlePower x) k := by
  rw [← convAdd]
  exact convEq _ _ _ _ (fun j => dist _ _ _)

theorem newton (a : List Int) (k : Nat) : Z k*elem a k=conv a (signed a) k := by
  induction a generalizing k with
  | nil =>
    suffices h : ∀ t : Nat, conv [] (signed []) t=0 from by
      rw [h]
      cases k with
      | zero => exact zm _
      | succ k => exact mz _
    suffices g : ∀ (P : Nat → Int) (t : Nat), (∀ j, P j=0) → conv [] P t=0 from
      fun t => g _ t (fun _ => mz _)
    intro P t
    induction t generalizing P with
    | zero => intro; rfl
    | succ t ih =>
      intro z
      rw [convStep,z,mz,za]
      exact ih _ fun j => z (j+1)
  | cons x a ih =>
    cases k with
    | zero => exact zm _
    | succ k =>
      rw [signedConv,convCons,singleConv,← ih,← ih,eStep,dist,
        castStep k,rd (Z k) 1 (x*_),om,ml x,aa]

theorem convLast {p : Int} (a : List Int) (P : Nat → Int) (k : Nat)
    (ha : ∀ i j : Nat, i+1+j=k → p ∣ elem a (i+1))
    (hp : ∀ i j : Nat, i+j=k → p ∣ P i) :
    Cong (sq p) (conv a P (k+1)) (P k) := by
  induction k generalizing P with
  | zero =>
    rw [convStep,e0,om]
    change Cong _ (_+0) _
    rw [az]
    exact same _ _
  | succ k ih =>
    rw [convStep]
    have t := addCong (dropTerm (squareProduct (ha k 0 rfl) (hp 0 _ (Nat.zero_add _))))
      (ih (fun j => P (j+1)) (fun i j h => ha i (j+1) (congrArg Nat.succ h))
        (fun i j h => hp (i+1) j ((Nat.succ_add _ _).trans (congrArg Nat.succ h))))
    rw [za] at t
    exact t

theorem newtonLift {p E pi : Int} (a : List Int) (k : Nat) (nz : p ≠ 0)
    (ha : Interior p a (k+1)) (hp : ∀ i j : Nat, i+j=k → p ∣ ps a (i+1))
    (he : elem a (k+1)=p*E) (hs : ps a (k+1)=p*pi) :
    Cong p (Z (k+1)*E) (pow (-1) k*pi) := by
  obtain ⟨w,t⟩ := convLast a (signed a) k
    (fun i j h => ha i j (congrArg Nat.succ h)) (fun i j h => factorOut _ (hp i j h))
  rw [← newton,he] at t
  unfold signed sq at t
  rw [hs,ml (Z _),ml (pow _ _),ma p p,← dist] at t
  exact ⟨w,cancelMul nz t⟩

/-- Numerator of the harmonic sum over denominator k!. -/
def harmonic : Nat → Int
  | 0 => 0
  | k+1 => Z (k+1)*harmonic k+fac k

/-- Clearing k! from the denominators of the product of (1-p/i). -/
def cleared (p : Int) : Nat → Int
  | 0 => 1
  | k+1 => (Z (k+1)+(-1)*p)*cleared p k

theorem reflectFactor (n k : Nat) :
    (-1)*(Z (k+1)+(-1)*Z (n+(k+1)+1))=Z (n+1) := by
  rw [dist,← ma,show (-1:Int)*(-1)=1 from rfl,om]
  have e : Z (n+(k+1)+1)=Z (n+1)+Z (k+1) := congrArg Z (Nat.succ_add n (k+1)).symm
  rw [e,ac (Z (n+1)),← aa,ac ((-1)*Z (k+1)),opp,za]

theorem factorialPair (n k : Nat) :
    fac (n+k)=fac n*(pow (-1) k*cleared (Z (n+k+1)) k) := by
  induction k generalizing n with
  | zero => exact (mo _).symm
  | succ k ih =>
    have t := ih (n+1)
    rw [Nat.succ_add,facStep n,mc (Z _),ma] at t
    rw [powStep,show cleared (Z (n+(k+1)+1)) (k+1)=
        (Z (k+1)+(-1)*Z (n+(k+1)+1))*cleared (Z (n+(k+1)+1)) k from rfl,
        four (-1),reflectFactor]
    exact t

theorem wilsonExact (n : Nat) :
    fac (n+n)=pow (-1) n*(fac n*cleared (Z (n+n+1)) n) := by
  rw [factorialPair n n,ml]

theorem linearProduct (p x y z : Int) :
    Cong (sq p) ((x+(-1)*p)*(y+(-1)*p*z)) (x*y+(-1)*p*(x*z+y)) := by
  have t : ((-1)*p)*((-1)*p)=sq p := by
    rw [four,show (-1:Int)*(-1)=1 from rfl,om]
  refine ⟨z,?_⟩
  rw [rd,dist x,dist ((-1)*p),← ma ((-1)*p),t,ml x ((-1)*p),dist ((-1)*p)]
  rw [aa,aa,aa]

theorem harmonicProduct (p : Int) (k : Nat) :
    Cong (sq p) (cleared p k) (fac k+(-1)*p*harmonic k) := by
  induction k with
  | zero =>
    change Cong _ 1 (1+(-1)*p*0)
    rw [mz,az]
    exact same _ _
  | succ k h => exact chainCong (scaleCong (Z (k+1)+(-1)*p) h) (linearProduct _ _ _ _)

theorem wilsonLift (n : Nat) (p : Int) (h : p=Z (n+n+1)) :
    Cong (sq p) (fac (n+n)) (pow (-1) n*(fac n*(fac n+(-1)*p*harmonic n))) := by
  rw [wilsonExact,← h]
  exact scaleCong _ (scaleCong _ (harmonicProduct p n))

set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem oeis : matrixPer 1 1 1=2 ∧ matrixPer 2 1 1=41 ∧ matrixPer 3 1 1=3176 ∧
    matrixPer 4 1 1=620964 ∧ matrixPer 5 1 1=246796680 ∧ matrixPer 6 1 1=174252885732 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def quotient (p : Int) (n k : Nat) := elem (powers 1 n) k / p

def witness (p : Int) (n : Nat) :=
  let z := matrixPer n n (-1)
  z % pow p n=0 ∧ z % pow p (n+1) ≠ 0

theorem even5 : witness 5 2 := by
  unfold witness matrixPer
  rw [factorization]
  exact ⟨rfl,by intro h; cases h⟩
theorem even13 : witness 13 6 := by
  unfold witness matrixPer
  rw [factorization]
  exact ⟨rfl,by intro h; cases h⟩
theorem even17 : witness 17 8 := by
  unfold witness matrixPer
  rw [factorization]
  exact ⟨rfl,by intro h; cases h⟩

def primeLift (p : Int) (s : Nat) (d : Int) :=
  let n := s+2
  let base := fac n*pow (fac n) 2*(1+pow d n)
  let E := quotient p n
  Cong (sq p) (matrixPer n 1 d) base ∧
    Cong (cube p) (matrixPer n 1 d) (base+sq p*diag s (correction d E E))

theorem primeCertificate (p : Int) (s : Nat) (d : Int)
    (h : Quotients p (powers 1 (s+2)) (s+2) (quotient p (s+2))) :
    primeLift p s d := by
  have t := cubicLift d (powerLength _ _) h h
  rw [matrixEnds] at t
  exact ⟨matrixCollapse _ _ _ _ (fun i j e => ⟨_,h i j e⟩),t⟩

def table (P : Nat → Prop) : Nat → Prop
  | 0 => True
  | t+1 => table P t ∧ P t

theorem lookup (P : Nat → Prop) (t : Nat) (h : table P (t+1))
    (i j : Nat) (e : i+j=t) : P i := by
  induction t generalizing i j with
  | zero =>
    cases j with
    | zero => exact Eq.mp (congrArg P e.symm) h.2
    | succ j => exact Nat.noConfusion e
  | succ t ih =>
    cases j with
    | zero => exact Eq.mp (congrArg P e.symm) h.2
    | succ j => exact ih h.1 i j (Nat.succ.inj e)

theorem tabulate (p : Int) (s : Nat) (d : Int)
    (h : table (fun i => elem (powers 1 (s+2)) (i+1)=p*quotient p (s+2) (i+1)) (s+1)) :
    primeLift p s d := by
  apply primeCertificate
  intro i j e
  rw [Nat.succ_add] at e
  exact lookup _ _ h i j (Nat.succ.inj (Nat.succ.inj e))

theorem lift5 (d : Int) : primeLift 5 0 d :=
  tabulate _ _ d ⟨True.intro,rfl⟩

theorem lift7 (d : Int) : primeLift 7 1 d :=
  tabulate _ _ d ⟨⟨True.intro,rfl⟩,rfl⟩

theorem lift11 (d : Int) : primeLift 11 3 d :=
  tabulate _ _ d ⟨⟨⟨⟨True.intro,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem lift13 (d : Int) : primeLift 13 4 d :=
  tabulate _ _ d ⟨⟨⟨⟨⟨True.intro,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem lift17 (d : Int) : primeLift 17 6 d :=
  tabulate _ _ d ⟨⟨⟨⟨⟨⟨⟨True.intro,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem lift19 (d : Int) : primeLift 19 7 d :=
  tabulate _ _ d ⟨⟨⟨⟨⟨⟨⟨⟨True.intro,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩
