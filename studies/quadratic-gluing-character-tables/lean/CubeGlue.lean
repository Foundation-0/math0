import Init

/-!
Dyadic congruences for odd labels on a Boolean cube.
The integer lemmas below keep the proof independent of propositional
extensionality, including the dependencies of the library lemmas used.
-/
namespace CubeGlue

-- Write a signed integer as a difference, with no quotient types.
abbrev diff (a b : Nat) := Int.subNatNat a b

theorem shift (a b : Nat) : diff (a+1) (b+1) = diff a b := by
  unfold diff Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem pos (a : Nat) : diff a 0 = Int.ofNat a := by
  unfold diff Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

theorem neg (b : Nat) : diff 0 (b+1) = Int.negSucc b := rfl

theorem reprInt (x : Int) : ∃ a b, x = diff a b := by
  cases x with
  | ofNat a => exact ⟨a,0,(pos a).symm⟩
  | negSucc b => exact ⟨0,b+1,(neg b).symm⟩

theorem addComm (x y : Int) : x + y = y + x := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact congrArg Int.ofNat (Nat.add_comm a b)
    | negSucc _ => rfl
  | negSucc a =>
    cases y with
    | ofNat _ => rfl
    | negSucc b => exact congrArg (fun t => Int.negSucc (t+1)) (Nat.add_comm a b)

theorem plusPos (a b c : Nat) :
    diff a b + Int.ofNat c = diff (a+c) b := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    cases b with
    | zero => rw [pos, pos, addComm]; exact Int.add_zero _
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => rw [pos, pos]; rfl
    | succ b => rw [shift, Nat.succ_add, shift, ih]

theorem plusNeg (a b c : Nat) :
    diff a b + Int.negSucc c = diff a (b+c.succ) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.add_succ, neg]
    cases b with
    | zero => rw [pos, Nat.zero_add, addComm]; exact Int.add_zero _
    | succ b => rw [neg, Nat.succ_add]; rfl
  | succ a ih =>
    cases b with
    | zero => rw [pos, Nat.zero_add]; rfl
    | succ b => rw [shift, Nat.succ_add, shift, ih]

theorem plusDiff (a b c d : Nat) :
    diff a b + diff c d = diff (a+c) (b+d) := by
  induction c generalizing d with
  | zero =>
    rw [Nat.add_zero]
    cases d with
    | zero => rw [pos, Nat.add_zero]; exact Int.add_zero _
    | succ d => rw [neg]; exact plusNeg _ _ _
  | succ c ih =>
    cases d with
    | zero => rw [pos, Nat.add_zero]; exact plusPos _ _ _
    | succ d => rw [shift, Nat.add_succ, Nat.add_succ, shift, ih]

theorem addAssoc (x y z : Int) : x + y + z = x + (y + z) := by
  obtain ⟨a,b,rfl⟩ := reprInt x
  obtain ⟨c,d,rfl⟩ := reprInt y
  obtain ⟨e,f,rfl⟩ := reprInt z
  rw [plusDiff, plusDiff, plusDiff, plusDiff, Nat.add_assoc, Nat.add_assoc]

theorem selfDiff (n : Nat) : diff n n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shift, ih]

theorem addNeg (x : Int) : x + -x = 0 := by
  cases x with
  | ofNat a =>
    cases a with
    | zero => rfl
    | succ a => exact selfDiff (a+1)
  | negSucc b => exact selfDiff (b+1)

theorem swap (x y z w : Int) : x+y+(z+w) = x+z+(y+w) := by
  rw [addAssoc, ← addAssoc y, addComm y z, addAssoc z, ← addAssoc]

theorem strip (x y : Int) : x+y-y = x := by
  change x+y+ -y = x
  rw [addAssoc, addNeg, Int.add_zero]

theorem restore (x y : Int) : x-y+y = x := by
  change x + -y + y = x
  rw [addAssoc, addComm (-y), addNeg, Int.add_zero]

theorem subEq (a b c : Int) (h : a = c + b) : a-b = c := by
  rw [h, strip]

theorem addCancel (a b c : Int) (h : a+c = b+c) : a=b := by
  rw [← strip a c,h,strip]

theorem negSum (a b : Int) : -(a+b) = -a + -b := by
  apply addCancel _ _ (a+b)
  rw [addComm (-(a+b)), addNeg, swap, addComm (-a), addComm (-b),
    addNeg, addNeg, Int.add_zero]

theorem mulComm (a b : Int) : a*b = b*a := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.mul_comm m n)
    | negSucc n => exact congrArg Int.negOfNat (Nat.mul_comm m n.succ)
  | negSucc m =>
    cases b with
    | ofNat n => exact congrArg Int.negOfNat (Nat.mul_comm m.succ n)
    | negSucc n => exact congrArg Int.ofNat (Nat.mul_comm m.succ n.succ)

theorem mulNeg (x y : Int) : x * -y = -(x*y) := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => rfl
    | negSucc n => exact (Int.neg_neg (Int.ofNat (m*n.succ))).symm
  | negSucc m =>
    cases y with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => exact (Int.neg_neg (Int.ofNat (m.succ*n.succ))).symm
    | negSucc n => rfl

theorem negMul (x y : Int) : -x * y = -(x*y) := by
  rw [mulComm,mulNeg,mulComm]

theorem nAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem factorInd (P : Int → Prop) (p : ∀ n, P (Int.ofNat n))
    (q : ∀ x, P x → P (-x)) : ∀ x, P x := by
  intro x
  cases x with
  | ofNat n => exact p n
  | negSucc n => exact q _ (p (n+1))

theorem mulAssoc (x y z : Int) : x*y*z = x*(y*z) := by
  induction x using factorInd with
  | q x ih => rw [negMul,negMul,negMul,ih]
  | p a =>
    induction y using factorInd with
    | q y ih => rw [mulNeg,negMul,negMul,mulNeg,ih]
    | p b =>
      induction z using factorInd with
      | q z ih => rw [mulNeg,mulNeg,mulNeg,ih]
      | p c => exact congrArg Int.ofNat (nAssoc a b c)

theorem mulDiff (a b c : Nat) :
    Int.ofNat a * diff b c = diff (a*b) (a*c) := by
  induction b generalizing c with
  | zero =>
    rw [Nat.mul_zero]
    cases c with
    | zero => rw [pos, Nat.mul_zero, pos]; rfl
    | succ c =>
      rw [neg]
      change Int.negOfNat (a*c.succ) = diff 0 (a*c.succ)
      cases a*c.succ <;> rfl
  | succ b ih =>
    cases c with
    | zero => rw [pos, Nat.mul_zero, pos]; rfl
    | succ c =>
      have both (u v t : Nat) : diff (u+t) (v+t) = diff u v := by
        induction t with
        | zero => rfl
        | succ t ht => rw [Nat.add_succ, Nat.add_succ, shift, ht]
      rw [shift,Nat.mul_succ,Nat.mul_succ,both,ih]

theorem distrib (x y z : Int) : x*(y+z) = x*y+x*z := by
  induction x using factorInd with
  | q x ih => rw [negMul,negMul,negMul,ih,negSum]
  | p a =>
    obtain ⟨b,c,rfl⟩ := reprInt y
    obtain ⟨d,e,rfl⟩ := reprInt z
    rw [plusDiff,mulDiff,mulDiff,mulDiff,plusDiff,Nat.mul_add,Nat.mul_add]

theorem mulSub (x y z : Int) : x*(y-z) = x*y-x*z := by
  change x*(y+ -z) = x*y+ -(x*z)
  rw [distrib,mulNeg]

theorem two (x : Int) : 2*x = x+x := by
  change (1+1)*x = x+x
  rw [mulComm,distrib,mulComm x 1,Int.one_mul]

theorem dbl (x : Int) (h : 2*x=0) : x=0 := by
  rw [two] at h
  cases x with
  | ofNat a =>
    have ha : a+a = 0 := Int.ofNat.inj h
    exact congrArg Int.ofNat (Nat.eq_zero_of_add_eq_zero_left ha)
  | negSucc a => contradiction

theorem cancelTwo (x y : Int) (h : 2*x = 2*y) : x=y := by
  have h' : 2*(x-y) = 0 := by rw [mulSub,h]; exact addNeg _
  have e := dbl _ h'
  rw [← restore x y,e,addComm,Int.add_zero]

theorem regroup (a b c d : Int) : a*b*(c*d) = a*c*(b*d) := by
  rw [mulAssoc, ← mulAssoc b, mulComm b c, mulAssoc c, ← mulAssoc]

theorem delta (a b c d : Int) : (a+b)-(c+d) = (a-c)+(b-d) := by
  change a+b+ -(c+d) = a+ -c+(b+ -d)
  rw [negSum,swap]

theorem telescope (a b c : Int) : a-b+(b-c)=a-c := by
  change a-b+(b+ -c) = _
  rw [← addAssoc,restore]; rfl

theorem stepProd (a b c d : Int) : a*b-c*d = a*(b-d)+d*(a-c) := by
  rw [mulSub,mulSub,mulComm d a,mulComm d c,telescope]

theorem deltaSwap (a b c d : Int) : a-b-(c-d) = a-c-(b-d) := by
  change a+ -b+ -(c + -d) = a+ -c+ -(b + -d)
  rw [negSum,negSum,swap]

abbrev D (k : Nat) (a : Int) := (2:Int)^k ∣ a
abbrev Odd (a : Int) := D 1 (a-1)
abbrev Normal (a : Int) := D 2 (a-1)

theorem base (a : Int) : D 0 a := Int.one_dvd a

theorem sumD {k : Nat} {a b : Int} (ha : D k a) (hb : D k b) : D k (a+b) := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  exact ⟨s+t,by rw [distrib,hs,ht]⟩

theorem subD {k : Nat} {a b : Int} (ha : D k a) (hb : D k b) : D k (a-b) := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  exact ⟨s-t,by rw [mulSub,hs,ht]⟩

theorem timesD {k : Nat} {a : Int} (ha : D k a) (b : Int) : D k (a*b) := by
  obtain ⟨s,hs⟩ := ha
  exact ⟨s*b,by rw [hs,mulAssoc]⟩

theorem raiseD {k : Nat} {a : Int} (ha : D k a) : D (k+1) (2*a) := by
  obtain ⟨s,hs⟩ := ha
  exact ⟨s,by change 2*a=2^k*2*s; rw [mulComm _ 2,mulAssoc,hs]⟩

theorem halveD {k : Nat} {a : Int} (h : D (k+1) (2*a)) : D k a := by
  obtain ⟨s,hs⟩ := h
  change 2*a=2^k*2*s at hs
  rw [mulComm _ 2,mulAssoc] at hs
  exact ⟨s,cancelTwo _ _ hs⟩

theorem lowerD {k : Nat} {a : Int} (ha : D (k+1) a) : D k a := by
  obtain ⟨s,hs⟩ := ha
  exact ⟨2*s,by change a=2^k*2*s at hs; rw [hs,mulAssoc]⟩

theorem pairD {k : Nat} {a b : Int} (ha : D k a) (hb : D 1 b) :
    D (k+1) (a*b) := by
  obtain ⟨s,hs⟩ := hb
  change b = 2*s at hs
  rw [hs,mulComm,mulAssoc,mulComm s]
  exact raiseD (timesD ha s)

theorem oddMul {a b : Int} (ha : Odd a) (hb : Odd b) : Odd (a*b) := by
  have h := stepProd a b 1 1
  rw [Int.one_mul,Int.one_mul,mulComm a (b-1)] at h
  unfold Odd
  rw [h]
  exact sumD (timesD hb _) ha

theorem oddCancel {k : Nat} {a b : Int} (ha : Odd a) (h : D k (a*b)) : D k b := by
  induction k with
  | zero => exact base _
  | succ k ih =>
    have p := pairD (ih (lowerD h)) ha
    rw [mulSub,mulComm b a,mulComm b 1,Int.one_mul] at p
    have q := subD h p
    have e (x y : Int) : x-(x-y)=y := subEq _ _ _ (by rw [addComm,restore])
    rw [e] at q
    exact q

theorem oddOne : Odd 1 := ⟨0,rfl⟩

theorem oddDiff {a b : Int} (ha : Odd a) (hb : Odd b) : D 1 (a-b) := by
  have h := subD ha hb
  rw [deltaSwap,show (1:Int)-1=0 from rfl,show a-b-0=a-b from Int.add_zero _] at h
  exact h

theorem downD {m k : Nat} {a : Int} (le : m ≤ k) (h : D k a) : D m a := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (lowerD h)

theorem powD (k : Nat) : D k (2^k) :=
  ⟨1,by rw [mulComm _ 1,Int.one_mul]⟩

theorem exactD (k : Nat) : ¬ D (k+1) (2^k) := by
  induction k with
  | zero =>
    rintro ⟨t,ht⟩
    change 1 = 2*t at ht
    rw [two] at ht
    cases t with
    | ofNat n =>
      have h : 1=n+n := Int.ofNat.inj ht
      cases n with
      | zero => contradiction
      | succ n => rw [Nat.succ_add,Nat.add_succ] at h; exact Nat.noConfusion (Nat.succ.inj h)
    | negSucc _ => contradiction
  | succ k ih =>
    intro h
    change D (k+2) (2^k*2) at h
    rw [mulComm] at h
    exact ih (halveD h)


-- The first coordinate is split into a lower and an upper half.
abbrev Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

abbrev Word (n : Nat) := Cube n → Int
abbrev lo {n : Nat} (u : Word (n+1)) : Word n := fun x => u (false,x)
abbrev hi {n : Nat} (u : Word (n+1)) : Word n := fun x => u (true,x)
abbrev jump {n : Nat} (u : Word (n+1)) : Word n := fun x => hi u x - lo u x
abbrev join {n : Nat} (u v : Word n) : Word (n+1) :=
  fun x => if x.1 then v x.2 else u x.2

def weight : (n : Nat) → Cube n → Nat
  | 0, _ => 0
  | n+1, s => if s.1 then weight n s.2 + 1 else weight n s.2

-- Unnormalised Walsh sums and products over faces through the origin.
def walsh : (n : Nat) → Word n → Word n
  | 0, u => u
  | n+1, u => fun s => if s.1 then walsh n (lo u) s.2 - walsh n (hi u) s.2
    else walsh n (lo u) s.2 + walsh n (hi u) s.2

def face : (n : Nat) → Word n → Word n
  | 0, u => u
  | n+1, u => fun s => if s.1 then face n (lo u) s.2 * face n (hi u) s.2
    else face n (lo u) s.2

abbrev IntegralAt (n k : Nat) (u : Word n) := ∀ s, D (k+n) (walsh n u s)
abbrev Units {n : Nat} (u : Word n) := ∀ x, Odd (u x)
abbrev Normalized {n : Nat} (u : Word n) := ∀ x, Normal (u x)
abbrev Same (n k : Nat) (u v : Word n) :=
  ∀ s, D (k + weight n s) (face n v s - face n u s)

-- Mixed differences with k extra factors of two.
def Mixed : (n k : Nat) → Word n → Prop
  | 0, k, u => D k (u ())
  | n+1, k, u => Mixed n k (lo u) ∧ Mixed n (k+1) (jump u)

theorem transfer (n k : Nat) (a b : Word n) (e : ∀ x, a x = b x)
    (h : Mixed n k a) : Mixed n k b := by
  induction n generalizing k with
  | zero =>
    change D k (b ())
    rw [← e]
    exact h
  | succ n ih =>
    change Mixed n k (lo a) ∧ Mixed n (k+1) (jump a) at h
    exact And.intro (ih k _ _ (fun x => e (false,x)) h.1)
      (ih (k+1) (jump a) (jump b) (fun x => by unfold jump hi lo; rw [e,e]) h.2)

theorem binary (f : Int → Int → Int) {a b c d : Int} (l : a=b) (r : c=d) : f a c = f b d := by rw [l,r]

theorem walshSub (n : Nat) (u v : Word n) (s : Cube n) :
    walsh n (fun x => u x - v x) s = walsh n u s - walsh n v s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    have l := ih (lo u) (lo v) s
    have r := ih (hi u) (hi v) s
    cases b with
    | false => exact (binary (· + ·) l r).trans (delta _ _ _ _).symm
    | true => exact (binary (· - ·) l r).trans (deltaSwap _ _ _ _)

theorem reverseD {k : Nat} {x y : Int} (h : D k (x-y)) : D k (y-x) := by
  have e := subD (Int.dvd_zero _ : D k 0) h
  rw [show (0:Int) = y-y from (addNeg y).symm,deltaSwap] at e
  have j : y-y=0 := addNeg y
  rw [j,show y-x-0=y-x from Int.add_zero _] at e
  exact e

theorem walshMixed (n k : Nat) (u : Word n) : IntegralAt n k u ↔ Mixed n k u := by
  induction n generalizing k with
  | zero =>
    constructor
    · exact fun h => h ()
    · intro h x
      cases x
      exact h
  | succ n ih =>
    change _ ↔ Mixed n k (lo u) ∧ Mixed n (k+1) (jump u)
    have eq (s : Cube n) : walsh n (jump u) s =
        walsh n (hi u) s - walsh n (lo u) s := walshSub n _ _ _
    have add (x y : Int) : x+y+(x-y)=2*x := by
      rw [two,addAssoc,addComm y,restore]
    constructor
    · intro h
      constructor
      · apply (ih k _).mp
        intro s
        apply halveD
        rw [← add _ (walsh n (hi u) s)]
        exact sumD (h (false,s)) (h (true,s))
      · apply (ih (k+1) _).mp
        intro s
        rw [eq,Nat.succ_add]
        exact reverseD (h (true,s))
    · rintro ⟨l,r⟩ ⟨b,s⟩
      have t := raiseD ((ih k _).mpr l s)
      have f := (ih (k+1) _).mpr r s
      rw [eq,Nat.succ_add] at f
      cases b with
      | true => exact reverseD f
      | false =>
        rw [← add _ (walsh n (hi u) s)] at t
        have p := subD t (reverseD f)
        rw [strip] at p
        exact p


theorem zeroM (n k : Nat) : Mixed n k (fun _ => 0) := by
  induction n generalizing k with
  | zero => exact Int.dvd_zero ((2:Int)^k)
  | succ n ih => exact And.intro (ih k) (ih (k+1))

theorem parts {n k : Nat} {u : Word (n+1)} (h : Mixed (n+1) k u) :
    Mixed n k (lo u) ∧ Mixed n (k+1) (jump u) := h

theorem plusM {n k : Nat} {u v : Word n} (a : Mixed n k u) (b : Mixed n k v) :
    Mixed n k (fun x => u x + v x) := by
  induction n generalizing k with
  | zero => exact sumD (a : D k (u ())) (b : D k (v ()))
  | succ n ih =>
    have p := ih (parts a).2 (parts b).2
    exact And.intro (ih (parts a).1 (parts b).1)
      (transfer n _ _ (jump (fun x => u x + v x))
        (fun x => (delta (hi u x) (hi v x) (lo u x) (lo v x)).symm) p)

theorem minusM {n k : Nat} {u v : Word n} (a : Mixed n k u) (b : Mixed n k v) :
    Mixed n k (fun x => u x - v x) := by
  induction n generalizing k with
  | zero => exact subD (a : D k (u ())) (b : D k (v ()))
  | succ n ih =>
    have p := ih (parts a).2 (parts b).2
    exact And.intro (ih (parts a).1 (parts b).1)
      (transfer n _ _ (jump (fun x => u x - v x))
        (fun x => deltaSwap (hi u x) (lo u x) (hi v x) (lo v x)) p)

theorem weaker {n k : Nat} {u : Word n} (a : Mixed n (k+1) u) : Mixed n k u := by
  induction n generalizing k with
  | zero => exact lowerD (a : D (k+1) (u ()))
  | succ n ih => exact And.intro (ih (parts a).1) (ih (parts a).2)

theorem weakest {n k : Nat} {u : Word n} (a : Mixed n k u) : Mixed n 0 u := by
  induction k with
  | zero => exact a
  | succ _ ih => exact ih (weaker a)

theorem upper {n k : Nat} {u : Word (n+1)} (a : Mixed (n+1) k u) :
    Mixed n k (hi u) :=
  transfer n _ _ _ (fun x => restore (hi u x) (lo u x))
    (plusM (weaker (parts a).2) (parts a).1)

theorem timesM {n k j : Nat} {u v : Word n} (a : Mixed n k u) (b : Mixed n j v) :
    Mixed n (k+j) (fun x => u x * v x) := by
  induction n generalizing k j with
  | zero =>
    have pe (p q : Nat) : (2:Int)^(p+q) = 2^p * 2^q :=
      congrArg Int.ofNat (by
        induction q with
        | zero => exact (Nat.mul_one _).symm
        | succ q ih => exact (congrArg (· * 2) ih).trans (nAssoc _ _ _))
    obtain ⟨x,hx⟩ := (a : D k (u ()))
    obtain ⟨y,hy⟩ := (b : D j (v ()))
    change D (k+j) (u () * v ())
    exact ⟨x*y,by rw [pe,hx,hy,regroup]⟩
  | succ n ih =>
    have p := ih (upper a) (parts b).2
    have q := ih (parts b).1 (parts a).2
    rw [Nat.add_succ,Nat.add_comm j k] at q
    exact And.intro (ih (parts a).1 (parts b).1)
      (transfer n _ _ (jump (fun x => u x * v x))
        (fun x => (stepProd (hi u x) (hi v x) (lo u x) (lo v x)).symm) (plusM p q))

theorem scaleUnit {n k : Nat} {u v : Word n} (a : Mixed n 0 u) (b : Mixed n k v) :
    Mixed n k (fun x => u x * v x) := by
  have h := timesM a b
  rw [Nat.zero_add] at h
  exact h

theorem removeTerm {n k : Nat} {u v w : Word n} (a : Mixed n k u)
    (b : Mixed n k w) (e : ∀ x, u x = v x + w x) : Mixed n k v :=
  transfer n _ _ v (fun x => subEq _ _ _ (e x)) (minusM a b)

theorem cancelUnit {n k : Nat} {u v : Word n} (a : Mixed n 0 u) (o : Units u)
    (h : Mixed n k (fun x => u x * v x)) : Mixed n k v := by
  induction n generalizing k with
  | zero => exact oddCancel (o ()) (h : D k (u () * v ()))
  | succ n ih =>
    have l := ih (parts a).1 (fun x => o (false,x)) (v := lo v) (parts h).1
    have q := timesM l (parts a).2
    have r := removeTerm (parts h).2 q (v := fun x => hi u x * jump v x)
      (fun x => stepProd (hi u x) (hi v x) (lo u x) (lo v x))
    exact And.intro l (ih (upper a) (fun x => o (true,x)) r)

theorem twiceM {n k : Nat} {u : Word n} (h : Mixed n k u) :
    Mixed n (k+1) (fun x => u x + u x) := by
  apply (walshMixed _ _ _).mp
  have e := (walshMixed n k u).mpr h
  have add (d : Nat) (a : Word d) (s : Cube d) :
      walsh d (fun x => a x + a x) s = walsh d a s + walsh d a s := by
    induction d with
    | zero => rfl
    | succ d ih =>
      obtain ⟨b,s⟩ := s
      have p := ih (lo a) s
      have q := ih (hi a) s
      cases b with
      | false => exact (binary (· + ·) p q).trans (swap _ _ _ _)
      | true => exact (binary (· - ·) p q).trans (delta _ _ _ _)
  intro s
  rw [add,← two,Nat.succ_add]
  exact raiseD (e s)


theorem squareDiff (a b : Int) : a*a-b*b = (a-b)*(a+b) := by
  rw [distrib,mulComm (a-b) a,mulComm (a-b) b,mulSub,mulSub,mulComm b a,telescope]

theorem combine {n : Nat} {u v : Word n} (b : Mixed n 0 v)
    (e : Mixed n 1 (fun x => u x-v x)) : Mixed n 1 (fun x => u x+v x) :=
  transfer n _ _ _ (fun x => by rw [← addAssoc,restore]) (plusM e (twiceM b))

theorem squareEven {n : Nat} {v : Word n} (a : Mixed n 0 v) (e : ∀ x, D 1 (v x)) :
    Mixed n 1 (fun x => v x * v x) := by
  induction n with
  | zero => exact pairD (base _) (e ())
  | succ n ih =>
    have t := combine (u := hi v) (parts a).1 (parts a).2
    have p := timesM (parts a).2 t
    exact And.intro (ih (parts a).1 (fun x => e (false,x)))
      (transfer n _ _ (jump (fun x => v x * v x))
        (fun x => (squareDiff (hi v x) (lo v x)).symm) p)

theorem squareExtra {n k : Nat} {v : Word n} (a : Mixed n k v) (e : ∀ x, D 1 (v x)) :
    Mixed n (k+1) (fun x => v x * v x) := by
  cases k with
  | zero => exact squareEven a e
  | succ k =>
    have one (j : Nat) (h : Mixed n (j+1) v) : Mixed n 1 v := by
      induction j with
      | zero => exact h
      | succ _ ih => exact ih (weaker h)
    exact timesM a (one k a)

theorem productError (a b c d : Int) :
    a*b-c*d = a*((b-d)-(a-c)) + ((a-c)*(d+c)+(a-c)*(a-c)) := by
  have r : (d+c)+(a-c) = d+a := by rw [addAssoc,addComm c,restore]
  rw [← distrib,r,distrib (a-c),mulComm (a-c) d,mulComm (a-c) a,
      mulSub a (b-d),addComm (d*(a-c)),← addAssoc,restore,stepProd]

theorem faceMul (n : Nat) (u v : Word n) (s : Cube n) :
    face n (fun x => u x * v x) s = face n u s * face n v s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    cases b with
    | false => exact ih (lo u) (lo v) s
    | true => exact (binary (· * ·) (ih (lo u) (lo v) s)
        (ih (hi u) (hi v) s)).trans (regroup _ _ _ _)

abbrev foldPair {n : Nat} (u : Word (n+1)) : Word n := fun x => lo u x * hi u x

theorem splitFace (n k : Nat) (u v : Word (n+1)) : Same (n+1) k u v ↔
    Same n k (lo u) (lo v) ∧ Same n (k+1) (foldPair u) (foldPair v) := by
  have f (a : Word (n+1)) (s : Cube n) : face n (foldPair a) s =
      face (n+1) a (true,s) := faceMul n (lo a) (hi a) s
  constructor
  · intro h
    refine ⟨fun s => h (false,s),?_⟩
    intro s
    rw [f,f,Nat.succ_add]
    exact h (true,s)
  · rintro ⟨l,r⟩ ⟨b,s⟩
    cases b with
    | false => exact l s
    | true =>
      have p := r s
      rw [f,f,Nat.succ_add] at p
      exact p

theorem foldMixed {n : Nat} {u : Word (n+1)} (a : Mixed (n+1) 0 u) :
    Mixed n 0 (foldPair u) := scaleUnit (parts a).1 (upper a)

theorem foldOdd {n : Nat} {u : Word (n+1)} (a : Units u) :
    Units (foldPair u) := fun x => oddMul (a (false,x)) (a (true,x))

-- Once the lower halves match, taking products along the new direction
-- raises the required precision by one bit. The even square is essential at k=0.
theorem foldStep (n k : Nat) (u v : Word (n+1)) (a : Mixed (n+1) 0 u)
    (ou : Units u) (ov : Units v) (l : Mixed n k (fun x => lo v x - lo u x)) :
    Mixed n (k+1) (fun x => foldPair v x - foldPair u x) ↔
    Mixed n (k+1) (jump (fun x => v x - u x)) := by
  let t : Word n := fun x => lo v x - lo u x
  have p := combine (u := hi u) (parts a).1 (parts a).2
  have q := squareExtra l (fun x => oddDiff (ov (false,x)) (ou (false,x)))
  have r := plusM (timesM l p) q
  have s : Mixed n 0 (lo v) :=
    transfer n 0 _ _ (fun x => restore (lo v x) (lo u x))
      (plusM (weakest l) (parts a).1)
  let z := jump (fun x => v x - u x)
  have e (x : Cube n) : foldPair v x - foldPair u x =
      lo v x * z x + (t x * (hi u x + lo u x) + t x * t x) :=
    productError (lo v x) (hi v x) (lo u x) (hi u x)
  constructor
  · intro h
    exact cancelUnit s (fun x => ov (false,x)) (v := z)
      (removeTerm h r (v := fun x => lo v x * z x) e)
  · intro h
    exact transfer n _ _ _ (fun x => (e x).symm) (plusM (scaleUnit s h) r)


-- A relative criterion at every precision. Only u has to be integral.
theorem relative (n k : Nat) (u v : Word n) (a : Mixed n 0 u)
    (ou : Units u) (ov : Units v) :
    Mixed n k (fun x => v x-u x) ↔ Same n k u v := by
  induction n generalizing k with
  | zero =>
    constructor
    · intro h s
      cases s
      exact h
    · exact fun h => h ()
  | succ n ih =>
    have low := ih k (lo u) (lo v) (parts a).1 (fun x => ou (false,x))
      (fun x => ov (false,x))
    have both := ih (k+1) _ _ (foldMixed a) (foldOdd ou) (foldOdd ov)
    constructor
    · intro h
      have l := (parts h).1
      exact (splitFace _ _ _ _).mpr ⟨low.mp l,both.mp
        ((foldStep n k u v a ou ov l).mpr (parts h).2)⟩
    · intro h
      obtain ⟨p,q⟩ := (splitFace _ _ _ _).mp h
      have l := low.mpr p
      exact And.intro l ((foldStep n k u v a ou ov l).mp (both.mpr q))

theorem relativeWalsh (n k : Nat) (u v : Word n) (a : IntegralAt n 0 u)
    (ou : Units u) (ov : Units v) :
    (∀ s, D (k+n) (walsh n v s - walsh n u s)) ↔
      ∀ s, D (k+weight n s) (face n v s - face n u s) := by
  have p := (walshMixed n k _).trans (relative n k u v ((walshMixed n 0 u).mp a) ou ov)
  constructor
  · intro h
    apply p.mp
    intro s
    rw [walshSub]
    exact h s
  · intro h s
    have r := p.mpr h s
    rw [walshSub] at r
    exact r

theorem ones (n : Nat) : Mixed n 0 (fun _ => 1) := by
  induction n with
  | zero => exact base _
  | succ n ih => exact And.intro ih (zeroM n 1)

theorem faceOne (n : Nat) (s : Cube n) : face n (fun _ => 1) s = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    cases b with
    | false => exact ih s
    | true => exact binary (· * ·) (ih s) (ih s)

theorem productCriterion (n : Nat) (v : Word n) (ov : Units v) :
    IntegralAt n 0 v ↔ ∀ s, D (weight n s) (face n v s - 1) := by
  have t := relative n 0 (fun _ => 1) v (ones n) (fun _ => oddOne) ov
  constructor
  · intro h s
    have q := t.mp (minusM ((walshMixed n 0 v).mp h) (ones n)) s
    rw [faceOne,Nat.zero_add] at q
    exact q
  · intro h
    have p : Same n 0 (fun _ => 1) v := by
      intro s
      rw [faceOne,Nat.zero_add]
      exact h s
    apply (walshMixed n 0 v).mpr
    exact transfer n _ _ _ (fun x => restore (v x) 1) (plusM (t.mpr p) (ones n))

theorem joinTest (n : Nat) (u v : Word n) (a : IntegralAt n 0 u)
    (ou : Units u) (ov : Units v) :
    IntegralAt (n+1) 0 (join u v) ↔ Same n 1 u v := by
  have aa := (walshMixed n 0 u).mp a
  have t := relative n 1 u v aa ou ov
  constructor
  · intro h
    exact t.mp (parts ((walshMixed _ _ _).mp h)).2
  · intro h
    exact (walshMixed _ _ _).mpr (And.intro aa (t.mpr h))

theorem faceOdd (n : Nat) (u : Word n) (ou : Units u) (s : Cube n) :
    Odd (face n u s) := by
  induction n with
  | zero => exact ou s
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    have l := ih (lo u) (fun x => ou (false,x)) s
    cases b with
    | false => exact l
    | true => exact oddMul l (ih (hi u) (fun x => ou (true,x)) s)

theorem normMul {a b : Int} (ha : Normal a) (hb : Normal b) : Normal (a*b) := by
  have h := stepProd a b 1 1
  rw [Int.one_mul,Int.one_mul,mulComm a (b-1)] at h
  unfold Normal
  rw [h]
  exact sumD (timesD hb _) ha

theorem faceNorm (n : Nat) (u : Word n) (ou : Normalized u) (s : Cube n) :
    Normal (face n u s) := by
  induction n with
  | zero => exact ou s
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    have l := ih (lo u) (fun x => ou (false,x)) s
    cases b with
    | false => exact l
    | true => exact normMul l (ih (hi u) (fun x => ou (true,x)) s)

theorem oddOfNorm {n : Nat} {u : Word n} (h : Normalized u) : Units u :=
  fun x => lowerD (h x)

theorem chainD {k : Nat} {a b c : Int} (p : D k (a-b)) (q : D k (b-c)) : D k (a-c) :=
  (telescope a b c) ▸ sumD p q

theorem joinNormalized (n : Nat) (u v : Word n) (a : IntegralAt n 0 u)
    (ou : Normalized u) (ov : Normalized v) :
    IntegralAt (n+1) 0 (join u v) ↔
    ∀ s, 2 ≤ weight n s → D (weight n s+1) (face n v s - face n u s) := by
  have t := joinTest n u v a (oddOfNorm ou) (oddOfNorm ov)
  constructor
  · intro h s _
    have p := t.mp h s
    rw [Nat.add_comm] at p
    exact p
  · intro h
    apply t.mpr
    intro s
    rw [Nat.add_comm]
    have e := chainD (faceNorm n v ov s) (reverseD (faceNorm n u ou s))
    cases e' : weight n s with
    | zero => exact lowerD e
    | succ d =>
      cases d with
      | zero => exact e
      | succ d =>
        have p : 2 ≤ weight n s := by rw [e']; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
        have q := h s p
        rw [e'] at q
        exact q

-- Finite geometric series give inverses at any prescribed precision.
def inv : Nat → Int → Int
  | 0, _ => 1
  | k+1, a => 1+(1-a)*inv k a

theorem invNormal (k : Nat) (a : Int) (h : Normal a) : Normal (inv k a) := by
  cases k with
  | zero => exact ⟨0,rfl⟩
  | succ k =>
    change D 2 (1 + (1-a)*inv k a - 1)
    rw [addComm,strip]
    exact timesD (reverseD h) _

theorem invCorrect (k : Nat) (a : Int) (h : Odd a) : D k (a * inv k a - 1) := by
  induction k with
  | zero => exact base _
  | succ k ih =>
    have p := pairD ih (reverseD h)
    have eq (x : Int) : a*(1+(1-a)*x)-1 = (a*x-1)*(1-a) := by
      rw [distrib,mulComm a 1,Int.one_mul,← mulAssoc,mulComm a (1-a),
          mulAssoc,mulComm (a*x-1),mulSub,mulComm (1-a) 1,Int.one_mul]
      rw [addComm a,show (1:Int)-a = -(a-1) from by
        change 1 + -a = -(a + -1)
        rw [negSum,Int.neg_neg,addComm]]
      change _ + a + -1 = _ + -(-(a-1))
      rw [Int.neg_neg,addAssoc]; rfl
    change D (k+1) (a*(1+(1-a)*inv k a)-1)
    rw [eq]
    exact p

theorem mulCongr {k : Nat} {a b c d : Int} (l : D k (a-c)) (r : D k (b-d)) :
    D k (a*b-c*d) := by
  rw [stepProd,mulComm a (b-d),mulComm d (a-c)]
  exact sumD (timesD r _) (timesD l _)

theorem ratio (k : Nat) (a b : Int) (ha : Odd a) :
    D k (a*(inv k a*b)-b) := by
  have t := timesD (invCorrect k a ha) b
  rw [mulComm _ b,mulSub,mulComm b 1,Int.one_mul,mulComm b,mulAssoc] at t
  exact t

-- Every assignment of normal face products is possible, at a common
-- finite precision. This also permits a separate modulus on each face.
def render : (n k : Nat) → Word n → Word n
  | 0, _, p => p
  | n+1, k, p => join (render n k (lo p))
      (render n k (fun s => inv k (lo p s)*hi p s))

theorem prescribe (n k : Nat) (p : Word n) (hp : Normalized p) :
    Normalized (render n k p) ∧ ∀ s, D k (face n (render n k p) s - p s) := by
  induction n with
  | zero =>
    exact ⟨hp,fun s => by
      change D k (p s - p s)
      rw [show p s-p s=0 from addNeg _]
      exact Int.dvd_zero _⟩
  | succ n ih =>
    let r : Word n := fun s => inv k (lo p s)*hi p s
    have hr : Normalized r := fun s =>
      normMul (invNormal k _ (hp (false,s))) (hp (true,s))
    obtain ⟨hu,eu⟩ := ih (lo p) (fun s => hp (false,s))
    obtain ⟨hv,ev⟩ := ih r hr
    constructor
    · rintro ⟨b,x⟩
      cases b with
      | false => exact hu x
      | true => exact hv x
    · rintro ⟨b,s⟩
      cases b with
      | false => exact eu s
      | true =>
        exact chainD (mulCongr (eu s) (ev s))
          (ratio k _ (hi p s) (lowerD (hp (false,s))))

theorem bound (n : Nat) (s : Cube n) : weight n s ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    cases b with
    | false => exact Nat.le.step (ih s)
    | true => exact Nat.succ_le_succ (ih s)


-- Prescribe exactly which faces lose the next bit, keeping all current bits.
def offset (d : Nat) (b : Bool) : Int := if b then 2^d else 0

theorem offsetD (d : Nat) (b : Bool) : D d (offset d b) := by
  cases b with
  | false => exact Int.dvd_zero _
  | true => exact powD _

theorem nextD (d : Nat) (b : Bool) {x y : Int}
    (h : D (d+1) (x-(y+offset d b))) : D (d+1) (x-y) ↔ b = false := by
  cases b with
  | false =>
    change D (d+1) (x-(y+0)) at h
    rw [Int.add_zero] at h
    exact ⟨fun _ => rfl,fun _ => h⟩
  | true =>
    constructor
    · intro p
      have r := chainD (reverseD h) p
      change D (d+1) (y+2^d-y) at r
      rw [addComm,strip] at r
      exact False.elim (exactD d r)
    · intro e
      contradiction

def perturb (n k : Nat) (u : Word n) (bits : Cube n → Bool) : Word n :=
  render n (k+n+1) (fun s => face n u s + offset (k+weight n s) (bits s))

theorem extendPrecision (n k : Nat) (u : Word n) (ou : Normalized u) (bits : Cube n → Bool)
    (active : ∀ s, bits s = true → 2 ≤ k + weight n s) :
    let v := perturb n k u bits
    Normalized v ∧ Same n k u v ∧
      ∀ s, D ((k+weight n s)+1) (face n v s-face n u s) ↔ bits s = false := by
  let p : Word n := fun s => face n u s + offset (k+weight n s) (bits s)
  have hp : Normalized p := by
    intro s
    have l := faceNorm n u ou s
    have r : D 2 (offset (k+weight n s) (bits s)) := by
      cases h : bits s with
      | false => exact Int.dvd_zero _
      | true => exact downD (active s h) (powD _)
    change D 2 (face n u s + offset (k+weight n s) (bits s) - 1)
    rw [addComm,Int.sub_eq_add_neg,addAssoc]
    exact sumD r l
  let v := perturb n k u bits
  obtain ⟨hv,e⟩ := prescribe n (k+n+1) p hp
  have r (s : Cube n) : D ((k+weight n s)+1) (face n v s - p s) :=
    downD (Nat.succ_le_succ (Nat.add_le_add_left (bound n s) k)) (e s)
  refine ⟨hv,?_,fun s => nextD _ _ (r s)⟩
  intro s
  apply chainD (lowerD (r s))
  change D _ (face n u s + offset _ _ - face n u s)
  rw [addComm,strip]
  exact offsetD _ _

theorem recoverIntegral (n : Nat) (u v : Word n) (a : IntegralAt n 0 u)
    (ou : Units u) (ov : Units v) (e : Same n 0 u v) : IntegralAt n 0 v := by
  have h := (walshMixed _ _ _).mp a
  have q := (relative n 0 u v h ou ov).mpr e
  exact (walshMixed _ _ _).mpr
    (transfer n _ _ _ (fun x => restore (v x) (u x)) (plusM q h))

theorem independentBits (n k : Nat) (u : Word n) (a : IntegralAt n 0 u) (ou : Normalized u)
    (bits : Cube n → Bool) (active : ∀ s, bits s = true → 2 ≤ k + weight n s) :
    let v := perturb n k u bits
    Normalized v ∧ IntegralAt n 0 v ∧
      (∀ s, D (k+n) (walsh n v s - walsh n u s)) ∧
      (∀ s, D ((k+weight n s)+1) (face n v s-face n u s) ↔ bits s = false) ∧
      ((∀ s, D ((k+1)+n) (walsh n v s - walsh n u s)) ↔ ∀ s, bits s = false) := by
  let v := perturb n k u bits
  obtain ⟨hv,p,q⟩ := extendPrecision n k u ou bits active
  have t (j : Nat) := relativeWalsh n j u v a (oddOfNorm ou) (oddOfNorm hv)
  have z := (relative n k u v ((walshMixed _ _ _).mp a) (oddOfNorm ou) (oddOfNorm hv)).mpr p
  have g := (walshMixed n 0 u).mp a
  have iv := (walshMixed n 0 v).mpr
    (transfer n _ _ _ (fun x => restore (v x) (u x)) (plusM (weakest z) g))
  refine ⟨hv,iv,(t k).mpr p,q,?_⟩
  constructor
  · intro h s
    have r := (t (k+1)).mp h s
    rw [Nat.succ_add] at r
    exact (q s).mp r
  · intro h
    apply (t (k+1)).mpr
    intro s
    rw [Nat.succ_add]
    exact (q s).mpr (h s)

theorem sharpJoin (n : Nat) (u : Word n) (a : IntegralAt n 0 u) (ou : Normalized u)
    (bits : Cube n → Bool) (active : ∀ s, bits s = true → 2 ≤ weight n s) :
    let v := perturb n 0 u bits
    Normalized v ∧ IntegralAt n 0 v ∧
      (∀ s, D (weight n s+1) (face n v s-face n u s) ↔ bits s = false) ∧
      (IntegralAt (n+1) 0 (join u v) ↔ ∀ s, bits s = false) := by
  have h (s : Cube n) (e : bits s = true) : 2 ≤ 0+weight n s := by
    rw [Nat.zero_add]
    exact active s e
  let v := perturb n 0 u bits
  obtain ⟨ov,b,_,q,_⟩ := independentBits n 0 u a ou bits h
  have e (s : Cube n) : D (weight n s+1) (face n v s-face n u s) ↔ bits s = false := by
    have p := q s
    rw [Nat.zero_add] at p
    exact p
  refine ⟨ov,b,e,?_⟩
  have t := joinTest n u v a (oddOfNorm ou) (oddOfNorm ov)
  constructor
  · intro r s
    have p := t.mp r s
    rw [Nat.add_comm] at p
    exact (e s).mp p
  · intro r
    apply t.mpr
    intro s
    rw [Nat.add_comm]
    exact (e s).mpr (r s)


-- A recursive parity split keeps the Boolean colour computational.
inductive Split (a : Int) : Type where
  | even (x : Int) (h : a = 2*x)
  | odd (x : Int) (h : a = 2*x+1)

def nextSplit (a : Int) : Split a → Split (a+1)
  | .even x h => .odd x (congrArg (· + 1) h)
  | .odd x h => .even (x+1) (by rw [h,addAssoc,distrib]; rfl)

def splitNat : (n : Nat) → Split (Int.ofNat n)
  | 0 => .even 0 rfl
  | n+1 => nextSplit _ (splitNat n)

def opposite (a : Int) : Split a → Split (-a)
  | .even x h => .even (-x) (by rw [h,mulNeg])
  | .odd x h => .odd (-x-1) (by
    rw [h,negSum,mulSub,mulNeg]
    change -(2*x) + -1 = -(2*x) + (-2) + 1
    rw [addAssoc]; rfl)

def splitInt : (a : Int) → Split a
  | .ofNat n => splitNat n
  | .negSucc n => opposite _ (splitNat (n+1))

theorem oddFail (x : Int) : ¬ D 1 (2*x+1) := by
  intro h
  have t := subD h (raiseD (base x))
  rw [addComm,strip] at t
  exact exactD 0 t

def canDivide : (d : Nat) → (a : Int) → Decidable (D d a)
  | 0, a => isTrue (base a)
  | d+1, a =>
    match splitInt a with
    | .even x h =>
      match canDivide d x with
      | isTrue p => isTrue (by rw [h]; exact raiseD p)
      | isFalse p => isFalse (by rw [h]; exact fun r => p (halveD r))
    | .odd x h => isFalse (by
      rw [h]
      exact fun r => oddFail x (downD (Nat.succ_le_succ (Nat.zero_le _)) r))

def bit (d : Nat) (x : Int) : Bool :=
  match canDivide (d+1) x with
  | isTrue _ => false
  | isFalse _ => true

theorem bitZero (d : Nat) (x : Int) : bit d x = false ↔ D (d+1) x := by
  unfold bit
  cases canDivide (d+1) x with
  | isTrue p => exact ⟨fun _ => p,fun _ => rfl⟩
  | isFalse p => exact ⟨by intro h; contradiction,fun q => False.elim (p q)⟩

theorem boolEq {a b : Bool} (e : a=false ↔ b=false) : a=b := by
  cases a with
  | false => exact (e.mp rfl).symm
  | true =>
    cases b with
    | false => exact e.mpr rfl
    | true => rfl

theorem residueBit (d : Nat) (x : Int) (p : D d x) :
    D (d+1) (x - offset d (bit d x)) := by
  cases e : bit d x with
  | false =>
    change D (d+1) (x-0)
    rw [show x-0=x from Int.add_zero _]
    exact (bitZero d x).mp e
  | true =>
    obtain ⟨t,ht⟩ := p
    cases splitInt t with
    | even z hz =>
      have h : D (d+1) x := ⟨z,by
        change x=2^d*2*z
        rw [ht,hz,mulAssoc]⟩
      have f := (bitZero d x).mpr h
      rw [e] at f
      contradiction
    | odd z hz =>
      change D (d+1) (x-2^d)
      exact ⟨z,by
        change x-2^d=2^d*2*z
        rw [ht,hz,distrib,mulComm _ 1,Int.one_mul,strip,mulAssoc]⟩

theorem matchBit {d : Nat} {x y : Int} (p : D d x) (q : D d y) :
    D (d+1) (x-y) ↔ bit d x = bit d y := by
  constructor
  · intro e
    apply boolEq
    have t := bitZero d x
    have v := bitZero d y
    constructor
    · intro h
      have r := subD (t.mp h) e
      have a : x-(x-y) = y := subEq _ _ _ (by rw [addComm,restore])
      rw [a] at r
      exact v.mpr r
    · intro h
      have r := sumD e (v.mp h)
      rw [restore] at r
      exact t.mpr r
  · intro h
    have r := residueBit d x p
    rw [h] at r
    exact chainD r (reverseD (residueBit d y q))


-- Centred at an integral u, the colour is the next bit of each face
-- product difference. The two inputs must belong to the current class.
abbrev Palette (n k : Nat) (b : Cube n → Bool) :=
  ∀ s, b s = true → 2 ≤ k + weight n s

def colour (n k : Nat) (u v : Word n) (s : Cube n) : Bool :=
  bit (k + weight n s) (face n v s - face n u s)

theorem colourRange (n k : Nat) (u v : Word n) (a : Normalized u) (b : Normalized v) :
    Palette n k (colour n k u v) := by
  intro s h
  have q := chainD (faceNorm n v b s) (reverseD (faceNorm n u a s))
  unfold colour at h
  cases e : k + weight n s with
  | zero =>
    rw [e] at h
    have f := (bitZero 0 _).mpr (lowerD q)
    rw [h] at f
    contradiction
  | succ d =>
    cases d with
    | zero =>
      rw [e] at h
      have f := (bitZero 1 _).mpr q
      rw [h] at f
      contradiction
    | succ d => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem colourLaw (n k : Nat) (u v w : Word n) (p : Same n k u v) (q : Same n k u w) :
    Same n (k+1) v w ↔ ∀ s, colour n k u v s = colour n k u w s := by
  have t (s : Cube n) :
      D ((k+1)+weight n s) (face n w s-face n v s) ↔
      colour n k u v s = colour n k u w s := by
    have r := matchBit (q s) (p s)
    rw [deltaSwap,show face n u s-face n u s=0 from addNeg _,
        show face n w s-face n v s-0=face n w s-face n v s from Int.add_zero _] at r
    rw [Nat.succ_add]
    exact ⟨fun e => (r.mp e).symm,fun e => r.mpr e.symm⟩
  exact ⟨fun h s => (t s).mp (h s),fun h s => (t s).mpr (h s)⟩

theorem colourSection (n k : Nat) (u : Word n) (a : Normalized u)
    (b : Cube n → Bool) (hb : Palette n k b) :
    let v := perturb n k u b
    Normalized v ∧ Same n k u v ∧ ∀ s, colour n k u v s = b s := by
  obtain ⟨e,p,q⟩ := extendPrecision n k u a b hb
  exact ⟨e,p,fun s => boolEq ((bitZero _ _).trans (q s))⟩

abbrev Matches (n k : Nat) (u v : Word n) :=
  ∀ s, D (k+n) (walsh n v s - walsh n u s)

theorem precisionColour (n k : Nat) (u v w : Word n) (a : IntegralAt n 0 u)
    (hu : Normalized u) (hv : Normalized v) (hw : Normalized w)
    (p : Matches n k u v) (q : Matches n k u w) :
    Matches n (k+1) v w ↔ ∀ s, colour n k u v s = colour n k u w s := by
  have i := oddOfNorm hu
  have j := oddOfNorm hv
  have r := oddOfNorm hw
  have t := (relativeWalsh n k u v a i j).mp p
  have l := (relativeWalsh n k u w a i r).mp q
  have e : Same n 0 u v := by
    intro s
    rw [Nat.zero_add]
    exact downD (Nat.le_add_left _ _) (t s)
  have iv := recoverIntegral n u v a i j e
  exact (relativeWalsh n (k+1) v w iv j r).trans (colourLaw n k u v w t l)

-- Specialise to one quadratic step. No reference word needs to be stored.
def shade (n : Nat) (v : Word n) (s : Cube n) := bit (weight n s) (face n v s - 1)

theorem shadeRange (n : Nat) (v : Word n) (hv : Normalized v) (s : Cube n)
    (h : shade n v s = true) : 2 ≤ weight n s := by
  have p := colourRange n 0 (fun _ => 1) v (fun _ => ⟨0,rfl⟩) hv s
  unfold colour at p
  rw [faceOne,Nat.zero_add] at p
  exact p h

theorem oneClass (n : Nat) (v : Word n) (a : IntegralAt n 0 v) (hv : Normalized v) :
    Same n 0 (fun _ => 1) v := by
  intro s
  rw [faceOne,Nat.zero_add]
  exact (productCriterion n v (oddOfNorm hv)).mp a s

theorem shadeEq (n : Nat) (v : Word n) (s : Cube n) :
    colour n 0 (fun _ => 1) v s = shade n v s := by
  unfold colour
  rw [faceOne,Nat.zero_add]
  rfl

theorem joinColour (n : Nat) (v w : Word n) (a : IntegralAt n 0 v) (b : IntegralAt n 0 w)
    (hv : Normalized v) (hw : Normalized w) :
    IntegralAt (n+1) 0 (join v w) ↔ ∀ s, shade n v s = shade n w s := by
  have t := (joinTest n v w a (oddOfNorm hv) (oddOfNorm hw)).trans
    (colourLaw n 0 _ _ _ (oneClass n v a hv) (oneClass n w b hw))
  constructor
  · intro h s
    rw [← shadeEq,← shadeEq]
    exact t.mp h s
  · intro h
    apply t.mpr
    intro s
    rw [shadeEq,shadeEq]
    exact h s

abbrev Available (n : Nat) (b : Cube n → Bool) :=
  ∀ s, b s = true → 2 ≤ weight n s

def witness (n : Nat) (b : Cube n → Bool) : Word n := perturb n 0 (fun _ => 1) b

theorem shadeOnto (n : Nat) (b : Cube n → Bool) (hb : Available n b) :
    Normalized (witness n b) ∧ IntegralAt n 0 (witness n b) ∧
    ∀ s, shade n (witness n b) s = b s := by
  have p : Palette n 0 b := by
    intro s e
    rw [Nat.zero_add]
    exact hb s e
  have h : Normalized (n := n) (fun _ => 1) := fun _ => ⟨0,rfl⟩
  obtain ⟨a,t,q⟩ := colourSection n 0 _ h b p
  have g := (walshMixed n 0 _).mpr (ones n)
  exact ⟨a,recoverIntegral n _ _ g (oddOfNorm h) (oddOfNorm a) t,
    fun s => (shadeEq n _ s).symm.trans (q s)⟩

-- Every colouring that makes monochromatic pairs join separates our
-- explicit representatives. Equality of masks is stated pointwise.
theorem optimalColour (n : Nat) {α : Type} (c : Word n → α)
    (safe : ∀ v w, Normalized v → Normalized w → IntegralAt n 0 v →
      IntegralAt n 0 w → c v = c w → IntegralAt (n+1) 0 (join v w))
    (b d : Cube n → Bool) (hb : Available n b) (hd : Available n d)
    (e : c (witness n b) = c (witness n d)) : ∀ s, b s = d s := by
  obtain ⟨p,a,x⟩ := shadeOnto n b hb
  obtain ⟨q,r,y⟩ := shadeOnto n d hd
  have h := (joinColour n _ _ a r p q).mp (safe _ _ p q a r e)
  intro s
  rw [← x,← y]
  exact h s


-- With one common modulus the product transform preserves and reflects
-- congruence on all odd inputs, including nonintegral ones.
theorem uniform (n m : Nat) (u v : Word n) (ou : Units u) (ov : Units v) :
    (∀ s, D m (face n v s - face n u s)) ↔ ∀ x, D m (v x-u x) := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    have l := ih (lo u) (lo v) (fun x => ou (false,x)) (fun x => ov (false,x))
    have r := ih (hi u) (hi v) (fun x => ou (true,x)) (fun x => ov (true,x))
    constructor
    · intro h
      have t (s : Cube n) : D m (face n (lo v) s-face n (lo u) s) := h (false,s)
      have q (s : Cube n) : D m (face n (hi v) s-face n (hi u) s) := by
        let a := face n (lo v) s
        let b := face n (hi v) s
        let c := face n (lo u) s
        let d := face n (hi u) s
        have p : D m (a*b-c*d) := h (true,s)
        rw [stepProd,mulComm d (a-c)] at p
        have y := subD p (timesD (t s) d)
        rw [strip] at y
        exact oddCancel (faceOdd n (lo v) (fun x => ov (false,x)) s) y
      rintro ⟨b,x⟩
      cases b with
      | false => exact l.mp t x
      | true => exact r.mp q x
    · intro h
      have t := l.mpr (fun x => h (false,x))
      have q := r.mpr (fun x => h (true,x))
      rintro ⟨b,s⟩
      cases b with
      | false => exact t s
      | true => exact mulCongr (t s) (q s)

-- Count eligible coordinates by summing their indicators over the cube.
def total : (n : Nat) → (Cube n → Nat) → Nat
  | 0, f => f ()
  | n+1, f => total n (fun s => f (false,s)) + total n (fun s => f (true,s))

theorem totalEq (n : Nat) (a b : Cube n → Nat) (h : ∀ s, a s = b s) :
    total n a = total n b := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    have l := ih (fun s => a (false,s)) (fun s => b (false,s)) (fun s => h (false,s))
    have r := ih (fun s => a (true,s)) (fun s => b (true,s)) (fun s => h (true,s))
    change total n (fun s => a (false,s)) + total n (fun s => a (true,s)) =
      total n (fun s => b (false,s)) + total n (fun s => b (true,s))
    rw [l,r]

def slots (n k : Nat) := total n (fun s => if 2 ≤ k + weight n s then 1 else 0)

theorem splitSlots (n k : Nat) : slots (n+1) k = slots n k + slots n (k+1) := by
  apply congrArg (slots n k + ·)
  apply totalEq n (fun s => if 2 ≤ k + (weight n s+1) then 1 else 0)
  intro s
  rw [Nat.succ_add]
  rfl

theorem twiceNat (m : Nat) : m+m = m*2 := by
  rw [Nat.mul_succ,Nat.mul_one]

theorem allSlots (n k : Nat) : slots n (k+2) = 2^n := by
  induction n generalizing k with
  | zero =>
    change (if 2 ≤ k+2+0 then 1 else 0) = 1
    have h : 2 ≤ k+2+0 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
    exact ite_eq_left h
  | succ n ih =>
    rw [splitSlots,ih k,ih (k+1),twiceNat,Nat.pow_succ]

theorem linearSlots (n : Nat) : slots n 1 + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [splitSlots,allSlots n 0,Nat.add_assoc,Nat.add_comm (2^n) 1,← Nat.add_assoc,
      ih,twiceNat,Nat.pow_succ]

theorem sharpCount (n : Nat) : slots n 0 + (n+1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [splitSlots,Nat.add_assoc,← Nat.add_assoc (slots n 1),Nat.add_comm (slots n 1),
      Nat.add_assoc,linearSlots,← Nat.add_assoc,ih,twiceNat,Nat.pow_succ]



-- The original pointwise modulus cannot lose a bit at even one chosen label.
def pulse : (n : Nat) → Cube n → Int → Word n
  | 0, _, a => fun _ => a
  | n+1, t, a => if t.1 then join (fun _ => 0) (pulse n t.2 a)
      else join (pulse n t.2 a) (fun _ => 0)

theorem pulseHere (n : Nat) (t : Cube n) (a : Int) : pulse n t a t = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := t
    cases b <;> exact ih x

theorem pulseAway (n : Nat) (t x : Cube n) (a : Int) (e : x ≠ t) :
    pulse n t a x = 0 := by
  induction n with
  | zero => cases x; cases t; exact False.elim (e rfl)
  | succ n ih =>
    obtain ⟨b,t⟩ := t
    obtain ⟨c,x⟩ := x
    cases b <;> cases c
    · exact ih t x (fun h => e (congrArg (fun y => (false,y)) h))
    · rfl
    · rfl
    · exact ih t x (fun h => e (congrArg (fun y => (true,y)) h))

theorem walshZero (n : Nat) (s : Cube n) : walsh n (fun _ => 0) s = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    cases b with
    | false => exact binary (· + ·) (ih s) (ih s)
    | true => exact binary (· - ·) (ih s) (ih s)

theorem pulseWalsh (n : Nat) (t s : Cube n) (a : Int) :
    walsh n (pulse n t a) s = a ∨ walsh n (pulse n t a) s = -a := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    obtain ⟨b,t⟩ := t
    obtain ⟨c,s⟩ := s
    let x := walsh n (pulse n t a) s
    let y := walsh n (fun _ => 0) s
    have e : y=0 := walshZero n s
    have h : x=a ∨ x= -a := ih t s
    cases b <;> cases c
    · change x+y=a ∨ x+y= -a
      rw [e,Int.add_zero]
      exact h
    · change x-y=a ∨ x-y= -a
      rw [e,show x-0=x from Int.add_zero _]
      exact h
    · change y+x=a ∨ y+x= -a
      rw [e,addComm,Int.add_zero]
      exact h
    · change y-x=a ∨ y-x= -a
      rw [e,show 0-x= -x from (addComm 0 (-x)).trans (Int.add_zero _)]
      cases h with
      | inl f => exact Or.inr (congrArg Neg.neg f)
      | inr f => rw [f,Int.neg_neg]; exact Or.inl rfl

theorem negD {k : Nat} {x : Int} (p : D k x) : D k (-x) := by
  have q := subD (Int.dvd_zero _ : D k 0) p
  change D k (0+ -x) at q
  rw [addComm,Int.add_zero] at q
  exact q

theorem shifted (n : Nat) (u z : Word n) (s : Cube n) :
    walsh n (fun x => z x + u x) s - walsh n u s = walsh n z s := by
  have ext (j : Nat) (a b : Word j) (p : ∀ x, a x = b x) (r : Cube j) :
      walsh j a r = walsh j b r := by
    induction j with
    | zero => exact p r
    | succ j ih =>
      obtain ⟨d,r⟩ := r
      have l := ih (lo a) (lo b) (fun x => p (false,x)) r
      have h := ih (hi a) (hi b) (fun x => p (true,x)) r
      cases d with
      | false => exact binary (· + ·) l h
      | true => exact binary (· - ·) l h
  rw [← walshSub]
  exact ext n _ _ (fun x => strip (z x) (u x)) s

theorem normalizedAdd {n : Nat} {u z : Word n} (h : Normalized u)
    (p : ∀ x, D 2 (z x)) : Normalized (fun x => z x + u x) := by
  intro x
  change D 2 (z x+u x+ -1)
  rw [addAssoc]
  exact sumD (p x) (h x)

theorem oneLabelSharp (n : Nat) (hn : 2 ≤ n) (u : Word n) (t : Cube n)
    (a : IntegralAt n 0 u) (h : Normalized u) :
    ∃ v : Word n, Normalized v ∧ IntegralAt n 0 v ∧
      v t = 2^n + u t ∧ (∀ x, x ≠ t → v x = u x) ∧
      ¬ IntegralAt (n+1) 0 (join u v) := by
  let z := pulse n t (2^n)
  let v : Word n := fun x => z x + u x
  have norm : Normalized v := by
    apply normalizedAdd h
    intro x
    have p (j : Nat) (b c : Cube j) (m : Int) (e : D 2 m) : D 2 (pulse j b m c) := by
      induction j with
      | zero => exact e
      | succ j ih =>
        obtain ⟨i,b⟩ := b
        obtain ⟨l,c⟩ := c
        cases i <;> cases l
        · exact ih b c
        · exact Int.dvd_zero _
        · exact Int.dvd_zero _
        · exact ih b c
    exact p n t x _ (downD hn (powD n))
  have f (s : Cube n) : walsh n v s-walsh n u s = 2^n ∨
      walsh n v s-walsh n u s = -(2^n) := by
    change walsh n (fun x => z x + u x) s - walsh n u s = _ ∨
      walsh n (fun x => z x + u x) s - walsh n u s = _
    rw [shifted]
    exact pulseWalsh n t s _
  refine ⟨v,norm,?_,?_,?_,?_⟩
  · intro s
    have p : D (0+n) (walsh n v s-walsh n u s) := by
      rw [Nat.zero_add]
      cases f s with
      | inl j => rw [j]; exact powD n
      | inr j => rw [j]; exact negD (powD n)
    have q := sumD p (a s)
    rw [restore] at q
    exact q
  · exact congrArg (· + u t) (pulseHere n t _)
  · intro x e
    change pulse n t (2^n) x + u x = u x
    rw [pulseAway _ _ _ _ e,addComm,Int.add_zero]
  · intro j
    have r := (joinTest n u v a (oddOfNorm h) (oddOfNorm norm)).mp j
    have y := (relativeWalsh n 1 u v a (oddOfNorm h) (oddOfNorm norm)).mpr r t
    rw [Nat.add_comm] at y
    cases f t with
    | inl e => rw [e] at y; exact exactD n y
    | inr e =>
      rw [e] at y
      have bad := negD y
      rw [Int.neg_neg] at bad
      exact exactD n bad


theorem constantM (n k : Nat) (c : Int) (h : D k c) : Mixed n k (fun _ => c) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact And.intro ih (transfer n _ _ (jump (fun _ => c))
      (fun _ => (addNeg c).symm) (zeroM n (k+1)))

-- The separate modulus is optimal, yet its full vector distinguishes
-- compatible pairs even after both halves have passed integrality.
theorem strictGain (n : Nat) (hn : 2 ≤ n) (u : Word n) (a : IntegralAt n 0 u)
    (h : Normalized u) :
    let v : Word n := fun x => 4 + u x
    Normalized v ∧ IntegralAt n 0 v ∧ IntegralAt (n+1) 0 (join u v) ∧
      ∀ x, ¬ D (n+1) (v x-u x) := by
  let v : Word n := fun x => 4 + u x
  have c : D 2 4 := powD 2
  have m := (walshMixed n 0 u).mp a
  have b : Mixed n 1 (fun x => v x - u x) :=
    transfer n _ _ _ (fun x => (strip 4 (u x)).symm) (constantM n 1 4 (lowerD c))
  refine ⟨normalizedAdd h (fun _ => c),?_,?_,?_⟩
  · exact (walshMixed n 0 v).mpr (plusM (constantM n 0 4 (base _)) m)
  · exact (walshMixed (n+1) 0 (join u v)).mpr (And.intro m b)
  · intro x bad
    change D (n+1) (4+u x-u x) at bad
    rw [strip] at bad
    exact exactD 2 (downD (Nat.succ_le_succ hn) bad)

end CubeGlue
