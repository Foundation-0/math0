import A278847.Permanent
namespace Lift

def Cong (p x y : Int) := ∃ w : Int, x=y+p*w
abbrev sq (p : Int) := p*p
abbrev cube (p : Int) := sq p*p

theorem same (p x : Int) : Cong p x x := ⟨0,by rw [mz,az]⟩
theorem dropTerm {p x : Int} (h : p ∣ x) : Cong p x 0 := by
  obtain ⟨w,e⟩ := h
  exact ⟨w,by rw [za,e]⟩

theorem addCong {p x y u v : Int} (h : Cong p x y) (g : Cong p u v) :
    Cong p (x+u) (y+v) := by
  obtain ⟨w,rfl⟩ := h
  obtain ⟨z,rfl⟩ := g
  exact ⟨w+z,by rw [dist,plus4]⟩

theorem sumCong (p : Int) (n : Nat) (f g : Nat → Nat → Int)
    (h : ∀ i j, i+j=n → Cong p (f i j) (g i j)) :
    Cong p (diag n f) (diag n g) := by
  induction n generalizing f g with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [front,front]
    exact addCong (h _ _ (Nat.zero_add _)) (ih _ _ fun i j e =>
      h _ _ ((Nat.succ_add i j).trans (congrArg Nat.succ e)))

theorem factorOut {p x : Int} (d : Int) (h : p ∣ x) : p ∣ d*x := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨d*w,ml _ _ _⟩

theorem squareProduct {p x y : Int} (h : p ∣ x) (g : p ∣ y) : sq p ∣ x*y := by
  obtain ⟨w,rfl⟩ := h
  obtain ⟨z,rfl⟩ := g
  exact ⟨w*z,four _ _ _ _⟩

theorem squareCoeff {a b : List Int} {p : Int} {i j : Nat}
    (h : p ∣ elem a i) (g : p ∣ elem b j) : sq p ∣ coeff a b i j :=
  factorOut _ (squareProduct h g)

/-- Positive complementary indices encode the open interval (0,n). -/
def Interior (p : Int) (a : List Int) (n : Nat) :=
  ∀ i j : Nat, i+1+(j+1)=n → p ∣ elem a (i+1)

theorem interiorSquare {a b : List Int} {p : Int} {i j n : Nat}
    (ha : Interior p a n) (hb : Interior p b n) (h : i+1+(j+1)=n) :
    sq p ∣ coeff a b (i+1) (j+1) :=
  squareCoeff (ha i j h) (hb j i ((Nat.add_comm _ _).trans h))

def ends (a b : List Int) (d : Int) (n : Nat) :=
  fac n*(elem a n+pow d n*elem b n)

def middle (a b : List Int) (d : Int) (i j : Nat) := term a b d (i+1) (j+1)

theorem splitEnds (a b : List Int) (d : Int) (n : Nat) :
    diag (n+2) (term a b d)=ends a b d (n+2)+diag n (middle a b d) := by
  rw [front,back,ac (diag _ _),← aa]
  apply congrArg (· + diag n (middle a b d))
  unfold term coeff ends
  rw [e0,e0,powZero,om,mo]
  rw [show fac 0 = 1 from rfl]
  rw [om,om,mo,ml,dist (fac _),ac]

theorem innerIndex {i j n : Nat} (h : i+j=n) : i+1+(j+1)=n+2 :=
  (Nat.succ_add _ _).trans (congrArg Nat.succ (congrArg Nat.succ h))

theorem zeroSum (n : Nat) : diag n (fun _ _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n h => rw [front,za,h]

theorem collapse {a b : List Int} {n : Nat} {p : Int} (d : Int)
    (len : a.length=n+2) (ha : Interior p a (n+2)) (hb : Interior p b (n+2)) :
    Cong (sq p) (permanent a b d) (ends a b d (n+2)) := by
  rw [factorization,len,splitEnds]
  have h := sumCong (sq p) n (middle a b d) (fun _ _ => 0)
    fun _ _ e => dropTerm (factorOut _ (interiorSquare ha hb (innerIndex e)))
  rw [zeroSum] at h
  have t := addCong (same (sq p) (ends a b d (n+2))) h
  rw [az] at t
  exact t

theorem singleton (a b : List Int) (d : Int) (h : a.length=1) :
    permanent a b d=ends a b d 1 := by
  rw [factorization,h,front]
  change term a b d 0 1 + term a b d 1 0=_
  unfold term coeff ends
  rw [e0,e0,powZero,om,mo]
  rw [show fac 0 = 1 from rfl]
  rw [om,om,mo,ml,dist (fac _),ac]

theorem matrixEnds (n r : Nat) (d : Int) :
    ends (powers r n) (powers r n) d n=fac n*pow (fac n) (2*r)*(1+pow d n) := by
  unfold ends
  rw [powerTop,ma,dist (pow _ _),mo,mc (pow d n)]

theorem matrixCollapse (n r : Nat) (d p : Int)
    (h : Interior p (powers r (n+2)) (n+2)) :
    Cong (sq p) (matrixPer (n+2) r d) (fac (n+2)*pow (fac (n+2)) (2*r)*(1+pow d (n+2))) := by
  rw [← matrixEnds]
  exact collapse d (powerLength _ _) h h

def Quotients (p : Int) (a : List Int) (n : Nat) (E : Nat → Int) :=
  ∀ i j : Nat, i+1+(j+1)=n → elem a (i+1)=p*E (i+1)

def correction (d : Int) (E F : Nat → Int) (i j : Nat) :=
  pow d (j+1)*(fac (i+1)*fac (j+1)*(E (i+1)*F (j+1)))

theorem extractSquare {a b : List Int} {p x y : Int} {i j : Nat}
    (ha : elem a i=p*x) (hb : elem b j=p*y) :
    coeff a b i j=sq p*(fac i*fac j*(x*y)) := by
  unfold coeff
  rw [ha,hb,four p,ml]

theorem exactLift {a b : List Int} {n : Nat} {p : Int} {E F : Nat → Int} (d : Int)
    (len : a.length=n+2) (ha : Quotients p a (n+2) E) (hb : Quotients p b (n+2) F) :
    permanent a b d=ends a b d (n+2)+sq p*diag n (correction d E F) := by
  rw [factorization,len,splitEnds,← sumScale]
  apply congrArg (ends a b d (n+2) + ·)
  apply sumEq
  intro i j h
  unfold middle term correction
  rw [extractSquare (ha i j (innerIndex h)) (hb j i (innerIndex ((Nat.add_comm _ _).trans h))),ml]

theorem cubicLift {a b : List Int} {n : Nat} {p : Int} {E F : Nat → Int} (d : Int)
    (len : a.length=n+2) (ha : Quotients p a (n+2) E) (hb : Quotients p b (n+2) F) :
    Cong (cube p) (permanent a b d) (ends a b d (n+2)+sq p*diag n (correction d E F)) := by
  rw [exactLift d len ha hb]
  exact same _ _

theorem natCancel (a b c : Nat) (h : a+c=b+c) : a=b := by
  induction c with
  | zero => exact h
  | succ c ih => exact ih (Nat.succ.inj h)

theorem orderCases (a b : Nat) : (∃ k, a=b+k) ∨ (∃ k, b=a+k) := by
  induction a generalizing b with
  | zero => exact .inr ⟨b,(Nat.zero_add b).symm⟩
  | succ a ih =>
    cases b with
    | zero => exact .inl ⟨_,(Nat.zero_add _).symm⟩
    | succ b =>
      cases ih b with
      | inl h =>
        obtain ⟨k,rfl⟩ := h
        exact .inl ⟨k,(Nat.succ_add _ _).symm⟩
      | inr h =>
        obtain ⟨k,rfl⟩ := h
        exact .inr ⟨k,(Nat.succ_add _ _).symm⟩

theorem complement {m i j : Nat} (h : m ∣ i+j) (g : m ∣ i) : m ∣ j := by
  obtain ⟨q,e⟩ := h
  obtain ⟨t,rfl⟩ := g
  cases orderCases q t with
  | inl s =>
    obtain ⟨k,rfl⟩ := s
    rw [Nat.mul_add,Nat.add_comm (m*t) j,Nat.add_comm (m*t)] at e
    exact ⟨k,natCancel _ _ _ e⟩
  | inr s =>
    obtain ⟨k,rfl⟩ := s
    rw [Nat.mul_add,Nat.add_assoc,Nat.add_comm] at e
    have z := natCancel _ 0 (m*q) (e.trans (Nat.zero_add _).symm)
    cases j with
    | zero => exact ⟨0,rfl⟩
    | succ j => cases z

def Sparse (m : Nat) (p : Int) (a : List Int) :=
  ∀ i : Nat, ¬ m ∣ i → p ∣ elem a i

def block (m : Nat) (test : ∀ j : Nat, Decidable (m ∣ j)) (a b : List Int) (d : Int) (i j : Nat) :=
  @ite Int (m ∣ j) (test j) (term a b d i j) 0

theorem blockSquare {m i j : Nat} {a b : List Int} {p : Int}
    (h : m ∣ i+j) (g : ¬ m ∣ j) (ha : Sparse m p a) (hb : Sparse m p b) :
    sq p ∣ coeff a b i j :=
  squareCoeff (ha i fun u => g (complement h u)) (hb j g)

theorem blockCollapse {m : Nat} {p : Int} {a b : List Int} (d : Int)
    (test : ∀ j : Nat, Decidable (m ∣ j)) (h : m ∣ a.length) (ha : Sparse m p a) (hb : Sparse m p b) :
    Cong (sq p) (permanent a b d) (diag a.length (block m test a b d)) := by
  rw [factorization]
  apply sumCong
  intro i j e
  unfold block
  cases test j with
  | isTrue _ => exact same _ _
  | isFalse t =>
    exact dropTerm (factorOut _ (blockSquare (e.symm ▸ h) t ha hb))

theorem nzMul {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  intro e
  cases x with
  | ofNat x =>
    cases x with
    | zero => exact hx rfl
    | succ x =>
      cases y with
      | ofNat y => cases y with
        | zero => exact hy rfl
        | succ y => change Z (_+1) = Z 0 at e; cases e
      | negSucc y => change Int.negSucc _ = Z 0 at e; cases e
  | negSucc x =>
    cases y with
    | ofNat y => cases y with
      | zero => exact hy rfl
      | succ y => change Int.negSucc _ = Z 0 at e; cases e
    | negSucc y => change Z (_+1) = Z 0 at e; cases e

theorem cancelMul {p x y : Int} (hp : p ≠ 0) (h : p*x=p*y) : x=y := by
  have z : p*(x+(-1)*y)=0 := by rw [dist,h,ml p (-1),opp]
  have u : x+(-1)*y=0 := by
    cases (inferInstance : Decidable (x+(-1)*y=0)) with
    | isTrue t => exact t
    | isFalse t => exact False.elim (nzMul hp t z)
  exact cancelAdd ((-1)*y) _ _ (by rw [ac,u,ac,opp])

/-- Euclid's lemma and the small positive units needed for a prime modulus. -/
def PrimeRange (p : Int) (n : Nat) :=
  p ≠ 0 ∧ (∀ x y : Int, p ∣ x*y → p ∣ x ∨ p ∣ y) ∧
  (¬ p ∣ (1 : Int)) ∧ ∀ i j : Nat, i+1+j=n → ¬ p ∣ Z (i+1)

theorem facUnit {p : Int} {n : Nat} (hp : PrimeRange p n)
    (i j : Nat) (e : i+j=n) : ¬ p ∣ fac i := by
  induction i generalizing j with
  | zero => exact hp.2.2.1
  | succ i ih =>
    intro t
    cases hp.2.1 _ _ t with
    | inl g => exact hp.2.2.2 i j e g
    | inr g => exact ih (j+1) ((Nat.succ_add i j).symm.trans e) g

theorem valuationTwo {p x y : Int} {a b : List Int} {i j : Nat}
    (hp : PrimeRange p (i+j)) (ha : elem a i=p*x) (hb : elem b j=p*y) :
    (sq p ∣ coeff a b i j ∧ ¬ cube p ∣ coeff a b i j) ↔ ¬ p ∣ x*y := by
  rw [extractSquare ha hb]
  constructor
  · intro h g
    obtain ⟨w,t⟩ := factorOut (fac i*fac j) g
    exact h.2 ⟨w,by rw [t]; exact (ma _ _ _).symm⟩
  · intro h
    refine ⟨⟨_,rfl⟩,?_⟩
    intro g
    obtain ⟨w,t⟩ := g
    have u := cancelMul (nzMul hp.1 hp.1) (t.trans (ma (sq p) p w))
    cases hp.2.1 _ _ ⟨w,u⟩ with
    | inr v => exact h v
    | inl v =>
      cases hp.2.1 _ _ v with
      | inl s => exact facUnit hp i j rfl s
      | inr s => exact facUnit hp j i (Nat.add_comm _ _) s

theorem scaleCong {p x y : Int} (d : Int) (h : Cong p x y) : Cong p (d*x) (d*y) := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨d*w,by rw [dist,ml d p]⟩

theorem chainCong {p x y z : Int} (a : Cong p x y) (b : Cong p y z) : Cong p x z := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  exact ⟨v+u,by rw [dist,aa]⟩

theorem productCong {p x y u v : Int} (a : Cong p x y) (b : Cong p u v) :
    Cong p (x*u) (y*v) := by
  have t := scaleCong v a
  rw [mc v,mc v] at t
  exact chainCong (scaleCong x b) t

/-- Any representatives of the divided elementary coefficients modulo p
give the same cubic lift. -/
theorem residueLift {a b : List Int} {n : Nat} {p : Int} {E F U V : Nat → Int} (d : Int)
    (len : a.length=n+2) (ha : Quotients p a (n+2) E) (hb : Quotients p b (n+2) F)
    (hu : ∀ i j : Nat, i+j=n → Cong p (E (i+1)) (U (i+1)))
    (hv : ∀ i j : Nat, i+j=n → Cong p (F (j+1)) (V (j+1))) :
    Cong (cube p) (permanent a b d) (ends a b d (n+2)+sq p*diag n (correction d U V)) := by
  have t := sumCong p n (correction d E F) (correction d U V) fun i j h =>
    scaleCong _ (scaleCong _ (productCong (hu i j h) (hv i j h)))
  obtain ⟨w,e⟩ := t
  exact ⟨w,by rw [exactLift d len ha hb,e,dist (sq p),← ma (sq p),aa]⟩
