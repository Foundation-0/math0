import Init

/-!
Exact square size for the arrangement in Paper 7, lines 3914 to 3921.
All variables are natural numbers. A label is an index in a list of
multiplicities, numbered from the right. Empty cells carry no label.
-/
namespace BlockSquare

def sq (x : Nat) := x * x

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, ih, Nat.mul_succ b, Nat.mul_add]

theorem dist (a b c : Nat) : (a+b)*c = a*c + b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem swap (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c, Nat.add_assoc]

theorem regroup (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [← assoc, assoc a b, Nat.mul_comm b c, ← assoc, assoc]

theorem sqProd (a b : Nat) : sq (a*b) = sq a * sq b := regroup a b a b

theorem sqAdd (a b : Nat) : sq (a+b) = sq a + sq b + 2*(a*b) := by
  unfold sq
  rw [dist, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a, Nat.two_mul,
      Nat.add_comm (a*b) (b*b), swap]

theorem sqMono {a b : Nat} (h : a ≤ b) : sq a ≤ sq b := Nat.mul_le_mul h h

theorem sqStrict {a b : Nat} (h : a < b) : sq a < sq b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_left h (Nat.lt_of_le_of_lt (Nat.zero_le _) h))

theorem reflectSq {a b : Nat} (h : sq a ≤ sq b) : a ≤ b :=
  Nat.le_of_not_lt fun g => Nat.not_le_of_gt (sqStrict g) h

theorem cancel {a b : Nat} (k : Nat) (h : a+k ≤ b+k) : a ≤ b :=
  Nat.le_of_not_lt fun g => Nat.not_le_of_gt (Nat.add_lt_add_right g k) h

theorem four (a : Nat) : 4*a = 2*a + 2*a := dist 2 2 a

theorem twoProd (a b : Nat) : 2*(a*b) ≤ sq a + sq b := by
  have aux (x y : Nat) (h : x ≤ y) : 2*(x*y) ≤ sq x + sq y := by
    obtain ⟨k,rfl⟩ := Nat.le.dest h
    rw [sqAdd, Nat.mul_add, Nat.mul_add, Nat.two_mul (x*x), Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right _ _) _) _
  cases Nat.le_total a b with
  | inl h => exact aux a b h
  | inr h => rw [Nat.mul_comm a b, Nat.add_comm]; exact aux b a h

theorem rectangle (a b : Nat) : 4*(a*b) ≤ sq (a+b) := by
  rw [sqAdd, four]
  exact Nat.add_le_add_right (twoProd a b) _

theorem nearSquare (a : Nat) : sq (a+(a+1)) = 4*(a*(a+1))+1 := by
  rw [← Nat.add_assoc, ← Nat.two_mul, sqAdd, sqProd, Nat.mul_one, Nat.mul_succ,
      Nat.mul_add 4, ← assoc, Nat.add_right_comm]
  rfl

-- Incremental ceiling square root, with a specification independent of its code.
def root : Nat → Nat
  | 0 => 0
  | n+1 => if n+1 ≤ sq (root n) then root n else root n + 1

theorem rootSpec (n : Nat) : n ≤ sq (root n) ∧ ∀ t, n ≤ sq t → root n ≤ t := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    rw [root]
    by_cases h : n+1 ≤ sq (root n)
    · rw [ite_eq_left h]
      exact ⟨h,fun t ht => ih.2 t (Nat.le_trans (Nat.le_succ _) ht)⟩
    · rw [ite_eq_right h]
      refine ⟨Nat.lt_of_le_of_lt ih.1 (sqStrict (Nat.lt_succ_self _)), ?_⟩
      intro t ht
      exact Nat.lt_of_not_ge fun g => h (Nat.le_trans ht (sqMono g))

def price (n : Nat) := root (4*n)

theorem priceTest (n t : Nat) : price n ≤ t ↔ 4*n ≤ sq t :=
  ⟨fun h => Nat.le_trans (rootSpec _).1 (sqMono h), (rootSpec _).2 t⟩

theorem halves (t : Nat) : ∃ a b, a+b=t ∧ a ≤ b ∧ b ≤ a+1 := by
  induction t with
  | zero => exact ⟨0,0,rfl,Nat.le_refl _,Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨a,b,h,l,r⟩ := ih
    exact ⟨b,a+1,by rw [Nat.add_succ, Nat.add_comm b, h],r,Nat.succ_le_succ l⟩

theorem optimalPair (n : Nat) :
    ∃ a b, a+b = price n ∧ a ≤ b ∧ b ≤ a+1 ∧ n ≤ a*b := by
  obtain ⟨a,b,h,l,r⟩ := halves (price n)
  refine ⟨a,b,h,l,r,?_⟩
  have u := (priceTest n (a+b)).1 (Nat.le_of_eq h.symm)
  cases Nat.lt_or_eq_of_le l with
  | inr e =>
    subst b
    rw [← Nat.two_mul, sqProd] at u
    exact Nat.le_of_mul_le_mul_left (c := 4) u (by decide)
  | inl e =>
    have v := Nat.le_antisymm r e
    subst b
    rw [nearSquare] at u
    apply Nat.le_of_not_lt
    intro w
    have f := Nat.mul_le_mul_left 4 w
    rw [Nat.mul_succ] at f
    exact Nat.not_le_of_gt (Nat.add_lt_add_left (show 1 < 4 by decide) _) (Nat.le_trans f u)

-- The chosen positions in a line carry one specified label. Each position
-- can be skipped. A hit is possible only at its owner's label.
def hits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => (if i = j then 1 else 0) + hits i js

def Line (i : Nat) : List Nat → Nat → Prop
  | [], n => n = 0
  | j :: js, n => ∃ k m, k ≤ (if i = j then 1 else 0) ∧ Line i js m ∧ n = k+m

-- Each colour can pick cells independently since their eligible sites are disjoint.
def Paint (i : Nat) (cols : List Nat) : List Nat → Nat → Prop
  | [], n => n = 0
  | j :: js, n => ∃ k m, (if i = j then Line i cols k else k = 0) ∧
                          Paint i cols js m ∧ n = k+m

theorem splitSum {n a b : Nat} (h : n ≤ a+b) : ∃ k m, k ≤ a ∧ m ≤ b ∧ n = k+m := by
  cases Nat.le_total n a with
  | inl u => exact ⟨n,0,u,Nat.zero_le _,rfl⟩
  | inr u =>
    obtain ⟨m,rfl⟩ := Nat.le.dest u
    rw [Nat.add_comm a m, Nat.add_comm a b] at h
    exact ⟨a,m,Nat.le_refl _,cancel a h,rfl⟩

theorem lineCount (i : Nat) (cols : List Nat) (n : Nat) :
    Line i cols n ↔ n ≤ hits i cols := by
  induction cols generalizing n with
  | nil => exact ⟨fun h => Nat.le_of_eq h,fun h => Nat.le_antisymm h (Nat.zero_le _)⟩
  | cons j js ih =>
    constructor
    · rintro ⟨k,m,u,v,rfl⟩
      exact Nat.add_le_add u ((ih m).1 v)
    · intro h
      obtain ⟨k,m,u,v,e⟩ := splitSum (a := if i = j then 1 else 0) (b := hits i js) h
      exact ⟨k,m,u,(ih m).2 v,e⟩

theorem rowCount (i j k : Nat) (cols : List Nat) :
    (if i = j then Line i cols k else k = 0) ↔
      k ≤ (if i = j then 1 else 0) * hits i cols := by
  by_cases h : i=j
  · rw [ite_eq_left h, ite_eq_left h, Nat.one_mul]
    exact lineCount i cols k
  · rw [ite_eq_right h, ite_eq_right h, Nat.zero_mul]
    exact ⟨fun e => Nat.le_of_eq e,fun g => Nat.le_antisymm g (Nat.zero_le _)⟩

theorem paintCount (i : Nat) (rows cols : List Nat) (n : Nat) :
    Paint i cols rows n ↔ n ≤ hits i rows * hits i cols := by
  induction rows generalizing n with
  | nil =>
    rw [hits, Nat.zero_mul]
    exact ⟨fun h => Nat.le_of_eq h,fun h => Nat.le_antisymm h (Nat.zero_le _)⟩
  | cons j js ih =>
    rw [hits, dist]
    constructor
    · rintro ⟨k,m,u,v,rfl⟩
      exact Nat.add_le_add ((rowCount i j k cols).1 u) ((ih m).1 v)
    · intro h
      obtain ⟨k,m,u,v,e⟩ := splitSum h
      exact ⟨k,m,(rowCount i j k cols).2 u,(ih m).2 v,e⟩

def Picture (rows cols : List Nat) : List Nat → Prop
  | [] => True
  | n :: ns => Paint ns.length cols rows n ∧ Picture rows cols ns

-- Unlisted trailing rows and columns are blank.
def Fits (ns : List Nat) (s : Nat) : Prop :=
  ∃ rows cols, rows.length ≤ s ∧ cols.length ≤ s ∧ Picture rows cols ns

def total (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => f n + total f ns

def used (axis : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 => hits k axis + used axis k

theorem emptyUsed (k : Nat) : used [] k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [used, hits, ih]

theorem usedStep (j k : Nat) (axis : List Nat) :
    used (j::axis) k = (if j < k then 1 else 0) + used axis k := by
  induction k with
  | zero => rw [ite_eq_right (Nat.not_lt_zero j)]; rfl
  | succ k ih =>
    rw [used, used, hits, ih, swap]
    by_cases h : k=j
    · subst j
      rw [ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
    · rw [ite_eq_right h, Nat.zero_add]
      by_cases g : j < k
      · rw [ite_eq_left g, ite_eq_left (Nat.lt_succ_of_le (Nat.le_of_lt g))]
      · have w : ¬ j < k+1 := fun u => g (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ u)
                                            (fun e => h e.symm))
        rw [ite_eq_right g, ite_eq_right w]

theorem usage (axis : List Nat) (k : Nat) : used axis k ≤ axis.length := by
  induction axis with
  | nil => rw [emptyUsed]; exact Nat.zero_le _
  | cons j js ih =>
    rw [usedStep, Nat.add_comm]
    by_cases h : j < k
    · rw [ite_eq_left h]; exact Nat.succ_le_succ ih
    · rw [ite_eq_right h]; exact Nat.le.step ih

theorem charge {rows cols ns : List Nat} (p : Picture rows cols ns) :
    total price ns ≤ used rows ns.length + used cols ns.length := by
  induction ns with
  | nil => exact Nat.zero_le _
  | cons n ns ih =>
    have t := (paintCount _ _ _ _).1 p.1
    have h := (priceTest n _).2 (Nat.le_trans (Nat.mul_le_mul_left 4 t) (rectangle _ _))
    rw [List.length_cons, used, used, swap]
    exact Nat.add_le_add h (ih p.2)

def reserve (i : Nat) (axis : List Nat) : Nat → List Nat
  | 0 => axis
  | k+1 => i :: reserve i axis k

theorem space (i : Nat) (a : List Nat) (k : Nat) :
    (reserve i a k).length = a.length+k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem newSpace (i : Nat) (a : List Nat) (k : Nat) : k ≤ hits i (reserve i a k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [reserve, hits, ite_eq_left rfl, Nat.add_comm 1]
    exact Nat.succ_le_succ ih

theorem oldSpace (j i : Nat) (a : List Nat) (k : Nat) :
    hits j a ≤ hits j (reserve i a k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem extend {r c ns : List Nat} (p : Picture r c ns) (i a b : Nat) :
    Picture (reserve i r a) (reserve i c b) ns := by
  induction ns with
  | nil => exact True.intro
  | cons n ns ih =>
    exact ⟨(paintCount _ _ _ _).2 (Nat.le_trans ((paintCount _ _ _ _).1 p.1)
             (Nat.mul_le_mul (oldSpace _ _ _ _) (oldSpace _ _ _ _))),ih p.2⟩

theorem transpose {r c ns : List Nat} (p : Picture r c ns) : Picture c r ns := by
  induction ns with
  | nil => exact True.intro
  | cons n ns ih =>
    refine ⟨(paintCount _ _ _ _).2 ?_,ih p.2⟩
    rw [Nat.mul_comm]
    exact (paintCount _ _ _ _).1 p.1

theorem arrange (ns : List Nat) :
    ∃ r c, Picture r c ns ∧ r.length+c.length = total price ns ∧
            r.length ≤ c.length ∧ c.length ≤ r.length+1 := by
  induction ns with
  | nil => exact ⟨[],[],True.intro,rfl,Nat.le_refl _,Nat.zero_le _⟩
  | cons n ns ih =>
    obtain ⟨r,c,p,h,u,v⟩ := ih
    obtain ⟨a,b,e,g,f,t⟩ := optimalPair n
    let x := reserve ns.length r b
    let y := reserve ns.length c a
    have q : Picture x y (n::ns) := by
      refine ⟨(paintCount _ _ _ _).2 ?_,extend p _ _ _⟩
      rw [Nat.mul_comm]
      exact Nat.le_trans t (Nat.mul_le_mul (newSpace _ _ _) (newSpace _ _ _))
    have m : x.length+y.length = total price (n::ns) := by
      unfold x y
      rw [space, space, swap, h, Nat.add_comm b, e, Nat.add_comm]
      rfl
    cases Nat.le_total x.length y.length with
    | inl z =>
      refine ⟨x,y,q,m,z,?_⟩
      unfold x y
      rw [space, space, Nat.add_right_comm r.length]
      exact Nat.add_le_add v g
    | inr z =>
      refine ⟨y,x,transpose q,(Nat.add_comm _ _).trans m,z,?_⟩
      unfold x y
      rw [space, space, Nat.add_assoc]
      exact Nat.add_le_add u f

theorem largeHalf {x y s : Nat} (close : y ≤ x+1) (h : x+y ≤ 2*s) : y ≤ s := by
  apply Nat.le_of_not_lt
  intro g
  have v : s ≤ x := Nat.le_of_succ_le_succ (Nat.le_trans g close)
  rw [Nat.two_mul] at h
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt (Nat.add_le_add_right v s)
              (Nat.add_lt_add_left g x)) h

theorem fits_iff (ns : List Nat) (s : Nat) : Fits ns s ↔ total price ns ≤ 2*s := by
  constructor
  · rintro ⟨r,c,u,v,p⟩
    rw [Nat.two_mul]
    exact Nat.le_trans (charge p)
      (Nat.add_le_add (Nat.le_trans (usage r _) u) (Nat.le_trans (usage c _) v))
  · intro h
    obtain ⟨r,c,p,e,u,v⟩ := arrange ns
    have g := largeHalf v (Nat.le_trans (Nat.le_of_eq e) h)
    exact ⟨r,c,Nat.le_trans u g,g,p⟩

-- Savings over separate square reservations. Odd prices cost half a line
-- twice if every label is rounded separately.
theorem restore {a b : Nat} (h : a ≤ b) : a+(b-a) = b := by
  induction a generalizing b with
  | zero => rw [Nat.sub_zero, Nat.zero_add]
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero a h)
    | succ b => rw [Nat.succ_sub_succ, Nat.succ_add, ih (Nat.le_of_succ_le_succ h)]

def oddFee (n : Nat) := 2*root n - price n

theorem feeSpec (n : Nat) :
    price n + oddFee n = 2*root n ∧ oddFee n ≤ 1 := by
  have h : price n ≤ 2*root n := by
    apply (priceTest _ _).2
    rw [sqProd]
    exact Nat.mul_le_mul_left 4 (rootSpec _).1
  have v : 2*root n ≤ price n+1 := by
    obtain ⟨a,b,e,l,r,t⟩ := optimalPair n
    have z := (rootSpec n).2 b (Nat.le_trans t (Nat.mul_le_mul_right b l))
    rw [← e, Nat.two_mul, Nat.add_right_comm]
    exact Nat.add_le_add (Nat.le_trans z r) z
  have f : price n + oddFee n = 2*root n := restore h
  refine ⟨f,?_⟩
  rw [← f, Nat.add_comm, Nat.add_comm (price n)] at v
  exact cancel _ v

theorem feeTotal (ns : List Nat) :
    total price ns + total oddFee ns = 2*total root ns ∧ total oddFee ns ≤ ns.length := by
  induction ns with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons n ns ih =>
    constructor
    · rw [total, total, total, swap, (feeSpec n).1, ih.1, Nat.mul_add]
    · rw [total, Nat.add_comm]
      exact Nat.add_le_add ih.2 (feeSpec n).2

theorem save_iff (ns : List Nat) (s : Nat) :
    Fits ns s ↔ 2*total root ns ≤ 2*s + total oddFee ns := by
  rw [← (feeTotal ns).1]
  exact ⟨fun h => Nat.add_le_add_right ((fits_iff ns s).1 h) _,
         fun h => (fits_iff ns s).2 (cancel _ h)⟩

def copies (n : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => n :: copies n k

theorem repeatTotal (f : Nat → Nat) (n k : Nat) :
    total f (copies n k) = k * f n := by
  induction k with
  | zero => exact (Nat.zero_mul _).symm
  | succ k ih => rw [copies,total,ih,Nat.succ_mul,Nat.add_comm]

theorem allTwos (k s : Nat) :
    (Fits (copies 2 k) s ↔ 3*k ≤ 2*s) ∧ total root (copies 2 k) = 2*k ∧
      total oddFee (copies 2 k) = k := by
  refine ⟨(fits_iff _ _).trans ?_,?_⟩
  · rw [repeatTotal, Nat.mul_comm]; exact Iff.rfl
  rw [repeatTotal,repeatTotal]
  rw [show oddFee 2 = 1 by decide,Nat.mul_one,Nat.mul_comm k (root 2)]
  exact ⟨rfl,rfl⟩

-- The root mass comparison (sum sqrt(n))^2 ≤ A/B is encoded by
-- common lower weights. No operation on real or floating point numbers.
def MassLE (ns : List Nat) (A B : Nat) : Prop :=
  ∀ (x y : Nat) (w : Nat → Nat), (∀ n, y * sq (w n) ≤ x*n) →
    B * (y * sq (total w ns)) ≤ A*x

theorem bigPrice (t : Nat) (h : 7 ≤ t) : 3*sq (t+1) ≤ 4*sq t := by
  have g : 3*(1+2*t) ≤ sq t := by
    have z : 3*(1+2*t) ≤ 7*t := by
      rw [Nat.mul_add, ← assoc]
      have e : 7*t = t+6*t := (dist 1 6 t).trans (by rw [Nat.one_mul])
      rw [e]
      exact Nat.add_le_add_right (Nat.le_trans (show 3*1 ≤ 7 by decide) h) _
    exact Nat.le_trans z (Nat.mul_le_mul_right t h)
  rw [sqAdd, Nat.mul_one, Nat.add_assoc, Nat.mul_add, show 4*sq t = 3*sq t + sq t from
        (dist 3 1 (sq t)).trans (by rw [Nat.one_mul])]
  exact Nat.add_le_add_left g _

theorem priceRatio (n : Nat) : 3*sq (price n) ≤ 16*n := by
  cases Nat.lt_or_ge (price n) 8 with
  | inl h =>
    cases Nat.lt_or_ge n 10 with
    | inl g =>
      revert n
      intro n
      iterate 10
        cases n
        · exact fun _ _ => by decide
        rename_i n
      intro _ h
      exact False.elim (Nat.not_le_of_gt h (Nat.le_add_left 10 n))
    | inr g =>
      exact Nat.le_trans (Nat.mul_le_mul_left 3 (sqMono (Nat.le_of_lt_succ h)))
        (Nat.le_trans (show 3*sq 7 ≤ 16*10 by decide) (Nat.mul_le_mul_left 16 g))
  | inr h =>
    cases e : price n with
    | zero => exact Nat.zero_le _
    | succ t =>
      rw [e] at h
      have g : sq t < 4*n := Nat.lt_of_not_ge fun z => by
        have v := (priceTest n t).2 z
        rw [e] at v
        exact Nat.lt_irrefl t v
      exact Nat.le_trans (bigPrice t (Nat.le_of_succ_le_succ h))
        (Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_lt g)) (Nat.le_of_eq (assoc 4 4 n).symm))

theorem uniform (ns : List Nat) (s : Nat) (h : MassLE ns (3*sq s) 4) : Fits ns s := by
  have e := h 16 3 price priceRatio
  apply (fits_iff _ _).2
  apply reflectSq
  apply Nat.le_of_mul_le_mul_left (c := 4*3) _ (by decide)
  rw [assoc, sqProd]
  rw [Nat.mul_comm _ 16, ← assoc, ← assoc] at e
  rw [← assoc, ← assoc]
  exact e

theorem tripleMass (k A B : Nat) :
    MassLE (copies 3 k) A B ↔ B*(sq k*3) ≤ A := by
  constructor
  · intro p
    let w := fun n : Nat => if n=3 then 1 else 0
    have g (n : Nat) : 3*sq (w n) ≤ 1*n := by
      unfold w
      by_cases h : n=3
      · subst n; exact Nat.le_refl _
      · rw [ite_eq_right h]; exact Nat.zero_le _
    have h := p 1 3 w g
    rw [repeatTotal, show w 3 = 1 from rfl, Nat.mul_one, Nat.mul_one, Nat.mul_comm 3] at h
    exact h
  · intro p x y w h
    rw [repeatTotal,sqProd,← assoc y,Nat.mul_comm y,assoc]
    have e := Nat.mul_le_mul_left B (Nat.mul_le_mul_left (sq k) (h 3))
    rw [Nat.mul_comm x, ← assoc (sq k) 3 x, ← assoc B _ x] at e
    exact Nat.le_trans e (Nat.mul_le_mul_right _ p)

theorem threes (k s : Nat) : Fits (copies 3 k) s ↔ 2*k ≤ s := by
  refine (fits_iff _ _).trans ?_
  rw [repeatTotal,Nat.mul_comm k, show price 3 = 2*2 from rfl,assoc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (by decide),Nat.mul_le_mul_left 2⟩

theorem sharpFamily (m : Nat) :
    Fits (copies 3 m) (2*m) ∧ ¬ Fits (copies 3 (m+1)) (2*m) ∧
      MassLE (copies 3 (m+1)) (3*sq (m+1)) 1 := by
  refine ⟨(threes m _).2 (Nat.le_refl _),?_,(tripleMass _ _ _).2 ?_⟩
  · intro h
    exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self m) (by decide))
      ((threes _ _).1 h)
  · rw [Nat.one_mul,Nat.mul_comm]; exact Nat.le_refl _

-- Any rational enlargement u/v of the threshold sqrt(3)/2 fails,
-- even on every even side 2*m from m = max(v,2) onwards.
theorem sharpUniform {u v m : Nat} (h : v < u) (e : v ≤ m) (d : 2 ≤ m) :
    MassLE (copies 3 (m+1)) (3*sq (u*m)) (sq v) ∧
    (m+1)*3 ≤ sq (2*m) ∧ ¬ Fits (copies 3 (m+1)) (2*m) := by
  refine ⟨(tripleMass _ _ _).2 ?_,?_,(sharpFamily _).2.1⟩
  · rw [← assoc, ← sqProd, Nat.mul_comm _ 3]
    apply Nat.mul_le_mul_left
    apply sqMono
    rw [Nat.mul_succ]
    exact Nat.le_trans (Nat.add_le_add_left e _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m h)
  · rw [Nat.succ_mul, sqProd, Nat.mul_comm m 3]
    have g : 3 ≤ m*3 := Nat.le_trans (show 3 ≤ 2*3 by decide) (Nat.mul_le_mul_right 3 d)
    rw [Nat.mul_comm] at g
    have f := Nat.add_le_add_left g (3*m)
    rw [← dist] at f
    exact Nat.le_trans f (by
      unfold sq
      have j := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right m d)
      rw [← assoc] at j
      exact Nat.le_trans (Nat.mul_le_mul_right m (by decide : 3+3 ≤ 4*2)) j)

theorem smallSide {ns : List Nat} {s : Nat} (h : s < 4) (p : MassLE ns (sq s) 1) :
    Fits ns s := by
  have e := p 16 3 price priceRatio
  rw [Nat.one_mul] at e
  apply (fits_iff _ _).2
  apply Nat.le_of_not_lt
  intro g
  have f := Nat.le_trans (Nat.mul_le_mul_left 3 (sqMono g)) e
  have bad : sq s*16 < 3*sq (2*s+1) := by
    revert h
    iterate 4
      cases s
      · exact fun _ => by decide
      rename_i s
    exact fun z => False.elim (Nat.not_le_of_gt z (Nat.le_add_left 4 s))
  exact Nat.not_le_of_gt bad f

theorem weightedPair (a b : Nat) : 12*sq (a+b) ≤ 28*sq a + 21*sq b := by
  have h := twoProd (4*a) (3*b)
  rw [sqProd,sqProd,regroup,← assoc] at h
  rw [sqAdd, Nat.mul_add, Nat.mul_add, ← assoc 12 2]
  have v := Nat.add_le_add_left h (12*sq a+12*sq b)
  rw [swap, ← dist, ← dist] at v
  exact v

theorem strictFour : MassLE [3,5] 189 12 ∧ 189 < 12*sq 4 ∧
    ¬ Fits [3,5] 4 ∧ Fits [3,5] 5 ∧ Fits [12,20] 8 := by
  refine ⟨?_,by decide,fun h => (by decide : ¬ total price [3,5] ≤ 2*4) ((fits_iff _ _).1 h),
          (fits_iff _ _).2 (by decide),(fits_iff _ _).2 (by decide)⟩
  intro x y w h
  have u := Nat.mul_le_mul_left y (weightedPair (w 3) (w 5))
  rw [← assoc y 12, Nat.mul_comm y 12, assoc, Nat.mul_add, ← assoc y 28,
      Nat.mul_comm y 28, assoc 28, ← assoc y 21, Nat.mul_comm y 21, assoc 21] at u
  have v := Nat.add_le_add (Nat.mul_le_mul_left 28 (h 3)) (Nat.mul_le_mul_left 21 (h 5))
  rw [Nat.mul_comm x 3, Nat.mul_comm x 5, ← assoc 28 3, ← assoc 21 5, ← dist] at v
  exact Nat.le_trans u v

theorem twoByTwo : Fits [1,1] 2 ∧ ¬ Fits [1,2] 2 ∧ Fits [2,2] 3 ∧
    total root [2,2] = 4 ∧ ¬ Fits [2,2] 2 ∧ Fits [] 0 ∧ ¬ Fits [1] 0 := by
  exact ⟨(fits_iff _ _).2 (by decide),fun h => (by decide : ¬ total price [1,2] ≤ 2*2)
          ((fits_iff _ _).1 h), (fits_iff _ _).2 (by decide), rfl,
          fun h => (by decide : ¬ total price [2,2] ≤ 2*2) ((fits_iff _ _).1 h),
          (fits_iff _ _).2 (by decide),
          fun h => (by decide : ¬ total price [1] ≤ 2*0) ((fits_iff _ _).1 h)⟩

-- Scale t replaces every cell by t^2 copies, as for added pairs of digits.
def scale (t : Nat) : List Nat → List Nat
  | [] => []
  | n :: ns => sq t*n :: scale t ns

def rate (t n : Nat) := price (sq t*n)

theorem scaleTotal (t : Nat) (ns : List Nat) :
    total price (scale t ns) = total (rate t) ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [scale, total, total, ih]; rfl

theorem scaledTest (ns : List Nat) (s t : Nat) :
    Fits (scale t ns) (t*s) ↔ total (rate t) ns ≤ (2*t)*s := by
  refine (fits_iff _ _).trans ?_
  rw [scaleTotal, assoc]

theorem rateTest (t n k : Nat) : rate t n ≤ k ↔ sq (2*t)*n ≤ sq k := by
  rw [sqProd,assoc]
  exact priceTest (sq t*n) k

theorem sumBound (ns : List Nat) (f g : Nat → Nat) (h : ∀ n, f n ≤ g n + 1) :
    total f ns ≤ total g ns + ns.length := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    have e := Nat.add_le_add (h n) ih
    rw [swap,Nat.add_comm 1] at e
    exact e

theorem floorBound (t n : Nat) : sq (rate t n - 1) ≤ sq (2*t)*n := by
  cases e : rate t n with
  | zero => exact Nat.zero_le _
  | succ p =>
    rw [Nat.succ_sub_succ,Nat.sub_zero]
    apply Nat.le_of_not_lt
    intro u
    have w := (rateTest t n p).2 (Nat.le_of_lt u)
    rw [e] at w
    exact Nat.lt_irrefl p w

theorem nextBound (n : Nat) : n ≤ n-1+1 := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.le_refl _

theorem padBound {ns : List Nat} {s A B : Nat} (p : MassLE ns A B)
    (gap : A < B*sq s) {t : Nat} (room : B*sq s*ns.length ≤ t) :
    Fits (scale t ns) (t*s) := by
  let f := fun n => rate t n - 1
  have a := p (sq (2*t)) 1 f (fun n => by rw [Nat.one_mul]; exact floorBound t n)
  rw [Nat.one_mul, Nat.mul_comm A] at a
  have g : 0 < B*sq s := Nat.lt_of_le_of_lt (Nat.zero_le A) gap
  let D := B*sq s
  have y : D*sq (total f ns) ≤ sq (2*t*s)*A := by
    have e := Nat.mul_le_mul_left (sq s) a
    rw [← assoc (sq s) B, Nat.mul_comm (sq s) B, ← assoc (sq s), Nat.mul_comm (sq s),
        ← sqProd] at e
    exact e
  let E := 2*D
  have z : E*(2*A) ≤ sq (E-1) := by
    have j : 2*(A+1) ≤ E := Nat.mul_le_mul_left 2 gap
    rw [Nat.mul_succ] at j
    obtain ⟨k,r⟩ := Nat.le.dest j
    rw [Nat.add_right_comm] at r
    let u := 2*A+k
    have b : E = u+2 := r.symm
    rw [b,Nat.succ_sub_succ,Nat.sub_zero,sqAdd u 1, Nat.mul_one, Nat.add_right_comm (sq u)]
    exact Nat.le_trans (Nat.mul_le_mul_left (u+2) (Nat.le_add_right (2*A) k)) (by
      rw [dist]; exact Nat.le_succ _)
  have c : E * total f ns ≤ (E-1)*(2*t*s) := by
    apply reflectSq
    rw [sqProd E, sqProd (E-1), Nat.mul_comm (sq (E-1))]
    have l : E*sq (total f ns) ≤ sq (2*t*s)*(2*A) := by
      unfold E
      rw [assoc,← assoc (sq (2*t*s)),Nat.mul_comm (sq (2*t*s)) 2,assoc 2 (sq _)]
      exact Nat.mul_le_mul_left 2 y
    have e := Nat.mul_le_mul_left E l
    rw [← assoc, ← assoc E (sq _), Nat.mul_comm E (sq _),assoc (sq _)] at e
    exact Nat.le_trans e (Nat.mul_le_mul_left _ z)
  apply (scaledTest _ _ _).2
  have ge : 1 ≤ E := Nat.mul_pos (by decide : 0 < 2) g
  apply Nat.le_of_mul_le_mul_left (c := E) _ ge
  have h := Nat.mul_le_mul_left E (sumBound ns (rate t) f (fun n => nextBound _))
  rw [Nat.mul_add] at h
  have r : E*ns.length ≤ 2*t*s := by
    have u : 0 < s := Nat.lt_of_not_ge fun h => by
      have v := Nat.le_antisymm h (Nat.zero_le _)
      rw [v] at g
      exact Nat.lt_irrefl 0 g
    unfold E
    rw [assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 room)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ u))
  have v := Nat.add_le_add c r
  have b : (E-1).succ = E := (Nat.add_comm (E-1) 1).trans (restore ge)
  rw [← Nat.succ_mul,b] at v
  exact Nat.le_trans h v

-- Multiplying the individual squared bounds gives each mixed term.
theorem cross {x z a b c d : Nat}
    (p : z*sq a ≤ x*sq c) (q : z*sq b ≤ x*sq d) : z*(a*b) ≤ x*(c*d) := by
  apply reflectSq
  rw [sqProd z,sqProd x,sqProd a,sqProd c]
  have h := Nat.mul_le_mul p q
  rw [regroup z,regroup x] at h
  exact h

def envelope (t : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => sq (2*t)*n + envelope t ns + 2*(rate t n * total (rate t) ns)

theorem envUpper (t : Nat) (ns : List Nat) : envelope t ns ≤ sq (total (rate t) ns) := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    rw [total,sqAdd,envelope]
    exact Nat.add_le_add_right (Nat.add_le_add ((rateTest t n _).1 (Nat.le_refl _)) ih) _

theorem envMass (t : Nat) (ns : List Nat) : MassLE ns (envelope t ns) (sq (2*t)) := by
  intro x y w h
  rw [← assoc,Nat.mul_comm (envelope t ns)]
  induction ns with
  | nil => exact Nat.zero_le _
  | cons n ns ih =>
    let z := sq (2*t)*y
    have a : z * sq (w n) ≤ x * (sq (2*t)*n) := by
      unfold z
      rw [assoc, ← assoc x, Nat.mul_comm x, assoc]
      exact Nat.mul_le_mul_left _ (h n)
    have b := Nat.le_trans a
      (Nat.mul_le_mul_left x ((rateTest t n _).1 (Nat.le_refl _)))
    have c := Nat.le_trans ih (Nat.mul_le_mul_left x (envUpper t ns))
    have e := Nat.mul_le_mul_left 2 (cross b c)
    rw [← assoc 2 z,Nat.mul_comm 2 z,assoc z,← assoc 2 x,Nat.mul_comm 2 x,assoc x] at e
    rw [total,sqAdd,envelope,Nat.mul_add,Nat.mul_add x,Nat.mul_add _ (sq _),
        Nat.mul_add x (sq (2*t)*n)]
    exact Nat.add_le_add (Nat.add_le_add a ih) e

theorem padNecessary {ns : List Nat} {s t : Nat} (u : 0 < t)
    (p : Fits (scale t ns) (t*s)) : MassLE ns (sq s) 1 := by
  have g := Nat.le_trans (envUpper t ns) (sqMono ((scaledTest _ _ _).1 p))
  rw [sqProd (2*t)] at g
  intro x y w h
  rw [Nat.one_mul]
  have v : 0 < 2*t := Nat.mul_pos (by decide) u
  apply Nat.le_of_mul_le_mul_left (c := sq (2*t)) _ (Nat.mul_pos v v)
  rw [← assoc (sq (2*t)) (sq s)]
  exact Nat.le_trans (envMass t ns x y w h) (Nat.mul_le_mul_right x g)

theorem stripEq {a b c d : Nat} (h : a+b = c+d) (u : a ≤ c) (v : b ≤ d) :
    a = c ∧ b = d := by
  have x := Nat.le_of_eq h.symm
  exact ⟨Nat.le_antisymm u (cancel b (Nat.le_trans (Nat.add_le_add_left v c) x)),
         Nat.le_antisymm v (by
           rw [Nat.add_comm c, Nat.add_comm a] at x
           exact cancel a (Nat.le_trans (Nat.add_le_add_left u d) x))⟩

-- A rational square root of a natural number is integral. Descend by
-- replacing a/d with a smaller denominator given by the remainder of a.
theorem quotientStep {a d : Nat} (g : 0 < d) :
    ∃ k r, a = d*k+r ∧ r < d := by
  induction a with
  | zero => exact ⟨0,0,rfl,g⟩
  | succ a ih =>
    obtain ⟨k,r,e,h⟩ := ih
    cases Nat.lt_or_eq_of_le (show r+1 ≤ d from h) with
    | inl p => exact ⟨k,r+1,congrArg Nat.succ e,p⟩
    | inr p => exact ⟨k+1,0,by rw [e,Nat.mul_succ,Nat.add_assoc,p,Nat.add_zero],g⟩

theorem exactQuotient {a b d : Nat} (u : 0 < d) (h : d*a=d*b) : a=b :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) u)
                   (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) u)

theorem squareDescent (n fuel : Nat) {a d : Nat} (u : 0 < d) (v : d ≤ fuel)
    (h : sq a = sq d*n) : ∃ b, sq b = n := by
  induction fuel generalizing a d with
  | zero => exact False.elim (Nat.not_le_of_gt u v)
  | succ f ih =>
    obtain ⟨k,r,p,q⟩ := quotientStep (a := a) u
    have s : 0 < sq d := Nat.mul_pos u u
    cases r with
    | zero =>
      rw [p,Nat.add_zero,sqProd] at h
      exact ⟨k,exactQuotient s h⟩
    | succ r =>
      have j : d*(k*a) + (r+1)*a = d*(d*n) := by
        rw [← assoc, ← dist, ← p,← assoc]
        exact h
      have g : k*a ≤ d*n := Nat.le_of_mul_le_mul_left
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq j)) u
      obtain ⟨b,e⟩ := Nat.le.dest g
      rw [← e,Nat.mul_add] at j
      have l := (stripEq (a := d*(k*a)) (b := (r+1)*a) j (Nat.le_refl _)
        (cancel _ (Nat.le_of_eq (by rw [Nat.add_comm, j, Nat.add_comm])))).2
      apply ih (a := b) (Nat.succ_pos r) (Nat.le_of_succ_le_succ (Nat.le_trans q v))
      apply exactQuotient s
      rw [← sqProd,← l,sqProd,h,← assoc,Nat.mul_comm _ (sq d),assoc]

def Squares : List Nat → Prop
  | [] => True
  | n :: ns => (∃ b, sq b = n) ∧ Squares ns

theorem tightEnv {t : Nat} (u : 0 < t) (ns : List Nat)
    (h : envelope t ns = sq (total (rate t) ns)) : Squares ns := by
  induction ns with
  | nil => exact True.intro
  | cons n ns ih =>
    rw [envelope,total,sqAdd] at h
    have p := (rateTest t n _).1 (Nat.le_refl _)
    have q := envUpper t ns
    have e := (stripEq h (Nat.add_le_add p q) (Nat.le_refl _)).1
    have f := stripEq e p q
    exact ⟨squareDescent n (2*t) (Nat.mul_pos (by decide) u) (Nat.le_refl _) f.1.symm,
           ih f.2⟩

theorem squareRoot {n : Nat} (p : ∃ b, sq b = n) : sq (root n) = n := by
  obtain ⟨b,rfl⟩ := p
  exact Nat.le_antisymm (sqMono ((rootSpec _).2 b (Nat.le_refl _))) (rootSpec _).1

theorem exactRate (t : Nat) (ns : List Nat) (p : Squares ns) :
    total (rate t) ns = (2*t)*total root ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have g : rate t n = (2*t)*root n := by
      have e : sq (2*t*root n) = sq (2*t)*n := by rw [sqProd (2*t),squareRoot p.1]
      exact Nat.le_antisymm ((rateTest _ _ _).2 (Nat.le_of_eq e.symm))
        (reflectSq (Nat.le_trans (Nat.le_of_eq e) ((rateTest _ _ _).1 (Nat.le_refl _))))
    rw [total,total,g,ih p.2,Nat.mul_add]

def Slack (ns : List Nat) (s : Nat) : Prop :=
  ∃ A B, MassLE ns A B ∧ A < B*sq s

def Exact (ns : List Nat) (s : Nat) : Prop :=
  Squares ns ∧ total root ns ≤ s

theorem squareFits {ns : List Nat} {s : Nat} (p : Exact ns s) (t : Nat) :
    Fits (scale t ns) (t*s) := by
  apply (scaledTest _ _ _).2
  rw [exactRate t ns p.1]
  exact Nat.mul_le_mul_left _ p.2

theorem padCases {ns : List Nat} {s t : Nat} (u : 0 < t)
    (p : Fits (scale t ns) (t*s)) : Slack ns s ∨ Exact ns s := by
  have h := (scaledTest _ _ _).1 p
  have g := Nat.le_trans (envUpper t ns) (sqMono h)
  cases Nat.lt_or_eq_of_le g with
  | inl v =>
    rw [sqProd (2*t)] at v
    exact Or.inl ⟨_,_,envMass t ns,v⟩
  | inr v =>
    have e := tightEnv u ns (Nat.le_antisymm (envUpper _ _)
      (Nat.le_trans (sqMono h) (Nat.le_of_eq v.symm)))
    rw [exactRate _ _ e] at h
    exact Or.inr ⟨e,Nat.le_of_mul_le_mul_left h (Nat.mul_pos (by decide) u)⟩

theorem eventually_iff (ns : List Nat) (s : Nat) :
    (∃ T, ∀ t, T ≤ t → Fits (scale t ns) (t*s)) ↔ Slack ns s ∨ Exact ns s := by
  constructor
  · rintro ⟨T,h⟩
    exact padCases (Nat.succ_pos T) (h _ (Nat.le_succ _))
  · rintro (⟨A,B,h,g⟩ | p)
    · exact ⟨B*sq s*ns.length, fun _ r => padBound h g r⟩
    · exact ⟨0,fun t _ => squareFits p t⟩

theorem growth {q : Nat} (p : 2 ≤ q) (k : Nat) : k+1 ≤ q^k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.pow_succ]
    have e := Nat.mul_le_mul ih p
    rw [Nat.mul_two] at e
    exact Nat.le_trans (Nat.add_le_add_left (Nat.succ_pos k) (k+1)) e

theorem digits_iff {q : Nat} (p : 2 ≤ q) (ns : List Nat) (s : Nat) :
    (∃ j, Fits (scale (q^j) ns) (q^j*s)) ↔ Slack ns s ∨ Exact ns s := by
  constructor
  · rintro ⟨j,h⟩
    exact padCases (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) p)) h
  · intro h
    obtain ⟨T,f⟩ := (eventually_iff _ _).2 h
    exact ⟨T,f _ (Nat.le_trans (Nat.le_succ T) (growth p T))⟩

theorem scaleOne (ns : List Nat) : scale 1 ns = ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [scale,ih,show sq 1 = 1 from rfl,Nat.one_mul]

theorem massNecessary {ns : List Nat} {s : Nat} (p : Fits ns s) : MassLE ns (sq s) 1 :=
  padNecessary (t := 1) (by decide) (by rw [scaleOne,Nat.one_mul]; exact p)

theorem padOne {ns : List Nat} {s : Nat} :
    (∃ j, Fits (scale (1^j) ns) (1^j*s)) ↔ Fits ns s := by
  have h (j : Nat) : 1^j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.pow_succ,ih]
  constructor
  · rintro ⟨j,p⟩
    rw [h j,scaleOne,Nat.one_mul] at p
    exact p
  · intro p
    exact ⟨0,by rw [h,scaleOne,Nat.one_mul]; exact p⟩

theorem firstDigitPair :
    Slack [3,5] 4 ∧ ¬ (∃ j, Fits (scale (1^j) [3,5]) (1^j*4)) ∧
      ¬ Fits (scale (2^0) [3,5]) (2^0*4) ∧ Fits (scale (2^1) [3,5]) (2^1*4) :=
  ⟨⟨189,12,strictFour.1,strictFour.2.1⟩,
    fun h => strictFour.2.2.1 (padOne.1 h),
    fun h => strictFour.2.2.1 (padOne.1 ⟨0,h⟩),strictFour.2.2.2.2⟩

theorem overfull (t : Nat) (p : 0 < t) : ¬ Fits (scale t [3,3]) (t*3) := by
  intro h
  have m := padNecessary p h
  exact (by decide : ¬ 1*(sq 2*3) ≤ sq 3) ((tripleMass 2 (sq 3) 1).1 m)

theorem endpoint (t : Nat) : Fits (scale t [1,4]) (t*3) ∧ ¬ Slack [1,4] 3 := by
  refine ⟨squareFits (ns := [1,4]) (s := 3) ⟨⟨⟨1,rfl⟩,⟨⟨2,rfl⟩,True.intro⟩⟩,by decide⟩ _,?_⟩
  rintro ⟨A,B,p,g⟩
  let w := fun n : Nat => if n=1 then 1 else if n=4 then 2 else 0
  have e (n : Nat) : 1*sq (w n) ≤ 1*n := by
    by_cases h : n=1
    · subst n; exact Nat.le_refl _
    by_cases f : n=4
    · subst n; exact Nat.le_refl _
    unfold w
    rw [ite_eq_right h,ite_eq_right f]
    exact Nat.zero_le _
  have j := p 1 1 w e
  rw [Nat.one_mul,Nat.mul_one] at j
  exact Nat.not_le_of_gt g j

theorem feeCharge (n : Nat) : 3*oddFee n ≤ price n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have g : 2 < price (n+2) := by
        apply Nat.lt_of_not_ge
        intro h
        have f := Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_add_left 2 n))
          ((priceTest _ _).1 h)
        exact (by decide : ¬ 4*2 ≤ sq 2) f
      exact Nat.le_trans (Nat.mul_le_mul_left 3 (feeSpec (n+2)).2) g

theorem chargeTotal (ns : List Nat) : 3*total oddFee ns ≤ total price ns := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    rw [total,total,Nat.mul_add]
    exact Nat.add_le_add (feeCharge n) ih

theorem firstSaving {ns : List Nat} {s : Nat} (u : s ≤ 2) (p : Fits ns s) :
    total root ns ≤ s := by
  have h := Nat.le_trans (chargeTotal ns) ((fits_iff _ _).1 p)
  have z : total oddFee ns ≤ 1 := by
    apply Nat.le_of_not_lt
    intro g
    have f := Nat.le_trans (Nat.mul_le_mul_left 3 g) (Nat.le_trans h (Nat.mul_le_mul_left 2 u))
    exact (by decide : ¬3*2 ≤ 2*2) f
  have v := Nat.le_trans ((save_iff _ _).1 p) (Nat.add_le_add_left z _)
  apply Nat.le_of_not_lt
  intro g
  have j := Nat.mul_le_mul_left 2 g
  rw [Nat.mul_succ] at j
  exact Nat.not_le_of_gt (Nat.lt_succ_self _) (Nat.le_trans j v)

theorem minimum (ns : List Nat) :
    ∃ s, (∀ b, Fits ns b ↔ s ≤ b) ∧ total price ns ≤ 2*s ∧ 2*s ≤ total price ns+1 ∧
      3*total root ns ≤ 4*s ∧ 2*total root ns ≤ 2*s+ns.length := by
  obtain ⟨r,c,e,u,v⟩ := halves (total price ns)
  have h : total price ns ≤ 2*c := by
    rw [← e,Nat.two_mul]
    exact Nat.add_le_add_right u _
  have j := Nat.add_le_add h (feeTotal ns).2
  rw [(feeTotal ns).1] at j
  refine ⟨c,fun b => (fits_iff _ _).trans ⟨?_,?_⟩,h,?_,?_,j⟩
  · intro g; rw [← e] at g; exact largeHalf v g
  · exact fun g => Nat.le_trans h (Nat.mul_le_mul_left _ g)
  · rw [← e,Nat.two_mul,Nat.add_right_comm r]
    exact Nat.add_le_add_right v _
  · apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
    rw [← assoc, Nat.mul_comm 2 3, assoc, ← (feeTotal ns).1, Nat.mul_add,
        ← assoc 2 4, Nat.mul_comm 2 4, assoc 4]
    have a := Nat.add_le_add_left (chargeTotal ns) (3*total price ns)
    have b := Nat.mul_le_mul_left 4 h
    rw [show 4*total price ns = 3*total price ns + total price ns from
      (dist 3 1 _).trans (by rw [Nat.one_mul])] at b
    exact Nat.le_trans a b

end BlockSquare
