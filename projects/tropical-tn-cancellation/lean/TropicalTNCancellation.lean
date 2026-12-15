import Init

namespace TropicalTNCancellation

/- Integer arithmetic. Normalise a pair of naturals by cancelling common
   successors. This keeps the order and addition proofs axiom-free. -/
open Int (ofNat negSucc subNatNat)

theorem step (m n : Nat) : subNatNat (m+1) (n+1) = subNatNat m n := by
  unfold subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem base (m : Nat) : subNatNat m 0 = ofNat m := by
  unfold subNatNat
  rw [Nat.zero_sub]
  rfl

theorem combine (a b c d : Nat) :
    subNatNat (a+c) (b+d) = subNatNat a b + subNatNat c d := by
  induction a generalizing b with
  | succ a ih =>
    cases b with
    | succ b => rw [Nat.succ_add, Nat.succ_add, step, step, ih]
    | zero =>
      rw [base, Nat.zero_add]
      clear ih
      induction c generalizing d with
      | zero =>
        rw [Nat.add_zero]
        cases d with
        | zero => rw [base, base]; rfl
        | succ => rfl
      | succ c ihc =>
        cases d with
        | zero => rw [base, base]; rfl
        | succ d => rw [step, Nat.add_succ, step, ihc]
  | zero =>
    rw [Nat.zero_add]
    induction c generalizing d with
    | succ c ih =>
      cases d with
      | zero =>
        rw [Nat.add_zero, base]
        cases b with
        | zero => rw [base, base]; exact congrArg ofNat (Nat.zero_add _).symm
        | succ => rfl
      | succ d => rw [step, Nat.add_succ b d, step, ih]
    | zero =>
      cases b with
      | zero =>
        rw [Nat.zero_add, base]
        cases d with
        | zero => rfl
        | succ => rfl
      | succ b =>
        cases d with
        | zero => rfl
        | succ d => rw [Nat.succ_add]; rfl

def parts (x : Int) := match x with
  | ofNat n => (n, 0)
  | negSucc n => (0, n+1)

theorem restore (x : Int) : subNatNat (parts x).1 (parts x).2 = x := by
  cases x with
  | ofNat n => exact base n
  | negSucc => rfl

theorem comm (x y : Int) : x+y = y+x := by
  rw [← restore x, ← restore y, ← combine, ← combine, Nat.add_comm (parts x).1,
    Nat.add_comm (parts x).2]

theorem assoc (x y z : Int) : x+y+z = x+(y+z) := by
  rw [← restore x, ← restore y, ← restore z, ← combine, ← combine, ← combine,
    ← combine, Nat.add_assoc, Nat.add_assoc]

theorem zero (x : Int) : 0+x = x := by rw [comm, Int.add_zero]

theorem inv (x : Int) : x + -x = 0 := by
  cases x with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => exact Int.subNatNat_self (n+1)
  | negSucc n => exact Int.subNatNat_self (n+1)

theorem swap (a b c : Int) : a+(b+c) = b+(a+c) := by
  rw [← assoc, comm a b, assoc]

theorem undo (a b : Int) : a + (b - a) = b := by
  change a + (b + -a) = b
  rw [swap, inv, Int.add_zero]

theorem subLeft (a b c : Int) : (a+b) - (a+c) = b-c := by
  have cancel (z x y : Int) (e : z+x = z+y) : x = y := by
    rw [comm z x, comm z y] at e
    have k := congrArg (fun t => t + -z) e
    change x+z+ -z = y+z+ -z at k
    rw [assoc, assoc, inv, Int.add_zero, Int.add_zero] at k
    exact k
  apply cancel (a+c)
  rw [undo, assoc, undo]

theorem subEq {a b : Int} : a-b = 0 ↔ a = b := by
  constructor
  · intro e
    have h := undo b a
    rw [e, Int.add_zero] at h
    exact h.symm
  · intro e
    cases e
    exact inv _

theorem negSub (a b : Int) : -(a-b) = b-a := by
  have h : a-b+(b-a) = 0 := by
    change a-b+(b + -a) = 0
    rw [← assoc, comm (a-b), undo, inv]
  rw [← Int.add_zero (-(a-b)), ← h, ← assoc, comm (-(a-b)), inv, zero]

theorem nonneg {x : Int} : 0 ≤ x ↔ Int.NonNeg x := by
  change Int.NonNeg (x + 0) ↔ _
  rw [Int.add_zero]

theorem positive {x : Int} : 0 < x ↔ ∃ n, x = ofNat (n+1) := by
  constructor
  · intro h
    have e : Int.NonNeg (x-1) := h
    have t := undo 1 x
    rw [comm] at t
    revert t
    generalize x-1 = z at e
    cases e with
    | mk n => exact fun t => ⟨n, t.symm⟩
  · rintro ⟨n,rfl⟩
    change Int.NonNeg (subNatNat (n+1) (0+1))
    rw [step, base]
    exact .mk _

theorem ltDiff {x y : Int} : x < y ↔ 0 < y-x := by
  change Int.NonNeg (y-(x+1)) ↔ Int.NonNeg ((y-x)-1)
  rw [← subLeft x (y-x) 1, undo]

theorem leDiff {x y : Int} : x ≤ y ↔ 0 ≤ y-x := nonneg.symm

theorem weaken {a b : Int} (h : a < b) : a ≤ b := by
  obtain ⟨n,e⟩ := positive.mp (ltDiff.mp h)
  change Int.NonNeg (b-a)
  rw [e]
  exact .mk _

theorem incompatible {a b : Int} (h : a < b) (k : b ≤ a) : False := by
  obtain ⟨n,e⟩ := positive.mp (ltDiff.mp h)
  change Int.NonNeg (a-b) at k
  rw [← negSub, e] at k
  cases k

theorem compareInt (a b : Int) : a ≤ b ∨ b < a := by
  cases e : b-a with
  | ofNat n =>
    left
    change Int.NonNeg (b-a)
    rw [e]
    exact .mk _
  | negSucc n =>
    right
    apply ltDiff.mpr
    rw [← negSub, e]
    exact positive.mpr ⟨n,rfl⟩

theorem reflLe (x : Int) : x ≤ x := by
  apply leDiff.mpr
  rw [subEq.mpr rfl]
  exact nonneg.mpr (.mk 0)

theorem ofNe {a b : Int} (h : a ≤ b) (k : a ≠ b) : a < b := by
  apply ltDiff.mpr
  change Int.NonNeg (b-a) at h
  have t : b-a ≠ 0 := fun e => k (subEq.mp e).symm
  generalize b-a = z at *
  cases h with
  | mk n => cases n with
    | zero => exact False.elim (t rfl)
    | succ n => exact positive.mpr ⟨n,rfl⟩

theorem antisym {a b : Int} (h : a ≤ b) (k : b ≤ a) : a = b :=
  match decEq a b with
  | isTrue e => e
  | isFalse e => False.elim (incompatible (ofNe h e) k)

theorem nnAdd {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by
  apply nonneg.mpr
  cases nonneg.mp ha
  cases nonneg.mp hb
  exact .mk _

theorem posAdd {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a+b := by
  obtain ⟨n,rfl⟩ := positive.mp ha
  cases nonneg.mp hb with
  | mk m =>
    apply positive.mpr
    exact ⟨n+m, congrArg ofNat (Nat.succ_add n m)⟩

theorem posMul {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a*b := by
  obtain ⟨n,rfl⟩ := positive.mp ha
  obtain ⟨m,rfl⟩ := positive.mp hb
  exact positive.mpr ⟨(n+1)*m+n,rfl⟩

/- Dominant coefficients of principal minors at a common tropical weight. -/
theorem sumNN (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => exact reflLe 0
  | cons a xs ih =>
    rw [List.sum_cons]
    exact nnAdd (h a (.head _)) (ih fun x hx => h x (.tail _ hx))

theorem sumPositive (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x)
    (w : ∃ x ∈ xs, 0 < x) : 0 < xs.sum := by
  induction xs with
  | nil => obtain ⟨_,hx,_⟩ := w; cases hx
  | cons a xs ih =>
    have ht := fun x (hx : x ∈ xs) => h x (.tail a hx)
    rw [List.sum_cons]
    obtain ⟨x,hx,p⟩ := w
    cases hx with
    | head => exact posAdd p (sumNN xs ht)
    | tail _ hx =>
      rw [comm]
      exact posAdd (ih ht ⟨x,hx,p⟩) (h a (.head _))

theorem sumZero (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) :
    xs.sum = 0 ↔ ∀ x ∈ xs, x = 0 := by
  constructor
  · intro e x hx
    cases decEq x 0 with
    | isTrue he => exact he
    | isFalse hn =>
      have p := sumPositive xs h ⟨x,hx,ofNe (h x hx) (fun k => hn k.symm)⟩
      rw [e] at p
      exact False.elim (incompatible p (reflLe _))
  · clear h
    induction xs with
    | nil => intro; rfl
    | cons a xs ih =>
      intro z
      rw [List.sum_cons, z a (.head _), zero]
      exact ih fun x hx => z x (.tail _ hx)

theorem signedContrast : ([1,-1] : List Int).sum = 0 ∧
    (1 : Int) ≠ 0 ∧ (-1 : Int) ≠ 0 := by decide

/- Two paths, with and without a shared vertex. -/
def monge2 (a b c d : Int) : Prop := b+c ≤ a+d
def tropPerm2 (a b c d : Int) : Int := max (a+d) (b+c)

theorem maxRight {x y : Int} (h : x ≤ y) : max x y = y := ite_eq_left h

theorem maxLeft {x y : Int} (h : y ≤ x) : max x y = x := by
  change (if x ≤ y then y else x) = x
  cases Int.decLe x y with
  | isTrue e => exact antisym h e
  | isFalse => rfl

theorem mongePermanent {a b c d : Int} (h : monge2 a b c d) :
    tropPerm2 a b c d = a+d := maxLeft h

def delta2 (a b c d u v w z : Int) :=
  (if b+c ≤ a+d then u*z else 0) - (if a+d ≤ b+c then v*w else 0)

theorem strictPair {a b c d u z : Int} (v w : Int) (h : b+c < a+d)
    (hu : 0 < u) (hz : 0 < z) :
    a+d > b+c ∧ delta2 a b c d u v w z = u*z ∧ 0 < delta2 a b c d u v w z := by
  unfold delta2
  rw [ite_eq_left (weaken h), ite_eq_right (incompatible h)]
  change a+d > b+c ∧ u*z+0 = u*z ∧ 0 < u*z+0
  rw [Int.add_zero]
  exact ⟨h,rfl,posMul hu hz⟩

theorem lduPermanent (a b c d : Int) :
    tropPerm2 a (a+b) (a+c) (max (a+b+c) d) = a + max (a+b+c) d := by
  apply mongePermanent
  unfold monge2
  rw [comm (a+b), assoc a c, comm c]
  apply leDiff.mpr
  rw [subLeft]
  apply leDiff.mp
  cases compareInt (a+b+c) d with
  | inl h => rw [maxRight h]; exact h
  | inr h => rw [maxLeft (weaken h)]; exact reflLe _

def gap (a b c d : Int) :=
  tropPerm2 a (a+b) (a+c) (max (a+b+c) d) - (a+d)

theorem gapFormula (a b c d : Int) : gap a b c d = max 0 (a+b+c-d) := by
  unfold gap
  rw [lduPermanent, subLeft]
  cases compareInt (a+b+c) d with
  | inl h =>
    have k : a+b+c-d ≤ 0 := by
      apply leDiff.mpr
      change 0 ≤ 0 + -(a+b+c-d)
      rw [zero, negSub]
      exact leDiff.mp h
    rw [maxRight h, maxLeft k, subEq.mpr rfl]
  | inr h => rw [maxLeft (weaken h), maxRight (leDiff.mp (weaken h))]

theorem gapPositive (a b c d : Int) : 0 < gap a b c d ↔ d < a+b+c := by
  unfold gap
  rw [lduPermanent, subLeft]
  cases compareInt (a+b+c) d with
  | inl h =>
    rw [maxRight h, subEq.mpr rfl]
    exact ⟨fun p => False.elim (incompatible p (reflLe _)),
      fun p => False.elim (incompatible p h)⟩
  | inr h => rw [maxLeft (weaken h)]; exact ltDiff.symm

theorem gapZero (a b c d : Int) : gap a b c d = 0 ↔ a+b+c ≤ d := by
  unfold gap
  rw [lduPermanent, subLeft]
  cases compareInt (a+b+c) d with
  | inl h => rw [maxRight h]; exact ⟨fun _ => h, fun _ => subEq.mpr rfl⟩
  | inr h =>
    rw [maxLeft (weaken h)]
    exact ⟨fun e => (subEq.mp e).symm ▸ reflLe _, fun k => False.elim (incompatible h k)⟩

/- Each permutation deficit is a sum of elementary rectangle slacks.
   The outside transposition uses the entire rectangle. -/
abbrev Matrix3 := Fin 3 → Fin 3 → Int

-- The generic modular numeral instance uses propositional extensionality.
local instance : OfNat (Fin 3) 0 := ⟨⟨0, by decide⟩⟩
local instance : OfNat (Fin 3) 1 := ⟨⟨1, by decide⟩⟩
local instance : OfNat (Fin 3) 2 := ⟨⟨2, by decide⟩⟩

def StrictMonge3 (A : Matrix3) : Prop :=
  A 0 1 + A 1 0 < A 0 0 + A 1 1 ∧ A 0 2 + A 1 1 < A 0 1 + A 1 2 ∧
  A 1 1 + A 2 0 < A 1 0 + A 2 1 ∧ A 1 2 + A 2 1 < A 1 1 + A 2 2

def WeakMonge3 (A : Matrix3) : Prop :=
  A 0 1 + A 1 0 ≤ A 0 0 + A 1 1 ∧ A 0 2 + A 1 1 ≤ A 0 1 + A 1 2 ∧
  A 1 1 + A 2 0 ≤ A 1 0 + A 2 1 ∧ A 1 2 + A 2 1 ≤ A 1 1 + A 2 2

def nw (A : Matrix3) := A 0 0 + A 1 1 - (A 0 1 + A 1 0)
def ne (A : Matrix3) := A 0 1 + A 1 2 - (A 0 2 + A 1 1)
def sw (A : Matrix3) := A 1 0 + A 2 1 - (A 1 1 + A 2 0)
def se (A : Matrix3) := A 1 1 + A 2 2 - (A 1 2 + A 2 1)

def wt (A : Matrix3) (i j k : Fin 3) := A 0 i + A 1 j + A 2 k

theorem subAdd (a b c d : Int) : a-b+(c-d) = (a+c)-(b+d) := by
  have e : b+d+(a-b+(c-d)) = a+c := by
    rw [assoc, swap d, undo, ← assoc, undo]
  rw [← e, comm (b+d), show ∀ x y : Int, x+y-y = x from fun x y => by
    change x+y+ -y = x
    rw [assoc, inv, Int.add_zero]]

theorem balance {a b x y : Int} (h : a+y = b+x) : a-b = x-y := by
  rw [← subLeft y, comm y a, h, comm y b, subLeft]

theorem deficitOuter (A : Matrix3) :
    A 0 0 + A 2 2 - (A 0 2 + A 2 0) = nw A + ne A + sw A + se A := by
  unfold nw ne sw se
  rw [subAdd, subAdd, subAdd]
  apply balance
  conv => lhs; simp only [assoc, comm, swap]
  conv => rhs; simp only [assoc, comm, swap]

theorem deficit102 (A : Matrix3) :
    wt A 0 1 2 - wt A 1 0 2 = nw A := by
  unfold wt nw
  apply balance
  conv => lhs; simp only [assoc, comm, swap]
  conv => rhs; simp only [assoc, comm, swap]

theorem deficit021 (A : Matrix3) :
    wt A 0 1 2 - wt A 0 2 1 = se A := by
  unfold wt se
  apply balance
  conv => lhs; simp only [assoc, comm, swap]
  conv => rhs; simp only [assoc, comm, swap]

theorem deficit120 (A : Matrix3) :
    wt A 0 1 2 - wt A 1 2 0 = nw A + sw A + se A := by
  unfold wt nw sw se
  rw [subAdd, subAdd]
  apply balance
  conv => lhs; simp only [assoc, comm, swap]
  conv => rhs; simp only [assoc, comm, swap]

theorem deficit201 (A : Matrix3) :
    wt A 0 1 2 - wt A 2 0 1 = nw A + ne A + se A := by
  unfold wt nw ne se
  rw [subAdd, subAdd]
  apply balance
  conv => lhs; simp only [assoc, comm, swap]
  conv => rhs; simp only [assoc, comm, swap]

theorem deficit210 (A : Matrix3) :
    wt A 0 1 2 - wt A 2 1 0 = nw A + ne A + sw A + se A := by
  unfold wt nw ne sw se
  rw [subAdd, subAdd, subAdd]
  apply balance
  conv => lhs; simp only [assoc, comm, swap]
  conv => rhs; simp only [assoc, comm, swap]


theorem strictOuter {A : Matrix3} (h : StrictMonge3 A) : A 0 2 + A 2 0 < A 0 0 + A 2 2 := by
  obtain ⟨p,q,r,s⟩ := h
  apply ltDiff.mpr
  rw [deficitOuter]
  exact posAdd (posAdd (posAdd (ltDiff.mp p) (leDiff.mp (weaken q)))
    (leDiff.mp (weaken r))) (leDiff.mp (weaken s))

def Dominates (A : Matrix3) (rel : Int → Int → Prop) : Prop :=
  rel (wt A 1 0 2) (wt A 0 1 2) ∧ rel (wt A 0 2 1) (wt A 0 1 2) ∧
  rel (wt A 1 2 0) (wt A 0 1 2) ∧ rel (wt A 2 0 1) (wt A 0 1 2) ∧
  rel (wt A 2 1 0) (wt A 0 1 2)

theorem strictDominance {A : Matrix3} (h : StrictMonge3 A) : Dominates A (· < ·) := by
  obtain ⟨p,q,r,s⟩ := h
  have x : 0 < nw A := ltDiff.mp p
  have y : 0 ≤ ne A := leDiff.mp (weaken q)
  have z : 0 ≤ sw A := leDiff.mp (weaken r)
  have t : 0 < se A := ltDiff.mp s
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply ltDiff.mpr; rw [deficit102]; exact x
  · apply ltDiff.mpr; rw [deficit021]; exact t
  · apply ltDiff.mpr; rw [deficit120]; exact posAdd (posAdd x z) (weaken t)
  · apply ltDiff.mpr; rw [deficit201]; exact posAdd (posAdd x y) (weaken t)
  · apply ltDiff.mpr; rw [deficit210]; exact posAdd (posAdd (posAdd x y) z) (weaken t)

theorem weakDominance {A : Matrix3} (h : WeakMonge3 A) :
    A 0 2 + A 2 0 ≤ A 0 0 + A 2 2 ∧ Dominates A (· ≤ ·) := by
  obtain ⟨p,q,r,s⟩ := h
  have x : 0 ≤ nw A := leDiff.mp p
  have y : 0 ≤ ne A := leDiff.mp q
  have z : 0 ≤ sw A := leDiff.mp r
  have t : 0 ≤ se A := leDiff.mp s
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply leDiff.mpr; rw [deficitOuter]; exact nnAdd (nnAdd (nnAdd x y) z) t
  · apply leDiff.mpr; rw [deficit102]; exact x
  · apply leDiff.mpr; rw [deficit021]; exact t
  · apply leDiff.mpr; rw [deficit120]; exact nnAdd (nnAdd x z) t
  · apply leDiff.mpr; rw [deficit201]; exact nnAdd (nnAdd x y) t
  · apply leDiff.mpr; rw [deficit210]; exact nnAdd (nnAdd (nnAdd x y) z) t

theorem zeroPair {x y : Int} (p : 0 ≤ x) (q : 0 ≤ y) :
    x+y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro e
    have l : 0 ≤ -x := by
      rw [← Int.add_zero (-x), ← e, ← assoc, comm (-x), inv, zero]
      rw [e]
      exact q
    have k : x ≤ 0 := leDiff.mpr (by change 0 ≤ 0 + -x; rw [zero]; exact l)
    have a := antisym k p
    rw [a, zero] at e
    exact ⟨a,e⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem principalTies {A : Matrix3} (h : WeakMonge3 A) :
    (A 0 0 + A 1 1 = A 0 1 + A 1 0 ↔ nw A = 0) ∧
    (A 1 1 + A 2 2 = A 1 2 + A 2 1 ↔ se A = 0) ∧
    (A 0 0 + A 2 2 = A 0 2 + A 2 0 ↔
      nw A = 0 ∧ ne A = 0 ∧ sw A = 0 ∧ se A = 0) := by
  obtain ⟨p,q,r,s⟩ := h
  have x : 0 ≤ nw A := leDiff.mp p
  have y : 0 ≤ ne A := leDiff.mp q
  have z : 0 ≤ sw A := leDiff.mp r
  have t : 0 ≤ se A := leDiff.mp s
  refine ⟨subEq.symm, subEq.symm, ?_⟩
  constructor
  · intro e
    have k := subEq.mpr e
    rw [deficitOuter] at k
    obtain ⟨b,f⟩ := (zeroPair (nnAdd (nnAdd x y) z) t).mp k
    obtain ⟨a,c⟩ := (zeroPair (nnAdd x y) z).mp b
    exact ⟨((zeroPair x y).mp a).1, ((zeroPair x y).mp a).2, c, f⟩
  · rintro ⟨a,b,c,d⟩
    apply subEq.mp
    rw [deficitOuter,a,b,c,d]
    rfl

/- Signed determinant terms at the diagonal weight. Under weak Monge this
   weight is maximal, so only other permutations of equal weight enter. -/
def term (A C : Matrix3) (i j k : Fin 3) :=
  if wt A 0 1 2 ≤ wt A i j k then C 0 i * C 1 j * C 2 k else 0

def delta3 (A C : Matrix3) :=
  C 0 0 * C 1 1 * C 2 2 + term A C 1 2 0 + term A C 2 0 1 -
    (term A C 1 0 2 + term A C 0 2 1 + term A C 2 1 0)

def pair (A C : Matrix3) (i j : Fin 3) :=
  delta2 (A i i) (A i j) (A j i) (A j j) (C i i) (C i j) (C j i) (C j j)

theorem diagonalProducts {A : Matrix3} (h : StrictMonge3 A) (C : Matrix3)
    (p : ∀ i, 0 < C i i) :
    (pair A C 0 1 = C 0 0 * C 1 1 ∧ 0 < pair A C 0 1) ∧
    (pair A C 0 2 = C 0 0 * C 2 2 ∧ 0 < pair A C 0 2) ∧
    (pair A C 1 2 = C 1 1 * C 2 2 ∧ 0 < pair A C 1 2) ∧
    (delta3 A C = C 0 0 * C 1 1 * C 2 2 ∧ 0 < delta3 A C) := by
  refine ⟨(strictPair _ _ h.1 (p 0) (p 1)).2,
    (strictPair _ _ (strictOuter h) (p 0) (p 2)).2,
    (strictPair _ _ h.2.2.2 (p 1) (p 2)).2, ?_⟩
  obtain ⟨a,b,c,d,e⟩ := strictDominance h
  unfold delta3 term
  rw [ite_eq_right (incompatible a), ite_eq_right (incompatible b),
      ite_eq_right (incompatible c), ite_eq_right (incompatible d),
      ite_eq_right (incompatible e), Int.add_zero, Int.add_zero]
  have v := posMul (posMul (p 0) (p 1)) (p 2)
  exact ⟨Int.add_zero _, by
    change 0 < C 0 0 * C 1 1 * C 2 2 + 0
    rw [Int.add_zero]
    exact v⟩

-- Keep the tropical maximum and sum the coefficients in case of a tie.
def merge (x y : Int × Int) : Int × Int :=
  if x.1 < y.1 then y else if y.1 < x.1 then x else (x.1,x.2+y.2)

theorem mergePositive {x y : Int × Int} (p : 0 < x.2) (q : 0 < y.2) :
    0 < (merge x y).2 := by
  unfold merge
  cases Int.decLt x.1 y.1 with
  | isTrue => exact q
  | isFalse =>
    cases Int.decLt y.1 x.1 with
    | isTrue => exact p
    | isFalse => exact posAdd p (weaken q)

def D1 (A C : Matrix3) :=
  (merge (merge (A 0 0,C 0 0) (A 1 1,C 1 1)) (A 2 2,C 2 2)).2

def minor2 (A C : Matrix3) (i j : Fin 3) :=
  (tropPerm2 (A i i) (A i j) (A j i) (A j j), pair A C i j)

def D2 (A C : Matrix3) :=
  (merge (merge (minor2 A C 0 1) (minor2 A C 0 2)) (minor2 A C 1 2)).2

theorem dominantPositive {A : Matrix3} (h : StrictMonge3 A) (C : Matrix3)
    (p : ∀ i, 0 < C i i) : 0 < D1 A C ∧ 0 < D2 A C ∧ 0 < delta3 A C := by
  obtain ⟨a,b,c,d⟩ := diagonalProducts h C p
  unfold D1 D2
  refine ⟨mergePositive ?_ (p 2), mergePositive ?_ c.2, d.2⟩
  · exact mergePositive (x := (A 0 0,C 0 0)) (y := (A 1 1,C 1 1)) (p 0) (p 1)
  · exact mergePositive (x := minor2 A C 0 1) (y := minor2 A C 0 2) a.2 b.2

/- Realise an arbitrary choice of the four slacks by cumulative sums. -/
def row (a b c : Int) (i : Fin 3) : Int :=
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

def matrix (x y z : Fin 3 → Int) (i : Fin 3) :=
  match i.val with
  | 0 => x
  | 1 => y
  | _ => z

def bit (b : Bool) : Int := if b then 1 else 0

def corners (p q r s : Bool) : Matrix3 :=
  let a := bit p
  let b := bit q
  let c := bit r
  let d := bit s
  matrix (row 0 0 0) (row 0 a (a+b)) (row 0 (a+c) (a+b+c+d))

theorem allPatterns (p q r s : Bool) :
    let A := corners p q r s
    WeakMonge3 A ∧ nw A = bit p ∧ ne A = bit q ∧ sw A = bit r ∧ se A = bit s := by
  unfold WeakMonge3
  cases p <;> cases q <;> cases r <;> cases s <;> decide

def signedWeights := matrix (row 0 0 5) (row 0 0 5) (row 5 5 10)
def signedCoeffs := matrix (row 2 1 1) (row 1 1 1) (row 1 2 1)

theorem signedLift :
    WeakMonge3 signedWeights ∧
    (minor2 signedWeights signedCoeffs 0 1).1 = 0 ∧
    minor2 signedWeights signedCoeffs 0 2 = (10,1) ∧
    minor2 signedWeights signedCoeffs 1 2 = (10,-1) ∧
    D2 signedWeights signedCoeffs = 0 := by
  unfold WeakMonge3
  decide

/- Tridiagonal LDU with both off-diagonal factors t. For consecutive
   diagonal exponents u,v the new diagonal is t^v + t^(u+2), and the
   two opposing off-diagonal entries are both t^(u+1). A permutation
   either fixes the last index or exchanges the final two indices.
   Retain every signed monomial, including multiplicities. -/
abbrev Terms := List (Int × Bool)

structure Expansion where
  best : Int
  terms : Terms

def shiftTerms (d : Int) (flip : Bool) : Terms → Terms
  | [] => []
  | (e,s)::xs => (e+d, if flip then !s else s)::shiftTerms d flip xs

def extend (u v : Int) (prev curr : Expansion) : Expansion :=
  let cross := (u+1)+(u+1)
  ⟨max (curr.best + max v (u+2)) (prev.best + cross),
    shiftTerms v false curr.terms ++ shiftTerms (u+2) false curr.terms ++
    shiftTerms cross true prev.terms⟩

def continuant (u : Int) (prev curr : Expansion) : List Int → Expansion
  | [] => curr
  | v::vs => continuant v curr (extend u v prev curr) vs

def ldu (a : Int) (ds : List Int) :=
  continuant a ⟨0,[(0,true)]⟩ ⟨a,[(a,true)]⟩ ds

def insertExp (x : Int) : List Int → List Int
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insertExp x ys

def exponents (sign : Bool) : Terms → List Int
  | [] => []
  | (e,s)::xs =>
    let rest := exponents sign xs
    if s == sign then insertExp e rest else rest

-- The positive terms exactly match the negative terms plus one copy of t^d.
def monomial (E : Expansion) (d : Int) : Prop :=
  exponents true E.terms = insertExp d (exponents false E.terms)

theorem lduTwo : (ldu 3 [2]).best = 8 ∧ monomial (ldu 3 [2]) 5 ∧ gap 3 1 1 2 = 3 := by
  unfold monomial
  decide

theorem lduThree :
    let E := ldu 4 [2,0]
    E.best = 14 ∧ monomial E 6 ∧ E.best - 6 = 8 := by
  unfold monomial
  decide

theorem lduFour :
    let E := ldu 5 [3,1,0]
    E.best = 20 ∧ monomial E 9 ∧ E.best - 9 = 11 := by
  unfold monomial
  decide
#print axioms step
#print axioms base
#print axioms combine
#print axioms restore
#print axioms comm
#print axioms assoc
#print axioms zero
#print axioms inv
#print axioms swap
#print axioms undo
#print axioms subLeft
#print axioms subEq
#print axioms negSub
#print axioms nonneg
#print axioms positive
#print axioms ltDiff
#print axioms leDiff
#print axioms weaken
#print axioms incompatible
#print axioms compareInt
#print axioms reflLe
#print axioms ofNe
#print axioms antisym
#print axioms nnAdd
#print axioms posAdd
#print axioms posMul
#print axioms sumNN
#print axioms sumPositive
#print axioms sumZero
#print axioms signedContrast
#print axioms maxRight
#print axioms maxLeft
#print axioms mongePermanent
#print axioms strictPair
#print axioms lduPermanent
#print axioms gapFormula
#print axioms gapPositive
#print axioms gapZero
#print axioms subAdd
#print axioms balance
#print axioms deficitOuter
#print axioms deficit102
#print axioms deficit021
#print axioms deficit120
#print axioms deficit201
#print axioms deficit210
#print axioms strictOuter
#print axioms strictDominance
#print axioms weakDominance
#print axioms zeroPair
#print axioms principalTies
#print axioms diagonalProducts
#print axioms mergePositive
#print axioms dominantPositive
#print axioms allPatterns
#print axioms signedLift
#print axioms lduTwo
#print axioms lduThree
#print axioms lduFour

end TropicalTNCancellation
