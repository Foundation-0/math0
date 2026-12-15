import Init

namespace Battani

-- Develop integer arithmetic without propositional extensionality.
abbrev N := Int.ofNat
abbrev D := Int.subNatNat

theorem dz (a : Nat) : D a 0 = N a := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem zd (a : Nat) : D 0 a = -N a := by
  cases a with
  | zero => rfl
  | succ a =>
    unfold D Int.subNatNat
    rw [Nat.sub_zero]
    rfl

theorem ds (a b : Nat) : D (a+1) (b+1) = D a b := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem plus (x y : Int) : x+y = y+x := by
  cases x <;> cases y
  · exact congrArg N (Nat.add_comm ..)
  · rfl
  · rfl
  · exact congrArg (fun k => Int.negSucc k.succ) (Nat.add_comm ..)

theorem shift (a b c : Nat) : D a b + N c = D (a+c) b := by
  induction b generalizing a with
  | zero => rw [dz, dz]; rfl
  | succ b ih =>
    cases a with
    | zero => rw [zd, Nat.zero_add]; rfl
    | succ a => rw [ds, Nat.succ_add, ds, ih]

theorem down (a b c : Nat) : D a b + -N c = D a (b+c) := by
  induction a generalizing b with
  | zero =>
    rw [zd, zd]
    cases b <;> cases c
    · rfl
    · rw [Nat.zero_add, plus]; exact Int.add_zero _
    · exact Int.add_zero _
    · rw [Nat.succ_add]; rfl
  | succ a ih =>
    cases b with
    | zero =>
      rw [dz, Nat.zero_add]
      cases c
      · exact (dz _).symm
      · rfl
    | succ b => rw [ds, Nat.succ_add, ds, ih]

theorem diff (a b : Nat) : D a b = N a + -N b := by rw [← dz a, down, Nat.zero_add]

theorem shiftBoth (a b c d : Nat) : D a b + D c d = D (a+c) (b+d) := by
  induction d generalizing c with
  | zero => rw [dz, shift, Nat.add_zero]
  | succ d ih =>
    cases c with
    | zero => rw [zd, down, Nat.add_zero]; rfl
    | succ c => rw [ds, ih]; exact (ds _ _).symm

theorem represent (x : Int) : ∃ a b, x = D a b := by
  cases x with
  | ofNat a => exact ⟨a, 0, (dz a).symm⟩
  | negSucc b => exact ⟨0, b+1, (zd (b+1)).symm⟩

theorem assoc (x y z : Int) : x+y+z = x+(y+z) := by
  obtain ⟨a,b,rfl⟩ := represent x
  obtain ⟨c,d,rfl⟩ := represent y
  obtain ⟨e,f,rfl⟩ := represent z
  rw [shiftBoth, shiftBoth, shiftBoth, shiftBoth, Nat.add_assoc, Nat.add_assoc]

theorem inv (x : Int) : x + -x = 0 := by
  have h (a : Nat) : D a a = 0 := by
    induction a with
    | zero => rfl
    | succ a ih => rw [ds, ih]
  cases x with
  | ofNat a => exact (diff a a).symm.trans (h a)
  | negSucc a => exact h (a+1)

theorem lc (a b c : Int) : a+(b+c) = b+(a+c) := by rw [← assoc, plus a, assoc]
def Same {α : Type} (a b : α) := a = b

theorem az (x : Int) : 0+x = x := by rw [plus, Int.add_zero]

theorem dropRight (x y : Int) : x+y + -y = x := by rw [assoc, inv, Int.add_zero]

theorem negUnique {x y : Int} (h : x+y = 0) : x = -y := by
  rw [← dropRight x y, h, az]

theorem negSum (x y : Int) : -(x+y) = -x + -y := by
  symm
  apply negUnique
  rw [plus, assoc, lc y, ← assoc, inv, inv, az]

theorem flipMul (x y : Int) : x*y = y*x := by
  cases x <;> cases y
  · exact congrArg N (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg N (Nat.mul_comm ..)

theorem negNatMul (a b : Nat) : (-N a)*N b = -N (a*b) := by
  cases a with
  | zero => change N (0*b) = _; rw [Nat.zero_mul]; rfl
  | succ a => rfl

theorem negMul (x y : Int) : (-x)*y = -(x*y) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => exact negNatMul a b
    | negSucc b =>
      cases a with
      | zero =>
        change -N (0*(b+1)) = -(-N (0*(b+1)))
        rw [Nat.zero_mul]; rfl
      | succ a => exact (Int.neg_neg _).symm
  | negSucc a =>
    cases y with
    | ofNat b => exact (Int.neg_neg _).symm
    | negSucc b => rfl

theorem mulNeg (x y : Int) : x*(-y) = -(x*y) := by rw [flipMul, negMul, flipMul]

theorem mulDiff (a b c : Nat) : N a * D b c = D (a*b) (a*c) := by
  induction c generalizing b with
  | zero => rw [dz, Nat.mul_zero, dz]; rfl
  | succ c ih =>
    cases b with
    | zero => rw [zd, Nat.mul_zero, zd, mulNeg]; rfl
    | succ b =>
      rw [ds, ih, Nat.mul_succ, Nat.mul_succ]
      have h (u v k : Nat) : D (u+k) (v+k) = D u v := by
        induction k with
        | zero => rfl
        | succ k hk => exact (ds _ _).trans hk
      exact (h ..).symm

theorem distrib (x y z : Int) : x*(y+z) = x*y+x*z := by
  have h (a : Nat) : N a*(y+z) = N a*y+N a*z := by
    obtain ⟨b,c,rfl⟩ := represent y
    obtain ⟨d,e,rfl⟩ := represent z
    rw [shiftBoth, mulDiff, mulDiff, mulDiff, shiftBoth, Nat.mul_add, Nat.mul_add]
  cases x with
  | ofNat a => exact h a
  | negSucc a =>
    change (-N (a+1)) * _ = (-N (a+1))*y + (-N (a+1))*z
    rw [negMul, negMul, negMul, h, negSum]

theorem distR (x y z : Int) : (x+y)*z = x*z+y*z := by
  rw [flipMul, distrib, flipMul z, flipMul z]

theorem times (x y z : Int) : x*y*z = x*(y*z) := by
  have h (a b c : Nat) : N a*N b*N c = N a*(N b*N c) := by
    apply congrArg N
    induction c with
    | zero => rfl
    | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]
  obtain ⟨a,b,rfl⟩ := represent x
  obtain ⟨c,d,rfl⟩ := represent y
  obtain ⟨e,f,rfl⟩ := represent z
  change Same _ _
  simp only [diff, distR, distrib, mulNeg, negMul, h]
  rfl

theorem mlc (a b c : Int) : a*(b*c) = b*(a*c) := by rw [← times, flipMul a, times]

theorem move (a b c : Int) : a-b = c ↔ a = c+b := by
  rw [Int.sub_eq_add_neg]
  constructor
  · intro h; rw [← h, assoc, plus (-b), inv, Int.add_zero]
  · intro h; rw [h, dropRight]

theorem square (a : Int) : a^2 = a*a := by
  have h (n : Nat) : n^2 = n*n := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  cases a with
  | ofNat n => exact congrArg N (h n)
  | negSucc n => exact congrArg N (h (n+1))

theorem subSquare (x y : Int) : (x-y)^2 = (x*x+y*y)-(x*y+y*x) := by
  rw [square, Int.sub_eq_add_neg, Int.sub_eq_add_neg, negSum, distrib, distR,
      distR, negMul, negMul, mulNeg, mulNeg, Int.neg_neg]
  change Same _ _
  simp only [assoc, plus, lc]
  rfl

set_option linter.unusedSimpArgs false in
macro "collectProducts" : tactic => `(tactic| (
  change Same _ _
  simp only [square, distrib, distR, times, flipMul, mlc, assoc, plus, lc]
  rfl))

/-! ## Chord bisection and homogeneous Chebyshev polynomials -/

theorem supplementary (R c : Int) : 2*R*(R-c)+2*R*(R+c) = 4*R^2 := by
  rw [Int.sub_eq_add_neg, distrib, mulNeg, distrib, ← assoc, assoc (2*R*R),
      plus (-(2*R*c)), assoc, assoc, plus (-(2*R*c)), inv, Int.add_zero]
  change _ = ((2:Int)+2)*R^2
  rw [square, distR, times]

theorem bisection (R d h : Int) :
    (2*R^2-h)^2 = R^2*(4*R^2-d) ↔ R^2*d = h*(4*R^2-h) := by
  have aux (a b c : Int) : a*(b-c) = a*b-a*c := by
    rw [Int.sub_eq_add_neg, distrib, mulNeg, Int.sub_eq_add_neg]
  have sq (x : Int) : 2*x*(2*x) = x*(4*x) := by
    change _ = x*((2*2)*x)
    collectProducts
  have dbl (x : Int) : 2*x*h+h*(2*x) = h*(4*x) := by
    change _ = h*((2+2)*x)
    collectProducts
  rw [subSquare, sq, dbl, aux, aux]
  constructor
  · intro e
    apply Eq.symm
    apply (move ..).mpr
    have z := (move ..).mp e
    rw [← dropRight (h*(4*R^2)) (R^2*(4*R^2)-R^2*d), plus (h*(4*R^2)), ← z,
        Int.sub_eq_add_neg, negSum, Int.neg_neg, lc, ← assoc, ← assoc, plus (-_), inv, az, plus]
  · intro e
    rw [(move ..).mp e.symm, Int.sub_eq_add_neg, negSum, assoc, ← assoc (h*h),
        plus (h*h), assoc (-(R^2*d)), inv, Int.add_zero, Int.sub_eq_add_neg]

-- Multiplication by p + √(p²-q²) in the quadratic algebra.
def pair (p q : Int) : Nat → Int × Int
  | 0 => (1,0)
  | m+1 =>
    let (x,y) := pair p q m
    (p*x-(q^2-p^2)*y, x+p*y)

def Tq (m : Nat) (p q : Int) := (pair p q m).1
def Uq (m : Nat) (p q : Int) := (pair p q (m+1)).2
def T (m : Nat) (c : Int) := Tq m c 1
def U (m : Nat) (c : Int) := Uq m c 1

-- The two coordinates obey the usual second-order Chebyshev recurrence.
theorem recurrence (p q x y : Int) :
    let d := q^2-p^2
    let u := p*x-d*y
    let v := x+p*y
    p*u-d*v = 2*p*u-q^2*x ∧ u+p*v = 2*p*v-q^2*y := by
  have aux (d : Int) (e : q^2 = d+p^2) :
      p*(p*x-d*y)-d*(x+p*y) = 2*p*(p*x-d*y)-q^2*x ∧
      (p*x-d*y)+p*(x+p*y) = 2*p*(x+p*y)-q^2*y := by
    have two : 2*p = p+p := by
      change ((1:Int)+1)*p = _
      rw [distR, Int.one_mul]
    rw [two, e]
    constructor
    · symm
      apply (move ..).mpr
      rw [← Int.add_zero ((p+p)*(p*x-d*y)), ← inv (d*x)]
      change Same _ _
      simp only [square, Int.sub_eq_add_neg, distrib, negSum, mulNeg,
        flipMul, mlc, assoc, plus, lc]
      rfl
    · symm
      apply (move ..).mpr
      rw [← Int.add_zero ((p+p)*(x+p*y)), ← inv (d*y)]
      change Same _ _
      simp only [square, Int.sub_eq_add_neg, distrib,
        flipMul, mlc, assoc, plus, lc]
      rfl
  exact aux _ ((move ..).mp rfl)

theorem chebyshevT (m : Nat) (p q : Int) :
    Tq (m+2) p q = 2*p*Tq (m+1) p q - q^2*Tq m p q :=
  (recurrence p q (pair p q m).1 (pair p q m).2).1

theorem chebyshevU (m : Nat) (p q : Int) :
    Uq (m+2) p q = 2*p*Uq (m+1) p q - q^2*Uq m p q :=
  (recurrence p q (pair p q (m+1)).1 (pair p q (m+1)).2).2

theorem normStep (p d x y : Int) :
    (p*x-d*y)^2+d*(x+p*y)^2 = (p^2+d)*(x^2+d*y^2) := by
  rw [subSquare, Int.sub_eq_add_neg, plus (_ + -_), ← assoc]
  apply (move ..).mpr
  collectProducts

theorem doubleEven (m : Nat) : (2*m)%2 = 0 := by
  have go (k fuel : Nat) (h : 2*k < fuel) :
      Nat.modCore.go 2 (by decide) fuel (2*k) h = 0 := by
    induction k generalizing fuel with
    | zero => cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ h)
      | succ f => rfl
    | succ k ih =>
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ h)
      | succ f =>
        have l : 2*k < f := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt h)
        exact ih f l
  cases m with
  | zero => rfl
  | succ k =>
    change Nat.modCore (2*(k+1)) 2 = 0
    unfold Nat.modCore
    exact go (k+1) _ (Nat.lt_succ_self _)

theorem evenPower (q : Int) (m : Nat) : q^(2*m) = N (q.natAbs^(2*m)) := by
  cases q with
  | ofNat n => rfl
  | negSucc n =>
    exact ite_eq_left (doubleEven m)

theorem powTwoMore (a k : Nat) : a^(k+2) = a^k*a^2 := by
  have ma (x y z : Nat) : x*y*z = x*(y*z) := by
    induction z with
    | zero => rfl
    | succ z ih => rw [Nat.mul_succ, Nat.mul_succ y, Nat.mul_add, ih]
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ a 1, Nat.pow_succ a 0, Nat.pow_zero, Nat.one_mul, ma]

theorem normPair (p q : Int) (m : Nat) :
    (pair p q m).1^2+(q^2-p^2)*(pair p q m).2^2 = q^(2*m) := by
  induction m with
  | zero =>
    rw [evenPower, Nat.mul_zero, Nat.pow_zero]
    change (1:Int) + _ * 0 = 1
    rw [Int.mul_zero, Int.add_zero]
  | succ m ih =>
    rw [pair]
    change (p*(pair p q m).1 - (q^2-p^2)*(pair p q m).2)^2 +
      (q^2-p^2)*((pair p q m).1+p*(pair p q m).2)^2 = _
    rw [normStep, ih, plus (p^2), (move ..).mp (Eq.refl (q^2-p^2)) |>.symm,
        flipMul, evenPower q m, evenPower q (m+1), Nat.mul_succ, evenPower q 1,
        powTwoMore _ (2*m)]
    rfl

theorem rationalPell (m : Nat) (p q : Int) :
    Tq (m+1) p q ^ 2 + (q^2-p^2)*Uq m p q ^ 2 = q^(2*(m+1)) :=
  normPair p q (m+1)

theorem pell (m : Nat) (c : Int) : T (m+1) c ^ 2 + (1-c^2)*U m c ^ 2 = 1 := by
  have unit (k : Nat) : (1:Nat)^k = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ, ih]
  exact (rationalPell m c 1).trans ((evenPower 1 _).trans (congrArg N (unit _)))

def sample (a b : Int) (m : Nat) : Prop :=
  let p := b^2-a^2
  let s := 2*a*b
  let q := b^2+a^2
  p^2+s^2 = q^2 ∧ Tq m p q ^ 2 + s^2 * Uq (m-1) p q ^ 2 = q^(2*m)

theorem samplePell (a b : Int) (m : Nat) : sample a b (m+1) := by
  have h : (b^2-a^2)^2 + (2*a*b)^2 = (b^2+a^2)^2 := by
    rw [subSquare, Int.sub_eq_add_neg, plus (_ + -_), ← assoc]
    apply (move ..).mpr
    change ((1+1 : Int)*a*b)^2 + _ = _
    simp only [distR, Int.one_mul]
    collectProducts
  refine ⟨h, ?_⟩
  have e := (move ((b^2+a^2)^2) ((b^2-a^2)^2) ((2*a*b)^2)).mpr
    (h.symm.trans (plus ..))
  exact e ▸ rationalPell m (b^2-a^2) (b^2+a^2)

theorem fiveSamples (m : Nat) (_lo : 1 ≤ m) (_hi : m ≤ 12) :
    sample 1 2 m ∧ sample 1 3 m ∧ sample 2 3 m ∧ sample 1 5 m ∧ sample 3 4 m := by
  cases m with
  | zero => exact False.elim (Nat.not_succ_le_zero _ _lo)
  | succ m => exact ⟨samplePell .., samplePell .., samplePell .., samplePell .., samplePell ..⟩

/-! ## Ordered matrix products and the Strang defect -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

instance : Add Mat2 := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩⟩
instance : Sub Mat2 := ⟨fun x y => ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩⟩
instance : Neg Mat2 := ⟨fun x => ⟨-x.a,-x.b,-x.c,-x.d⟩⟩
instance : Mul Mat2 := ⟨fun x y =>
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩⟩
instance matZero : OfNat Mat2 0 := ⟨⟨0,0,0,0⟩⟩
instance matOne : OfNat Mat2 1 := ⟨⟨1,0,0,1⟩⟩

def comm (x y : Mat2) := x*y-y*x
def matPow (x : Mat2) : Nat → Mat2
  | 0 => 1
  | n+1 => matPow x n * x

theorem entries {x y : Mat2} (a : x.a = y.a) (b : x.b = y.b)
    (c : x.c = y.c) (d : x.d = y.d) : x = y := by
  cases x; cases y; cases a; cases b; cases c; cases d; rfl

theorem mPlus (x y : Mat2) : x+y = y+x :=
  entries (plus x.a y.a) (plus x.b y.b) (plus x.c y.c) (plus x.d y.d)

theorem mAssoc (x y z : Mat2) : x+y+z = x+(y+z) :=
  entries (assoc x.a y.a z.a) (assoc x.b y.b z.b) (assoc x.c y.c z.c) (assoc x.d y.d z.d)

theorem mLC (x y z : Mat2) : x+(y+z) = y+(x+z) := by rw [← mAssoc, mPlus x, mAssoc]

theorem mZero (x : Mat2) : x+0 = x :=
  entries (Int.add_zero x.a) (Int.add_zero x.b) (Int.add_zero x.c) (Int.add_zero x.d)

theorem restore (x y : Mat2) : x-y+y = x :=
  entries ((move ..).mp (Eq.refl (x.a-y.a))).symm ((move ..).mp (Eq.refl (x.b-y.b))).symm
    ((move ..).mp (Eq.refl (x.c-y.c))).symm ((move ..).mp (Eq.refl (x.d-y.d))).symm

theorem mDrop (x y : Mat2) : x+y-y = x :=
  entries ((move (x.a+y.a) y.a x.a).mpr rfl) ((move (x.b+y.b) y.b x.b).mpr rfl)
    ((move (x.c+y.c) y.c x.c).mpr rfl) ((move (x.d+y.d) y.d x.d).mpr rfl)

theorem mMove {x y z : Mat2} (h : x = z+y) : x-y = z := by rw [h, mDrop]

theorem mBalance {a b c d : Mat2} (h : a+d = c+b) : a-b = c-d := by
  apply mMove
  rw [← mDrop a d, h]
  apply mMove
  rw [mAssoc, mPlus b, ← mAssoc, restore]

section MatrixProofs
set_option linter.unusedSimpArgs false

theorem mTimes (x y z : Mat2) : x*y*z = x*(y*z) := by
  apply entries
  · change (x.a*y.a+x.b*y.c)*z.a+(x.a*y.b+x.b*y.d)*z.c =
      x.a*(y.a*z.a+y.b*z.c)+x.b*(y.c*z.a+y.d*z.c)
    collectProducts
  · change (x.a*y.a+x.b*y.c)*z.b+(x.a*y.b+x.b*y.d)*z.d =
      x.a*(y.a*z.b+y.b*z.d)+x.b*(y.c*z.b+y.d*z.d)
    collectProducts
  · change (x.c*y.a+x.d*y.c)*z.a+(x.c*y.b+x.d*y.d)*z.c =
      x.c*(y.a*z.a+y.b*z.c)+x.d*(y.c*z.a+y.d*z.c)
    collectProducts
  · change (x.c*y.a+x.d*y.c)*z.b+(x.c*y.b+x.d*y.d)*z.d =
      x.c*(y.a*z.b+y.b*z.d)+x.d*(y.c*z.b+y.d*z.d)
    collectProducts

theorem mDist (x y z : Mat2) : x*(y+z) = x*y+x*z := by
  have row (a b c d e f : Int) : a*(c+e)+b*(d+f) = a*c+b*d+(a*e+b*f) := by
    collectProducts
  exact entries (row x.a x.b y.a y.c z.a z.c) (row x.a x.b y.b y.d z.b z.d)
    (row x.c x.d y.a y.c z.a z.c) (row x.c x.d y.b y.d z.b z.d)

theorem mDistR (x y z : Mat2) : (x+y)*z = x*z+y*z := by
  have row (a b c d e f : Int) : (a+c)*e+(b+d)*f = a*e+b*f+(c*e+d*f) := by
    collectProducts
  exact entries (row x.a x.b y.a y.b z.a z.c) (row x.a x.b y.a y.b z.b z.d)
    (row x.c x.d y.c y.d z.a z.c) (row x.c x.d y.c y.d z.b z.d)

theorem mLeft (x : Mat2) : 1*x = x := by
  have h (a b : Int) : 1*a+0*b = a := by
    rw [Int.one_mul, flipMul 0, Int.mul_zero, Int.add_zero]
  have g (a b : Int) : 0*a+1*b = b := (plus ..).trans (h b a)
  exact entries (h x.a x.c) (h x.b x.d) (g x.a x.c) (g x.b x.d)

theorem mRight (x : Mat2) : x*1 = x := by
  have h (a b : Int) : a*1+b*0 = a := by
    rw [flipMul a, Int.one_mul, Int.mul_zero, Int.add_zero]
  have g (a b : Int) : a*0+b*1 = b := (plus ..).trans (h b a)
  exact entries (h x.a x.b) (g x.a x.b) (h x.c x.d) (g x.c x.d)

-- Only sums commute. Products are reassociated in their original order.
macro "wordsNF" : tactic => `(tactic| (
  change Same _ _
  simp only [mDist, mDistR, mLeft, mRight, mTimes, mAssoc, mPlus, mLC]
  rfl))

theorem expand2 (e1 e2 v1 v2 : Mat2) :
    (e1+v1)*(e2+v2) - v1*v2 =
      (e1*v2 +
      v1*e2) +
      (e1*e2) := by
  apply mMove
  wordsNF

theorem telescope2 (u1 u2 v1 v2 : Mat2) :
    u1*u2 - v1*v2 =
      ((u1-v1)*v2 +
      v1*(u2-v2)) +
      ((u1-v1)*(u2-v2)) := by
  have h := expand2 (u1-v1) (u2-v2) v1 v2
  rw [restore u1, restore u2] at h
  exact h

theorem interaction2 (e1 e2 : Mat2) :
    (1+e1)*(1+e2) - 1 =
      (e1 + e2) +
      (e1*e2) := by
  apply mMove
  wordsNF

theorem centered2 (e1 e2 : Mat2) (h : e1 + e2 = 0) :
    (1+e1)*(1+e2) - 1 =
      e1*e2 := by
  rw [interaction2, h, mPlus, mZero]

theorem expand3 (e1 e2 e3 v1 v2 v3 : Mat2) :
    (e1+v1)*(e2+v2)*(e3+v3) - v1*v2*v3 =
      (e1*v2*v3 +
      v1*e2*v3 +
      v1*v2*e3) +
      (e1*e2*(e3+v3) +
      e1*v2*e3 +
      v1*e2*e3) := by
  apply mMove
  wordsNF

theorem telescope3 (u1 u2 u3 v1 v2 v3 : Mat2) :
    u1*u2*u3 - v1*v2*v3 =
      ((u1-v1)*v2*v3 +
      v1*(u2-v2)*v3 +
      v1*v2*(u3-v3)) +
      ((u1-v1)*(u2-v2)*u3 +
      (u1-v1)*v2*(u3-v3) +
      v1*(u2-v2)*(u3-v3)) := by
  have h := expand3 (u1-v1) (u2-v2) (u3-v3) v1 v2 v3
  rw [restore u1, restore u2, restore u3] at h
  exact h

theorem interaction3 (e1 e2 e3 : Mat2) :
    (1+e1)*(1+e2)*(1+e3) - 1 =
      (e1 + e2 + e3) +
      (e1*e2*(1+e3) +
      e1*e3 +
      e2*e3) := by
  apply mMove
  wordsNF

theorem centered3 (e1 e2 e3 : Mat2) (h : e1 + e2 + e3 = 0) :
    (1+e1)*(1+e2)*(1+e3) - 1 =
      e1*e2*(1+e3) +
      e1*e3 +
      e2*e3 := by
  rw [interaction3, h, mPlus, mZero]

theorem expand4 (e1 e2 e3 e4 v1 v2 v3 v4 : Mat2) :
    (e1+v1)*(e2+v2)*(e3+v3)*(e4+v4) - v1*v2*v3*v4 =
      (e1*v2*v3*v4 +
      v1*e2*v3*v4 +
      v1*v2*e3*v4 +
      v1*v2*v3*e4) +
      (e1*e2*(e3+v3)*(e4+v4) +
      e1*v2*e3*(e4+v4) +
      e1*v2*v3*e4 +
      v1*e2*e3*(e4+v4) +
      v1*e2*v3*e4 +
      v1*v2*e3*e4) := by
  apply mMove
  wordsNF

theorem telescope4 (u1 u2 u3 u4 v1 v2 v3 v4 : Mat2) :
    u1*u2*u3*u4 - v1*v2*v3*v4 =
      ((u1-v1)*v2*v3*v4 +
      v1*(u2-v2)*v3*v4 +
      v1*v2*(u3-v3)*v4 +
      v1*v2*v3*(u4-v4)) +
      ((u1-v1)*(u2-v2)*u3*u4 +
      (u1-v1)*v2*(u3-v3)*u4 +
      (u1-v1)*v2*v3*(u4-v4) +
      v1*(u2-v2)*(u3-v3)*u4 +
      v1*(u2-v2)*v3*(u4-v4) +
      v1*v2*(u3-v3)*(u4-v4)) := by
  have h := expand4 (u1-v1) (u2-v2) (u3-v3) (u4-v4) v1 v2 v3 v4
  rw [restore u1, restore u2, restore u3, restore u4] at h
  exact h

theorem interaction4 (e1 e2 e3 e4 : Mat2) :
    (1+e1)*(1+e2)*(1+e3)*(1+e4) - 1 =
      (e1 + e2 + e3 + e4) +
      (e1*e2*(1+e3)*(1+e4) +
      e1*e3*(1+e4) +
      e1*e4 +
      e2*e3*(1+e4) +
      e2*e4 +
      e3*e4) := by
  apply mMove
  wordsNF

theorem centered4 (e1 e2 e3 e4 : Mat2) (h : e1 + e2 + e3 + e4 = 0) :
    (1+e1)*(1+e2)*(1+e3)*(1+e4) - 1 =
      e1*e2*(1+e3)*(1+e4) +
      e1*e3*(1+e4) +
      e1*e4 +
      e2*e3*(1+e4) +
      e2*e4 +
      e3*e4 := by
  rw [interaction4, h, mPlus, mZero]

theorem mSubL (x y z : Mat2) : (x-y)*z = x*z-y*z := by
  symm; apply mMove; rw [← mDistR, restore]

theorem mSubR (x y z : Mat2) : x*(y-z) = x*y-x*z := by
  symm; apply mMove; rw [← mDist, restore]

theorem combine (a b c d : Mat2) : (a-b)+(c-d) = (a+c)-(b+d) := by
  symm; apply mMove
  rw [mAssoc, mLC (c-d), restore, ← mAssoc, restore]

theorem subtract (a b c d : Mat2) : (a-b)-(c-d) = (a+d)-(b+c) := by
  apply mMove
  rw [combine]
  symm; apply mBalance; wordsNF

theorem reverseSub (a b : Mat2) : -(a-b) = b-a := by
  have h (x y : Int) : -(x-y) = y-x := by
    rw [Int.sub_eq_add_neg, negSum, Int.neg_neg, plus, Int.sub_eq_add_neg]
  exact entries (h a.a b.a) (h a.b b.b) (h a.c b.c) (h a.d b.d)

def twice (x : Mat2) := x+x
def triple (x : Mat2) := twice x+x
def four (x : Mat2) := twice (twice x)
def six (x : Mat2) := twice (triple x)

-- Coefficients of h and h² multiplied by 2 and 8 respectively.
def strang1 (a b : Mat2) := a + twice b + a
def strang2 (a b : Mat2) :=
  a*a + four (b*b) + a*a + four (a*b) + twice (a*a) + four (b*a)

theorem strangLinear (a b : Mat2) : strang1 a b - twice (a+b) = 0 := by
  apply mMove
  rw [mPlus 0, mZero]
  unfold strang1 twice
  wordsNF

theorem strangQuadratic (a b : Mat2) : strang2 a b - four (matPow (a+b) 2) = 0 := by
  apply mMove
  rw [mPlus 0, mZero]
  change strang2 a b = four (1*(a+b)*(a+b))
  unfold strang2 four twice
  wordsNF

-- At scale 48 the pure cubes, the six (2,1,0) permutations and
-- the (1,1,1) term can be read off separately.
def strang48 (a b : Mat2) :=
  a*a*a + twice (four (b*b*b)) + a*a*a +
  six (a*a*b) + triple (a*a*a) + twice (six (a*b*b)) +
  twice (six (b*b*a)) + triple (a*a*a) + six (b*a*a) +
  twice (six (a*b*a))

def strang24 (a b : Mat2) :=
  four (a*a*a) + four (b*b*b) + triple (a*a*b) + triple (b*a*a) +
  six (a*b*b) + six (b*b*a) + six (a*b*a)


theorem twiceAdd (a b : Mat2) : twice (a+b) = twice a + twice b := by
  unfold twice; wordsNF

theorem fourAdd (a b : Mat2) : four (a+b) = four a + four b := by
  unfold four; rw [twiceAdd, twiceAdd]

theorem fourSplit (x : Mat2) : four x = triple x + x := by
  unfold four triple twice; wordsNF

theorem sixSplit (x : Mat2) : six x = four x + twice x := by
  unfold six four triple twice; wordsNF

theorem clearCubic (a b : Mat2) : strang48 a b = twice (strang24 a b) := by
  have pureA (x : Mat2) : twice (four x) = x+x+(triple x+triple x) := by
    rw [fourSplit, twiceAdd, mPlus]
    rfl
  unfold strang48 strang24
  change Same _ _
  simp only [twiceAdd, pureA (a*a*a), ← show six (a*a*b) = twice (triple (a*a*b)) from rfl,
    ← show six (b*a*a) = twice (triple (b*a*a)) from rfl, mAssoc, mPlus, mLC]
  rfl

theorem cubeWords (a b : Mat2) :
    matPow (a+b) 3 = a*a*a + b*b*b + a*a*b + b*a*a + a*b*b + b*b*a + a*b*a + b*a*b := by
  change 1*(a+b)*(a+b)*(a+b) = _
  wordsNF

set_option maxHeartbeats 900000 in
theorem strangCubic (a b : Mat2) :
    strang24 a b - four (matPow (a+b) 3) =
      -(comm a (comm a b) + twice (comm b (comm a b))) := by
  rw [cubeWords]
  unfold comm twice
  change Same _ _
  simp only [mSubR, mSubL, subtract, combine, reverseSub]
  unfold Same
  apply mBalance
  unfold strang24
  change Same _ _
  simp only [fourAdd, sixSplit, fourSplit (a*a*b), fourSplit (b*a*a),
    show four (b*a*b) = twice (twice (b*a*b)) from rfl, twice, ← mTimes, mAssoc, mPlus, mLC]
  rfl

theorem asymmetric (a b : Mat2) :
    (a*a + twice (a*b) + b*b) - matPow (a+b) 2 = comm a b := by
  change _ - (1*(a+b)*(a+b)) = _
  apply mBalance
  unfold twice
  wordsNF

theorem obstruction : comm ⟨0,1,0,0⟩ ⟨0,0,1,0⟩ ≠ 0 := by
  intro h
  have e : (1:Int) = 0 := congrArg Mat2.a h
  cases e

end MatrixProofs

/-! ## Frobenius powers and Rule 150 -/

-- In any commutative characteristic-two algebra, iterated squaring
-- distributes over the three summands. No cancellation of products is assumed.
structure BinaryAlgebra (α : Type) where
  add : α → α → α
  mul : α → α → α
  swap : ∀ x y, mul x y = mul y x
  dist : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  cancel : ∀ x y z, add (add x y) (add y z) = add x z

namespace BinaryAlgebra
variable {α : Type} (R : BinaryAlgebra α)

def frobenius : Nat → α → α
  | 0, x => x
  | m+1, x => let y := frobenius m x; R.mul y y

theorem squareSum (x y : α) :
    R.mul (R.add x y) (R.add x y) = R.add (R.mul x x) (R.mul y y) := by
  rw [R.dist, R.swap _ x, R.swap _ y, R.dist, R.dist, R.swap y x, R.cancel]

theorem dream (x y z : α) (m : Nat) :
    R.frobenius m (R.add (R.add x y) z) =
      R.add (R.add (R.frobenius m x) (R.frobenius m y)) (R.frobenius m z) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [frobenius, ih]
    exact (R.squareSum _ _).trans (congrArg (fun t => R.add t _) (R.squareSum _ _))

end BinaryAlgebra

def bits : BinaryAlgebra Bool where
  add := Bool.xor
  mul := Bool.and
  swap := by intro x y; cases x <;> cases y <;> rfl
  dist := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  cancel := by intro x y z; cases x <;> cases y <;> cases z <;> rfl

theorem binaryDream (x y z : Bool) (m : Nat) :
    bits.frobenius m (x ^^ y ^^ z) =
      (bits.frobenius m x ^^ bits.frobenius m y ^^ bits.frobenius m z) :=
  bits.dream x y z m

-- Shift the origin one cell per step so all offsets are nonnegative.
-- Periodic inputs specialize the identity to cycles of arbitrary size.
def rule (f : Nat → Bool) : Nat → Nat → Bool
  | 0, i => f i
  | t+1, i => rule f t i ^^ rule f t (i+1) ^^ rule f t (i+2)

theorem ruleAdd (f : Nat → Bool) (s t i : Nat) :
    rule f (s+t) i = rule (rule f s) t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih => rw [Nat.add_succ, rule, ih, ih, ih, rule]

theorem xorStencil (a b c d e : Bool) :
    ((a ^^ b ^^ c) ^^ (b ^^ c ^^ d) ^^ (c ^^ d ^^ e)) = (a ^^ c ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

theorem rulePower (m : Nat) (f : Nat → Bool) (i : Nat) :
    rule f (2^m) i = (f i ^^ f (i+2^m) ^^ f (i+2^m+2^m)) := by
  induction m generalizing f i with
  | zero => rfl
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_two, ruleAdd, ih, ih f, ih f, ih f]
    simp only [← Nat.add_assoc]
    exact xorStencil ..

-- Coefficients in cyclic order, starting at offset zero.
def addRows : List Int → List Int → List Int
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => (x+y)::addRows xs ys

def total : List Int → Int
  | [] => 0
  | x::xs => x + total xs

theorem totalAdd (xs ys : List Int) : total (addRows xs ys) = total xs + total ys := by
  induction xs generalizing ys with
  | nil => exact (az _).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact (Int.add_zero _).symm
    | cons y ys =>
      change x+y+total (addRows xs ys) = x+total xs+(y+total ys)
      rw [ih, assoc, lc y, assoc]

def left : List Int → List Int
  | [] => []
  | x::xs => xs ++ [x]

def right (xs : List Int) := (left xs.reverse).reverse
def step (xs : List Int) := addRows xs (addRows (left xs) (right xs))

theorem totalAppend (xs ys : List Int) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => exact (az _).symm
  | cons x xs ih =>
    change x+total (xs ++ ys) = x+total xs+total ys
    rw [ih, assoc]

theorem totalLeft (xs : List Int) : total (left xs) = total xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change total (xs ++ [x]) = x+total xs
    rw [totalAppend, plus]
    exact congrArg (· + total xs) (Int.add_zero x)

theorem totalReverse (xs : List Int) : total xs.reverse = total xs := by
  have h (a b : List Int) : total (List.reverseAux a b) = total a + total b := by
    induction a generalizing b with
    | nil => exact (az _).symm
    | cons x a ih =>
      change total (List.reverseAux a (x::b)) = x+total a+total b
      rw [ih, total, lc, assoc]
  exact (h xs []).trans (Int.add_zero _)

def walk (n : Nat) : Nat → List Int
  | 0 => 1 :: List.replicate (n-1) 0
  | k+1 => step (walk n k)

theorem walkSum (n k : Nat) : total (walk n k) = N (3^k) := by
  induction k with
  | zero =>
    have h (l : Nat) : total (List.replicate l 0) = 0 := by
      induction l with
      | zero => rfl
      | succ l ih => exact (az _).trans ih
    exact congrArg ((1:Int) + ·) (h (n-1))
  | succ k ih =>
    rw [walk, step, totalAdd, totalAdd, right, totalReverse, totalLeft, totalLeft,
      totalReverse, ih, Nat.pow_succ, Nat.mul_comm, Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
    exact congrArg N (Nat.add_assoc ..).symm

def parity (xs : List Int) := xs.map fun x => x.natAbs % 2 == 1
def support (n k : Nat) := (List.range n).map fun i => i == 0 || i == k || i == n-k
def weight (xs : List Bool) := (xs.filter id).length
def collapse (n k : Nat) : Prop :=
  parity (walk n k) = support n k ∧ weight (parity (walk n k)) = 3

set_option maxRecDepth 4096 in
theorem rule33 : collapse 33 1 ∧ collapse 33 2 ∧ collapse 33 4 ∧
    collapse 33 8 ∧ collapse 33 16 :=
  ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩⟩

set_option maxRecDepth 4096 in
theorem rule35 : collapse 35 1 ∧ collapse 35 2 ∧ collapse 35 4 ∧
    collapse 35 8 ∧ collapse 35 16 :=
  ⟨⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩⟩

theorem separation (n : Nat) :
    total (walk n 16) = 43046721 ∧ 3^16 / 3 = (3^15 : Nat) ∧ (3:Nat)^15 = 14348907 :=
  ⟨walkSum n 16, rfl, rfl⟩

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*factorial k

def trinomial (a b c : Nat) :=
  factorial (a+b+c) / (factorial a * factorial b * factorial c)

def vertex (a b c : Nat) : Prop :=
  (a = 16 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 16 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 16)

instance (a b c : Nat) : Decidable (vertex a b c) := by unfold vertex; infer_instance

def testTri (a b c : Nat) := decide (a+b+c = 16 → (trinomial a b c % 2 = 1 ↔ vertex a b c))

def through (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | n+1 => f (n+1) && through f n

theorem extractTest (f : Nat → Bool) (n : Nat) (h : through f n = true)
    (i : Nat) (hi : i ≤ n) : f i = true := by
  have split (p q : Bool) (e : (p && q) = true) : p = true ∧ q = true := by
    cases p <;> cases q <;> cases e; exact ⟨rfl,rfl⟩
  induction hi with
  | refl =>
    cases i with
    | zero => exact h
    | succ i => exact (split (f (i+1)) (through f i) h).1
  | @step j _ ih => exact ih (split (f (j+1)) (through f j) h).2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem triTable : through (fun a => through (fun b => through (testTri a b) 16) 16) 16 = true :=
  rfl

theorem trinomialParity (a b c : Nat) (h : a+b+c = 16) :
    trinomial a b c % 2 = 1 ↔ vertex a b c := by
  have ab : a+b ≤ 16 := h ▸ Nat.le_add_right (a+b) c
  have t := extractTest _ _ triTable a (Nat.le_trans (Nat.le_add_right ..) ab)
  have u := extractTest _ _ t b (Nat.le_trans (Nat.le_add_left ..) ab)
  have v := extractTest _ _ u c (h ▸ Nat.le_add_left ..)
  exact of_decide_eq_true v h

end Battani
