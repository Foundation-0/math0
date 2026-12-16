import Init
namespace Lift

theorem nm (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c, Nat.mul_comm c]

theorem na (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c h => rw [Nat.mul_succ, h, Nat.mul_succ b, Nat.mul_add]

theorem swap4 (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b, Nat.add_assoc]

abbrev Z := Int.ofNat
abbrev D := Int.subNatNat

theorem shift (a b : Nat) : D (a+1) (b+1) = D a b := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem offset (a b c : Nat) : D (a+c) (b+c) = D a b := by
  induction c with
  | zero => rfl
  | succ c h => exact (shift _ _).trans h

theorem pos (a : Nat) : D a 0 = Z a := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem neg (a : Nat) : D 0 a = Int.negOfNat a := by cases a <;> rfl

theorem addD (a b c d : Nat) : D a b + D c d = D (a+c) (b+d) := by
  induction a generalizing b with
  | succ a h =>
    cases b with
    | succ b => rw [shift, h, Nat.succ_add, Nat.succ_add b, shift]
    | zero =>
      clear h
      induction c generalizing d with
      | succ c h =>
        cases d with
        | succ d => rw [shift, h, ← shift (a+1+c) (0+d), Nat.zero_add, Nat.zero_add]; rfl
        | zero => rw [pos, pos, pos]; rfl
      | zero => cases d with
        | zero => rw [pos, pos]; rfl
        | succ d => rw [pos, neg, Nat.zero_add]; rfl
  | zero =>
    induction c generalizing d with
    | succ c h =>
      cases d with
      | succ d => rw [shift, h, Nat.zero_add, Nat.zero_add]; exact (shift _ _).symm
      | zero =>
        rw [Nat.zero_add, neg, pos]
        cases b with
        | zero => rw [pos]; exact congrArg Z (Nat.zero_add _)
        | succ b => rfl
    | zero =>
      rw [neg, neg, neg]
      cases b <;> cases d <;> first | exact congrArg Int.negSucc (Nat.zero_add _).symm | rfl | exact congrArg Int.negSucc (Nat.add_comm _ _) | exact congrArg Int.negSucc (Nat.succ_add _ _).symm

theorem mulD (a b c d : Nat) : D a b * D c d = D (a*c+b*d) (a*d+b*c) := by
  induction a generalizing b with
  | succ a h =>
    cases b with
    | succ b =>
      rw [shift, h, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul,
        swap4, swap4 (a*d), Nat.add_comm d c, offset]
    | zero =>
      rw [pos, Nat.zero_mul, Nat.zero_mul]
      clear h
      induction c generalizing d with
      | succ c h =>
        cases d with
        | succ d => rw [shift, h, Nat.mul_succ, Nat.mul_succ]; exact (offset _ _ (a+1)).symm
        | zero => rw [pos, Nat.mul_zero, pos]; rfl
      | zero => rw [neg, Nat.mul_zero, neg]; cases d <;> rfl
  | zero =>
    rw [neg, Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
    induction c generalizing d with
    | succ c h =>
      cases d with
      | succ d => rw [shift, h, Nat.mul_succ, Nat.mul_succ, offset]
      | zero => rw [pos, Nat.mul_zero, neg]; cases b <;> first | rfl | rw [Nat.zero_mul]; exact congrArg Z (Nat.zero_mul _)
    | zero =>
      rw [neg, Nat.mul_zero, pos]
      cases b <;> cases d <;> first | rfl | rw [Nat.zero_mul]; exact congrArg Int.negOfNat (Nat.zero_mul _)

theorem diff (x : Int) : ∃ a b, x = D a b := by
  cases x with
  | ofNat a => exact ⟨a,0,(pos a).symm⟩
  | negSucc b => exact ⟨0,b+1,rfl⟩

theorem ac (x y : Int) : x+y=y+x := by
  obtain ⟨a,b,rfl⟩ := diff x
  obtain ⟨c,d,rfl⟩ := diff y
  rw [addD, addD, Nat.add_comm a, Nat.add_comm b]

theorem mc (x y : Int) : x*y=y*x := by
  obtain ⟨a,b,rfl⟩ := diff x
  obtain ⟨c,d,rfl⟩ := diff y
  rw [mulD, mulD, Nat.mul_comm a, Nat.mul_comm b, Nat.mul_comm a, Nat.mul_comm b,
    Nat.add_comm (d*a)]

theorem aa (x y z : Int) : x+y+z=x+(y+z) := by
  obtain ⟨a,b,rfl⟩ := diff x
  obtain ⟨c,d,rfl⟩ := diff y
  obtain ⟨e,f,rfl⟩ := diff z
  rw [addD, addD, addD, addD, Nat.add_assoc, Nat.add_assoc b]

theorem ma (x y z : Int) : x*y*z=x*(y*z) := by
  obtain ⟨a,b,rfl⟩ := diff x
  obtain ⟨c,d,rfl⟩ := diff y
  obtain ⟨e,f,rfl⟩ := diff z
  rw [mulD, mulD, mulD, mulD, nm, nm, nm, nm,
    Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  repeat rw [na]
  rw [swap4, swap4 (a*(c*f)), Nat.add_comm (b*(d*e)), Nat.add_comm (b*(d*f))]

theorem dist (x y z : Int) : x*(y+z)=x*y+x*z := by
  obtain ⟨a,b,rfl⟩ := diff x
  obtain ⟨c,d,rfl⟩ := diff y
  obtain ⟨e,f,rfl⟩ := diff z
  rw [addD, mulD, mulD, mulD, addD, Nat.mul_add, Nat.mul_add, Nat.mul_add,
    Nat.mul_add, swap4, swap4 (a*d)]

theorem rd (x y z : Int) : (x+y)*z=x*z+y*z := by rw [mc, dist, mc z, mc z]
theorem az (x : Int) : x+0=x := by cases x <;> rfl
theorem za (x : Int) : 0+x=x := (ac _ _).trans (az x)
theorem mz (x : Int) : x*0=0 := by cases x <;> rfl
theorem zm (x : Int) : 0*x=0 := (mc _ _).trans (mz x)
theorem mo (x : Int) : x*1=x := by
  cases x with
  | ofNat a => exact congrArg Z (Nat.zero_add a)
  | negSucc a => exact congrArg Int.negOfNat (Nat.zero_add (a+1))
theorem om (x : Int) : 1*x=x := (mc _ _).trans (mo x)
theorem ml (x y z : Int) : x*(y*z)=y*(x*z) := by rw [← ma, mc x, ma]
theorem al (x y z : Int) : x+(y+z)=y+(x+z) := by rw [← aa, ac x, aa]
theorem four (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by rw [ma, ml b, ma]
theorem plus4 (a b c d : Int) : a+b+(c+d)=a+c+(b+d) := by rw [aa, al b, aa]

theorem opp (x : Int) : x+(-1)*x=0 := by rw [← om x, ← ma, mo, ← rd]; exact zm _

def pow (x : Int) : Nat → Int
  | 0 => 1
  | k+1 => x * pow x k

theorem powStep (x : Int) (k : Nat) : pow x (k+1)=x*pow x k := rfl
theorem powZero (x : Int) : pow x 0=1 := rfl
theorem powAdd (x : Int) (i j : Nat) : pow x (i+j)=pow x i*pow x j := by
  induction j with
  | zero => exact (mo _).symm
  | succ j h => rw [Nat.add_succ, powStep, h, powStep x j, ml]

theorem powMul (x y : Int) (k : Nat) : pow (x*y) k=pow x k*pow y k := by
  induction k with
  | zero => rfl
  | succ k h => rw [powStep, h, four]; rfl

theorem parity (m : Nat) : pow (-1) (m+m+1) = -1 := by
  induction m with
  | zero => rfl
  | succ m h =>
    rw [Nat.succ_add, Nat.add_succ m m, powStep, powStep, h]; rfl

theorem evenPow (m : Nat) : pow (-1) (m+m) = 1 := by
  induction m with
  | zero => rfl
  | succ m h => rw [Nat.succ_add, Nat.add_succ, powStep, powStep, h]; rfl

theorem selfOpp (x : Int) (h : x+x=0) : x=0 := by
  cases x with
  | ofNat a =>
    cases a with
    | zero => rfl
    | succ a => change Z ((a+1+a)+1) = Z 0 at h; cases h
  | negSucc a => change Int.negSucc _ = Z 0 at h; cases h

theorem cancelAdd (x y z : Int) (h : x+y=x+z) : y=z := by
  have t := congrArg (fun w => (-1)*x+w) h
  change (-1)*x+(x+y)=(-1)*x+(x+z) at t
  rw [← aa, ← aa, ac _ x, opp, za, za] at t
  exact t

theorem castStep (n : Nat) : Z (n+1)=Z n+1 := rfl

def fac : Nat → Int
  | 0 => 1
  | k+1 => Z (k+1)*fac k

theorem facStep (k : Nat) : fac (k+1)=Z (k+1)*fac k := rfl
