
theorem subNatNat_succ_succ (m n:Nat) : Int.subNatNat (m+1) (n+1) = Int.subNatNat m n := by
  rw [Nat.add_one m, Nat.add_one n]
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ n m, Nat.succ_sub_succ m n]

theorem subNatNat_zero_right (x:Nat) : Int.subNatNat x 0 = (x:Int) := by
  unfold Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]
  rfl

theorem subNatNat_zero_succ (n:Nat) : Int.subNatNat 0 (n+1) = Int.negSucc n := by
  unfold Int.subNatNat
  rw [Nat.sub_zero]

theorem subNatNat_add_nat : ∀ (m n k : Nat), Int.subNatNat (m+n) k = (m:Int) + Int.subNatNat n k := by
  intro m n
  induction n with
  | zero =>
      intro k
      cases k with
      | zero =>
          rw [Nat.add_zero, subNatNat_zero_right, subNatNat_zero_right]
          change (m:Int) = Int.ofNat (m+0)
          rw [Nat.add_zero]
          rfl
      | succ k =>
          rw [Nat.add_zero, subNatNat_zero_succ]
          rfl
  | succ n ih =>
      intro k
      cases k with
      | zero =>
          rw [subNatNat_zero_right, subNatNat_zero_right]
          rfl
      | succ k =>
          rw [Nat.add_succ]
          rw [Nat.add_one n, Nat.add_one k, subNatNat_succ_succ, subNatNat_succ_succ]
          exact ih k

theorem nat_add_two_right (n k : Nat) : (n+1)+(k+1) = (n+k+1)+1 := by
  rw [Nat.add_one n, Nat.succ_add, ← Nat.add_assoc, Nat.add_one]

theorem subNatNat_add_negSucc2 : ∀ (m n k : Nat), Int.subNatNat m n + Int.negSucc k = Int.subNatNat m (n+(k+1)) := by
  intro m n
  induction n generalizing m with
  | zero =>
      intro k
      rw [Nat.zero_add, subNatNat_zero_right]
      rfl
  | succ n ih =>
      intro k
      cases m with
      | zero =>
          rw [subNatNat_zero_succ]
          rw [nat_add_two_right, subNatNat_zero_succ]
          change Int.negSucc ((n+k).succ) = Int.negSucc (n+k+1)
          rw [Nat.add_one]
      | succ m =>
          rw [Nat.add_one m, Nat.add_one n, subNatNat_succ_succ]
          rw [nat_add_two_right]
          rw [Nat.add_one (n+k+1)]
          rw [subNatNat_succ_succ]
          exact ih m k

theorem int_add_comm2 : ∀ a b : Int, a+b=b+a := by
  intro a b
  cases a <;> cases b
  case ofNat.ofNat m n =>
    change Int.ofNat (m+n) = Int.ofNat (n+m)
    rw [Nat.add_comm]
  case ofNat.negSucc m n => rfl
  case negSucc.ofNat m n => rfl
  case negSucc.negSucc m n =>
    change Int.negSucc ((m+n).succ) = Int.negSucc ((n+m).succ)
    rw [Nat.add_comm]

theorem subNatNat_add_subNatNat : ∀ (a b c d : Nat),
    Int.subNatNat a b + Int.subNatNat c d = Int.subNatNat (a+c) (b+d) := by
  intro a b
  induction b generalizing a with
  | zero =>
      intro c d
      rw [subNatNat_zero_right, Nat.zero_add]
      exact (subNatNat_add_nat a c d).symm
  | succ b ih =>
      intro c d
      cases a with
      | zero =>
          rw [subNatNat_zero_succ, Nat.zero_add, int_add_comm2]
          rw [subNatNat_add_negSucc2]
          rw [Nat.add_comm (b+1) d]
      | succ a =>
          rw [Nat.add_one a, Nat.add_one b, subNatNat_succ_succ]
          rw [Nat.succ_add, Nat.succ_add]
          rw [subNatNat_succ_succ]
          exact ih a c d

def ipos : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def inegpart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n+1

theorem int_eq_subNatNat (a:Int) : a = Int.subNatNat (ipos a) (inegpart a) := by
  cases a
  case ofNat n =>
    change Int.ofNat n = Int.subNatNat n 0
    rw [subNatNat_zero_right]
    rfl
  case negSucc n =>
    change Int.negSucc n = Int.subNatNat 0 (n+1)
    rw [subNatNat_zero_succ]



theorem int_add_assoc2 (a b c : Int) : a+b+c = a+(b+c) := by
  rw [int_eq_subNatNat a, int_eq_subNatNat b, int_eq_subNatNat c]
  rw [subNatNat_add_subNatNat, subNatNat_add_subNatNat, subNatNat_add_subNatNat, subNatNat_add_subNatNat]
  rw [Nat.add_assoc, Nat.add_assoc]

theorem subNatNat_add_add2 : ∀ (a b c : Nat), Int.subNatNat (a+c) (b+c) = Int.subNatNat a b := by
  intro a b c
  induction c with
  | zero => rfl
  | succ c ih =>
      rw [Nat.add_succ, Nat.add_succ, subNatNat_succ_succ]
      exact ih

theorem negOfNat_eq_subNatNat_zero2 (n:Nat) : Int.negOfNat n = Int.subNatNat 0 n := by
  cases n <;> rfl

theorem ofNat_mul_subNatNat2 : ∀ (m n k : Nat), (m:Int) * Int.subNatNat n k = Int.subNatNat (m*n) (m*k) := by
  intro m n
  induction n with
  | zero =>
      intro k
      cases k with
      | zero => rfl
      | succ k =>
          rw [subNatNat_zero_succ, Nat.mul_zero]
          exact negOfNat_eq_subNatNat_zero2 (m*(k+1))
  | succ n ih =>
      intro k
      cases k with
      | zero =>
          rw [subNatNat_zero_right, Nat.mul_zero, subNatNat_zero_right]
          rfl
      | succ k =>
          rw [Nat.add_one n, Nat.add_one k, subNatNat_succ_succ]
          rw [Nat.mul_succ, Nat.mul_succ, subNatNat_add_add2]
          exact ih k

theorem negSucc_mul_subNatNat2 : ∀ (m n k : Nat), Int.negSucc m * Int.subNatNat n k = Int.subNatNat ((m+1)*k) ((m+1)*n) := by
  intro m n
  induction n with
  | zero =>
      intro k
      cases k with
      | zero => rfl
      | succ k =>
          rw [subNatNat_zero_succ, Nat.mul_zero, subNatNat_zero_right]
          rfl
  | succ n ih =>
      intro k
      cases k with
      | zero =>
          rw [subNatNat_zero_right, Nat.mul_zero]
          exact negOfNat_eq_subNatNat_zero2 ((m+1)*(n+1))
      | succ k =>
          rw [Nat.add_one n, Nat.add_one k, subNatNat_succ_succ]
          rw [Nat.mul_succ, Nat.mul_succ, subNatNat_add_add2]
          exact ih k

theorem nat_succ_mul2 (a b : Nat) : (a+1)*b = a*b+b := by
  rw [Nat.add_one, Nat.succ_mul]

theorem subNatNat_mul_subNatNat : ∀ (a b c d : Nat),
    Int.subNatNat a b * Int.subNatNat c d =
      Int.subNatNat (a*c+b*d) (a*d+b*c) := by
  intro a b
  induction b generalizing a with
  | zero =>
      intro c d
      rw [subNatNat_zero_right, ofNat_mul_subNatNat2]
      rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  | succ b ih =>
      intro c d
      cases a with
      | zero =>
          rw [subNatNat_zero_succ, negSucc_mul_subNatNat2]
          rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
      | succ a =>
          rw [Nat.add_one a, Nat.add_one b, subNatNat_succ_succ]
          rw [nat_succ_mul2, nat_succ_mul2, Nat.add_add_add_comm (a*c) c (b*d) d]
          rw [nat_succ_mul2, nat_succ_mul2, Nat.add_add_add_comm (a*d) d (b*c) c]
          rw [Nat.add_comm d c, subNatNat_add_add2]
          exact ih a c d


theorem int_mul_comm2 : ∀ a b : Int, a*b=b*a := by
  intro a b
  cases a <;> cases b
  case ofNat.ofNat m n =>
    change Int.ofNat (m*n) = Int.ofNat (n*m)
    rw [Nat.mul_comm]
  case ofNat.negSucc m n =>
    change Int.negOfNat (m*(n+1)) = Int.negOfNat ((n+1)*m)
    rw [Nat.mul_comm]
  case negSucc.ofNat m n =>
    change Int.negOfNat ((m+1)*n) = Int.negOfNat (n*(m+1))
    rw [Nat.mul_comm]
  case negSucc.negSucc m n =>
    change Int.ofNat ((m+1)*(n+1)) = Int.ofNat ((n+1)*(m+1))
    rw [Nat.mul_comm]

theorem subNatNat_self2 (n:Nat) : Int.subNatNat n n = 0 := by
  unfold Int.subNatNat
  rw [Nat.sub_self]
  rfl

theorem int_neg_eq_subNatNat (a:Int) : -a = Int.subNatNat (inegpart a) (ipos a) := by
  cases a
  case ofNat n =>
    change Int.negOfNat n = Int.subNatNat 0 n
    exact negOfNat_eq_subNatNat_zero2 n
  case negSucc n =>
    change Int.ofNat (n+1) = Int.subNatNat (n+1) 0
    rw [subNatNat_zero_right]
    rfl

theorem int_neg_add_cancel2 (a:Int) : -a + a = 0 := by
  cases a
  case ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change Int.subNatNat (n+1) (n+1) = 0
      exact subNatNat_self2 (n+1)
  case negSucc n =>
    change Int.subNatNat (n+1) (n+1) = 0
    exact subNatNat_self2 (n+1)

theorem int_add_left_neg2 (a:Int) : -a + a = 0 := int_neg_add_cancel2 a
theorem int_add_right_neg2 (a:Int) : a + -a = 0 := by
  rw [int_add_comm2]
  exact int_neg_add_cancel2 a

theorem ofNat_mul_add_int (m:Nat) (b c:Int) :
    (m:Int) * (b+c) = (m:Int)*b + (m:Int)*c := by
  rw [int_eq_subNatNat b, int_eq_subNatNat c, subNatNat_add_subNatNat]
  rw [ofNat_mul_subNatNat2, ofNat_mul_subNatNat2, ofNat_mul_subNatNat2]
  rw [subNatNat_add_subNatNat]
  rw [Nat.mul_add, Nat.mul_add]

theorem negSucc_mul_add_int (m:Nat) (b c:Int) :
    Int.negSucc m * (b+c) = Int.negSucc m*b + Int.negSucc m*c := by
  rw [int_eq_subNatNat b, int_eq_subNatNat c, subNatNat_add_subNatNat]
  rw [negSucc_mul_subNatNat2, negSucc_mul_subNatNat2, negSucc_mul_subNatNat2]
  rw [subNatNat_add_subNatNat]
  rw [Nat.mul_add, Nat.mul_add]

theorem int_mul_add2 (a b c : Int) : a*(b+c) = a*b+a*c := by
  cases a
  case ofNat m => exact ofNat_mul_add_int m b c
  case negSucc m => exact negSucc_mul_add_int m b c

theorem int_add_mul2 (a b c : Int) : (a+b)*c = a*c+b*c := by
  rw [int_mul_comm2 (a+b) c, int_mul_add2, int_mul_comm2 c a, int_mul_comm2 c b]


-- Multiplication associativity, through the sign-aware `negOfNat` normal forms.
theorem negOfNat_mul_ofNat2 (m n : Nat) : Int.negOfNat m * Int.ofNat n = Int.negOfNat (m*n) := by
  cases m with
  | zero =>
      rw [Nat.zero_mul, show Int.negOfNat 0 = (0:Int) from rfl]
      change Int.ofNat (0*n) = Int.ofNat 0
      rw [Nat.zero_mul]
  | succ m => rfl

theorem ofNat_mul_negOfNat2 (m n : Nat) : Int.ofNat m * Int.negOfNat n = Int.negOfNat (m*n) := by
  cases n <;> rfl

theorem negOfNat_mul_negOfNat2 (m n : Nat) : Int.negOfNat m * Int.negOfNat n = Int.ofNat (m*n) := by
  cases m with
  | zero =>
      rw [Nat.zero_mul]
      cases n with
      | zero => rfl
      | succ n =>
          rw [show Int.negOfNat 0 = (0:Int) from rfl, show Int.negOfNat (n+1) = Int.negSucc n from rfl]
          change Int.negOfNat (0*(n+1)) = Int.ofNat 0
          rw [Nat.zero_mul]
          rfl
  | succ m =>
      cases n with
      | zero =>
          rw [Nat.mul_zero]
          rfl
      | succ n => rfl

theorem nat_add_mul2 (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc2 (a b c : Nat) : a*b*c = a*(b*c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih =>
      rw [Nat.succ_mul, nat_add_mul2, ih, Nat.succ_mul]

theorem negSucc_eq_negOfNat2 (n : Nat) : Int.negSucc n = Int.negOfNat (n+1) := rfl
theorem ofNat_mul_negSucc2 (m n : Nat) : Int.ofNat m * Int.negSucc n = Int.negOfNat (m*(n+1)) := rfl
theorem negSucc_mul_ofNat2 (m n : Nat) : Int.negSucc m * Int.ofNat n = Int.negOfNat ((m+1)*n) := rfl
theorem negSucc_mul_negSucc2 (m n : Nat) : Int.negSucc m * Int.negSucc n = Int.ofNat ((m+1)*(n+1)) := rfl
theorem ofNat_mul_ofNat2 (m n : Nat) : Int.ofNat m * Int.ofNat n = Int.ofNat (m*n) := rfl

theorem int_mul_assoc2 : ∀ a b c : Int, a*b*c = a*(b*c) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> (
    repeat rw [negSucc_eq_negOfNat2]
    repeat rw [ofNat_mul_negOfNat2]
    repeat rw [negOfNat_mul_ofNat2]
    repeat rw [negOfNat_mul_negOfNat2]
    repeat rw [ofNat_mul_ofNat2]
    repeat rw [ofNat_mul_negOfNat2]
    repeat rw [negOfNat_mul_ofNat2]
    repeat rw [negOfNat_mul_negOfNat2]
  )
  all_goals rw [nat_mul_assoc2]

-- Elementary ring identities used by the reflective polynomial normalization proofs.
theorem int_zero_add2 (a : Int) : 0 + a = a := by
  cases a
  case ofNat n =>
    change Int.ofNat (0+n) = Int.ofNat n
    rw [Nat.zero_add]
  case negSucc n => rfl

theorem int_zero_mul2 (a : Int) : 0 * a = 0 := by
  rw [int_mul_comm2]
  cases a <;> rfl

theorem int_mul_zero2 (a : Int) : a * 0 = 0 := by
  cases a <;> rfl

theorem int_one_mul2 (a : Int) : 1 * a = a := by
  cases a
  case ofNat n =>
    change Int.ofNat (1*n) = Int.ofNat n
    rw [Nat.one_mul]
  case negSucc n =>
    change Int.negSucc (1*(n+1)-1) = Int.negSucc n
    rw [Nat.one_mul]
    rfl

theorem int_mul_one2 (a : Int) : a * 1 = a := by
  rw [int_mul_comm2]
  exact int_one_mul2 a

theorem int_add_left_comm2 (a b c : Int) : a+(b+c) = b+(a+c) := by
  rw [← int_add_assoc2, int_add_comm2 a b, int_add_assoc2]

theorem int_add_right_comm2 (a b c : Int) : a+b+c = a+c+b := by
  rw [int_add_assoc2, int_add_comm2 b c, ← int_add_assoc2]

theorem int_mul_left_comm2 (a b c : Int) : a*(b*c) = b*(a*c) := by
  rw [← int_mul_assoc2, int_mul_comm2 a b, int_mul_assoc2]

theorem int_mul_right_comm2 (a b c : Int) : a*b*c = a*c*b := by
  rw [int_mul_assoc2, int_mul_comm2 b c, ← int_mul_assoc2]

theorem int_neg_mul2 (a b : Int) : (-a)*b = -(a*b) := by
  have h : (-a)*b + a*b = 0 := by
    rw [← int_add_mul2, int_neg_add_cancel2, int_zero_mul2]
  have h2 : (-a)*b + a*b + -(a*b) = 0 + -(a*b) := congrArg (fun x => x + -(a*b)) h
  rw [int_add_assoc2, int_add_right_neg2, Int.add_zero, int_zero_add2] at h2
  exact h2

theorem int_mul_neg2 (a b : Int) : a*(-b) = -(a*b) := by
  rw [int_mul_comm2 a (-b), int_mul_comm2 a b]
  exact int_neg_mul2 b a

theorem int_neg_add2 (a b : Int) : -(a+b) = -a + -b := by
  have h : (-a + -b) + (a+b) = 0 := by
    rw [int_add_assoc2, int_add_left_comm2, ← int_add_assoc2 (-a) a b, int_neg_add_cancel2, int_zero_add2, int_neg_add_cancel2]
  have h2 : (-a + -b) + (a+b) + -(a+b) = 0 + -(a+b) := congrArg (fun x => x + -(a+b)) h
  rw [int_add_assoc2, int_add_right_neg2, Int.add_zero, int_zero_add2] at h2
  exact h2.symm

theorem int_neg_neg2 (a : Int) : -(-a) = a := by
  cases a
  case ofNat n =>
    cases n <;> rfl
  case negSucc n => rfl

/-! Reflective commutative-ring arithmetic over `Int`. -/

inductive Mon where
  | nil : Mon
  | cons : Nat → Mon → Mon
deriving DecidableEq

def evalMon (env : Nat → Int) : Mon → Int
  | .nil => 1
  | .cons x xs => env x * evalMon env xs

def monInsert (x : Nat) : Mon → Mon
  | .nil => .cons x .nil
  | .cons y ys =>
      match Nat.ble x y with
      | true => .cons x (.cons y ys)
      | false => .cons y (monInsert x ys)

theorem evalMon_insert (env : Nat → Int) (x : Nat) (m : Mon) :
    evalMon env (monInsert x m) = env x * evalMon env m := by
  induction m with
  | nil => rfl
  | cons y ys ih =>
      unfold monInsert
      cases h : Nat.ble x y
      case false =>
        change env y * evalMon env (monInsert x ys) = env x * (env y * evalMon env ys)
        rw [ih]
        exact (int_mul_left_comm2 (env x) (env y) (evalMon env ys)).symm
      case true => rfl

def monMul : Mon → Mon → Mon
  | .nil, n => n
  | .cons x xs, n => monInsert x (monMul xs n)

theorem evalMon_mul (env : Nat → Int) (m n : Mon) :
    evalMon env (monMul m n) = evalMon env m * evalMon env n := by
  induction m with
  | nil => exact (int_one_mul2 (evalMon env n)).symm
  | cons x xs ih =>
      unfold monMul
      rw [evalMon_insert, ih]
      change env x * (evalMon env xs * evalMon env n) = (env x * evalMon env xs) * evalMon env n
      exact (int_mul_assoc2 (env x) (evalMon env xs) (evalMon env n)).symm

def monLt : Mon → Mon → Bool
  | .nil, .nil => false
  | .nil, .cons _ _ => true
  | .cons _ _, .nil => false
  | .cons x xs, .cons y ys =>
      match Nat.blt x y with
      | true => true
      | false =>
          match Nat.beq x y with
          | true => monLt xs ys
          | false => false

inductive Poly where
  | nil : Poly
  | cons : Int → Mon → Poly → Poly

def evalPoly (env : Nat → Int) : Poly → Int
  | .nil => 0
  | .cons k m p => k * evalMon env m + evalPoly env p

def polyInsert (k : Int) (m : Mon) : Poly → Poly
  | .nil =>
      if k = 0 then .nil else .cons k m .nil
  | .cons k₂ m₂ p =>
      if k = 0 then .cons k₂ m₂ p
      else
        if m = m₂ then
          if k + k₂ = 0 then p
          else .cons (k+k₂) m₂ p
        else
          match monLt m m₂ with
          | true => .cons k m (.cons k₂ m₂ p)
          | false => .cons k₂ m₂ (polyInsert k m p)

theorem evalPoly_insert (env : Nat → Int) (k : Int) (m : Mon) (p : Poly) :
    evalPoly env (polyInsert k m p) = k * evalMon env m + evalPoly env p := by
  induction p with
  | nil =>
      unfold polyInsert
      by_cases hk : k = 0
      · rw [ite_eq_left hk]
        unfold evalPoly
        rw [hk, int_zero_mul2]
        rfl
      · rw [ite_eq_right hk]
        rfl
  | cons k₂ m₂ q ih =>
      unfold polyInsert
      by_cases hk : k = 0
      · rw [ite_eq_left hk]
        change evalPoly env (.cons k₂ m₂ q) = k * evalMon env m + evalPoly env (.cons k₂ m₂ q)
        rw [hk, int_zero_mul2, int_zero_add2]
      · rw [ite_eq_right hk]
        by_cases hm : m = m₂
        · rw [ite_eq_left hm]
          subst m₂
          by_cases hz : k + k₂ = 0
          · rw [ite_eq_left hz]
            have hz2 : (k+k₂) * evalMon env m = 0 := by
              rw [hz, int_zero_mul2]
            rw [int_add_mul2] at hz2
            symm
            change k * evalMon env m + (k₂ * evalMon env m + evalPoly env q) = evalPoly env q
            rw [← int_add_assoc2, hz2, int_zero_add2]
          · rw [ite_eq_right hz]
            change (k+k₂) * evalMon env m + evalPoly env q = k * evalMon env m + (k₂ * evalMon env m + evalPoly env q)
            rw [int_add_mul2]
            exact int_add_assoc2 (k * evalMon env m) (k₂ * evalMon env m) (evalPoly env q)
        · rw [ite_eq_right hm]
          cases hlt : monLt m m₂
          case false =>
            change k₂ * evalMon env m₂ + evalPoly env (polyInsert k m q) = k * evalMon env m + (k₂ * evalMon env m₂ + evalPoly env q)
            rw [ih]
            exact int_add_left_comm2 (k₂ * evalMon env m₂) (k * evalMon env m) (evalPoly env q)
          case true =>
            rfl

/-- Addition of sorted polynomials, inserting each term of the first input. -/
def polyAdd : Poly → Poly → Poly
  | .nil, q => q
  | .cons k m p, q => polyInsert k m (polyAdd p q)

theorem evalPoly_add (env : Nat → Int) (p q : Poly) :
    evalPoly env (polyAdd p q) = evalPoly env p + evalPoly env q := by
  induction p generalizing q with
  | nil =>
      change evalPoly env q = 0 + evalPoly env q
      rw [int_zero_add2]
  | cons k m p ih =>
      unfold polyAdd
      rw [evalPoly_insert, ih]
      change k * evalMon env m + (evalPoly env p + evalPoly env q) =
        (k * evalMon env m + evalPoly env p) + evalPoly env q
      exact (int_add_assoc2 (k * evalMon env m) (evalPoly env p) (evalPoly env q)).symm

/-- Four-factor commutativity rearrangement used in monomial multiplication soundness. -/
theorem int_mul_mul_swap2 (a b x y : Int) : (a*b)*(x*y) = (a*x)*(b*y) := by
  calc
    (a*b)*(x*y) = a*(b*(x*y)) := int_mul_assoc2 a b (x*y)
    _ = a*((b*x)*y) := congrArg (fun z => a*z) (int_mul_assoc2 b x y).symm
    _ = a*((x*b)*y) := congrArg (fun z => a*z) (congrArg (fun w => w*y) (int_mul_comm2 b x))
    _ = a*(x*(b*y)) := congrArg (fun z => a*z) (int_mul_assoc2 x b y)
    _ = (a*x)*(b*y) := (int_mul_assoc2 a x (b*y)).symm

/-- Multiply every term of a polynomial by one monomial term. -/
def termMul (k : Int) (m : Mon) : Poly → Poly
  | .nil => .nil
  | .cons l n p => polyInsert (k*l) (monMul m n) (termMul k m p)

theorem evalPoly_termMul (env : Nat → Int) (k : Int) (m : Mon) (p : Poly) :
    evalPoly env (termMul k m p) = k * evalMon env m * evalPoly env p := by
  induction p with
  | nil =>
      change (0:Int) = k * evalMon env m * 0
      rw [int_mul_zero2]
  | cons l n q ih =>
      unfold termMul
      change evalPoly env (polyInsert (k*l) (monMul m n) (termMul k m q)) =
        k * evalMon env m * (l * evalMon env n + evalPoly env q)
      rw [evalPoly_insert, evalMon_mul, ih, int_mul_add2]
      congr 1
      exact int_mul_mul_swap2 k l (evalMon env m) (evalMon env n)

/-- Multiplication of sorted polynomials. -/
def polyMul : Poly → Poly → Poly
  | .nil, _ => .nil
  | .cons k m p, q => polyAdd (termMul k m q) (polyMul p q)

theorem evalPoly_mul (env : Nat → Int) (p q : Poly) :
    evalPoly env (polyMul p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil =>
      change (0:Int) = 0 * evalPoly env q
      rw [int_zero_mul2]
  | cons k m r ih =>
      unfold polyMul
      rw [evalPoly_add, evalPoly_termMul, ih]
      change k * evalMon env m * evalPoly env q + evalPoly env r * evalPoly env q =
        (k * evalMon env m + evalPoly env r) * evalPoly env q
      exact (int_add_mul2 (k * evalMon env m) (evalPoly env r) (evalPoly env q)).symm

/-- Negation of polynomial coefficients. -/
def polyNeg : Poly → Poly
  | .nil => .nil
  | .cons k m p => .cons (-k) m (polyNeg p)

theorem evalPoly_neg (env : Nat → Int) (p : Poly) :
    evalPoly env (polyNeg p) = -evalPoly env p := by
  induction p with
  | nil => rfl
  | cons k m q ih =>
      change (-k) * evalMon env m + evalPoly env (polyNeg q) =
        -(k * evalMon env m + evalPoly env q)
      rw [ih, int_neg_mul2, int_neg_add2]

/-- Polynomial subtraction, with soundness inherited from addition and negation. -/
def polySub (p q : Poly) : Poly := polyAdd p (polyNeg q)

theorem evalPoly_sub (env : Nat → Int) (p q : Poly) :
    evalPoly env (polySub p q) = evalPoly env p - evalPoly env q := by
  change evalPoly env (polyAdd p (polyNeg q)) = evalPoly env p - evalPoly env q
  rw [evalPoly_add, evalPoly_neg]
  rfl

/-- Reflective integer ring expressions.  Variables are read from a `Nat → Int` environment. -/
inductive RExpr where
  | lit : Int → RExpr
  | var : Nat → RExpr
  | add : RExpr → RExpr → RExpr
  | neg : RExpr → RExpr
  | mul : RExpr → RExpr → RExpr
  | sq : RExpr → RExpr
deriving DecidableEq

def evalRExpr (env : Nat → Int) : RExpr → Int
  | .lit n => n
  | .var x => env x
  | .add a b => evalRExpr env a + evalRExpr env b
  | .neg a => -evalRExpr env a
  | .mul a b => evalRExpr env a * evalRExpr env b
  | .sq a => evalRExpr env a * evalRExpr env a

instance : Add RExpr := ⟨RExpr.add⟩
instance : Neg RExpr := ⟨RExpr.neg⟩
instance : Mul RExpr := ⟨RExpr.mul⟩
instance : Sub RExpr := ⟨fun a b => RExpr.add a (RExpr.neg b)⟩
instance (n : Nat) : OfNat RExpr n := ⟨RExpr.lit (Int.ofNat n)⟩

def normRExpr : RExpr → Poly
  | .lit n => polyInsert n .nil .nil
  | .var x => .cons 1 (.cons x .nil) .nil
  | .add a b => polyAdd (normRExpr a) (normRExpr b)
  | .neg a => polyNeg (normRExpr a)
  | .mul a b => polyMul (normRExpr a) (normRExpr b)
  | .sq a => let p := normRExpr a; polyMul p p

theorem evalRExpr_norm (env : Nat → Int) (e : RExpr) :
    evalPoly env (normRExpr e) = evalRExpr env e := by
  induction e with
  | lit n =>
      unfold normRExpr
      rw [evalPoly_insert]
      change n * 1 + 0 = n
      rw [int_mul_one2, Int.add_zero]
  | var x =>
      change 1 * (env x * 1) + 0 = env x
      rw [int_mul_one2, int_one_mul2, Int.add_zero]
  | add a b iha ihb =>
      change evalPoly env (polyAdd (normRExpr a) (normRExpr b)) = evalRExpr env a + evalRExpr env b
      rw [evalPoly_add, iha, ihb]
  | neg a iha =>
      change evalPoly env (polyNeg (normRExpr a)) = -evalRExpr env a
      rw [evalPoly_neg, iha]
  | mul a b iha ihb =>
      change evalPoly env (polyMul (normRExpr a) (normRExpr b)) = evalRExpr env a * evalRExpr env b
      rw [evalPoly_mul, iha, ihb]
  | sq a iha =>
      change evalPoly env (let p := normRExpr a; polyMul p p) = evalRExpr env a * evalRExpr env a
      rw [evalPoly_mul, iha]

/--
Reusable reflective certificate interface: when two expressions have the same sorted
polynomial normal form, they denote the same integer function of the environment.
In applications `h` is normally `rfl`; the kernel computes both normal forms.
-/
theorem cert_sound (l r : RExpr) (env : Nat → Int) (h : normRExpr l = normRExpr r) :
    evalRExpr env l = evalRExpr env r := by
  rw [← evalRExpr_norm env l, ← evalRExpr_norm env r, h]


/--
Compositional ring certificate.  Unlike raw `RExpr` normalization, every constructor
carries an already normalized polynomial together with its correctness proof.  Thus
large Cayley-Dickson expressions normalize incrementally instead of repeatedly
normalizing shared subexpressions.
-/
structure RCert where
  expr : RExpr
  norm : Poly
  sound : ∀ env, evalPoly env norm = evalRExpr env expr

def rclit (n : Int) : RCert where
  expr := .lit n
  norm := polyInsert n .nil .nil
  sound := by
    intro env
    rw [evalPoly_insert]
    change n * 1 + 0 = n
    rw [int_mul_one2, Int.add_zero]

def rcvar (x : Nat) : RCert where
  expr := .var x
  norm := .cons 1 (.cons x .nil) .nil
  sound := by
    intro env
    change 1 * (env x * 1) + 0 = env x
    rw [int_mul_one2, int_one_mul2, Int.add_zero]

def rcadd (a b : RCert) : RCert where
  expr := .add a.expr b.expr
  norm := polyAdd a.norm b.norm
  sound := by
    intro env
    change evalPoly env (polyAdd a.norm b.norm) = evalRExpr env a.expr + evalRExpr env b.expr
    rw [evalPoly_add, a.sound, b.sound]

def rcneg (a : RCert) : RCert where
  expr := .neg a.expr
  norm := polyNeg a.norm
  sound := by
    intro env
    change evalPoly env (polyNeg a.norm) = -evalRExpr env a.expr
    rw [evalPoly_neg, a.sound]

def rcmul (a b : RCert) : RCert where
  expr := .mul a.expr b.expr
  norm := polyMul a.norm b.norm
  sound := by
    intro env
    change evalPoly env (polyMul a.norm b.norm) = evalRExpr env a.expr * evalRExpr env b.expr
    rw [evalPoly_mul, a.sound, b.sound]

def rcsq (a : RCert) : RCert where
  expr := .sq a.expr
  norm := polyMul a.norm a.norm
  sound := by
    intro env
    change evalPoly env (polyMul a.norm a.norm) = evalRExpr env a.expr * evalRExpr env a.expr
    rw [evalPoly_mul, a.sound]

instance : Add RCert := ⟨rcadd⟩
instance : Neg RCert := ⟨rcneg⟩
instance : Mul RCert := ⟨rcmul⟩
instance : Sub RCert := ⟨fun a b => rcadd a (rcneg b)⟩
instance (n : Nat) : OfNat RCert n := ⟨rclit (Int.ofNat n)⟩

def rceval (env : Nat → Int) (e : RCert) : Int := evalRExpr env e.expr

/--
Reusable compositional certificate interface.  In applications `h` is `rfl`:
the two stored normal forms are already incrementally normalized polynomials.
-/
theorem rcert_sound (l r : RCert) (env : Nat → Int) (h : l.norm = r.norm) :
    rceval env l = rceval env r := by
  change evalRExpr env l.expr = evalRExpr env r.expr
  rw [← l.sound env, ← r.sound env, h]


/-- Generic four-component quaternion, scalar coordinate first. -/
structure QuatC (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α
deriving DecidableEq

abbrev Quat := QuatC Int

def quatCAdd [Add α] (a b : QuatC α) : QuatC α where
  c0 := a.c0 + b.c0
  c1 := a.c1 + b.c1
  c2 := a.c2 + b.c2
  c3 := a.c3 + b.c3

def quatCNeg [Neg α] (a : QuatC α) : QuatC α where
  c0 := -a.c0
  c1 := -a.c1
  c2 := -a.c2
  c3 := -a.c3

def quatCSub [Sub α] (a b : QuatC α) : QuatC α where
  c0 := a.c0 - b.c0
  c1 := a.c1 - b.c1
  c2 := a.c2 - b.c2
  c3 := a.c3 - b.c3

/-- Hamilton quaternion multiplication, scalar coordinate first. -/
def quatCMul [Add α] [Sub α] [Mul α] (a b : QuatC α) : QuatC α where
  c0 := a.c0*b.c0 - a.c1*b.c1 - a.c2*b.c2 - a.c3*b.c3
  c1 := a.c0*b.c1 + a.c1*b.c0 + a.c2*b.c3 - a.c3*b.c2
  c2 := a.c0*b.c2 - a.c1*b.c3 + a.c2*b.c0 + a.c3*b.c1
  c3 := a.c0*b.c3 + a.c1*b.c2 - a.c2*b.c1 + a.c3*b.c0

instance [Add α] : Add (QuatC α) := ⟨quatCAdd⟩
instance [Neg α] : Neg (QuatC α) := ⟨quatCNeg⟩
instance [Sub α] : Sub (QuatC α) := ⟨quatCSub⟩
instance [Add α] [Sub α] [Mul α] : Mul (QuatC α) := ⟨quatCMul⟩

def quatCConj [Neg α] (a : QuatC α) : QuatC α where
  c0 := a.c0
  c1 := -a.c1
  c2 := -a.c2
  c3 := -a.c3

/-- Componentwise equality of quaternions, without function extensionality. -/
theorem quat_ext (a b : Quat)
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a
  cases b
  congr

/-- Environment assigning quaternion coordinates in blocks of four. -/
def quatEnv3 (a b c : Quat) : Nat → Int
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3
  | 4 => b.c0
  | 5 => b.c1
  | 6 => b.c2
  | 7 => b.c3
  | 8 => c.c0
  | 9 => c.c1
  | 10 => c.c2
  | 11 => c.c3
  | _ => 0

def qvar (base : Nat) : QuatC RCert where
  c0 := rcvar base
  c1 := rcvar (base+1)
  c2 := rcvar (base+2)
  c3 := rcvar (base+3)

/-- Quaternion associativity, proved by sorted-polynomial reflection coordinatewise. -/
theorem quat_assoc (a b c : Quat) : (a*b)*c = a*(b*c) := by
  apply quat_ext
  · exact rcert_sound (((qvar 0)*(qvar 4))*(qvar 8)).c0 ((qvar 0)*((qvar 4)*(qvar 8))).c0 (quatEnv3 a b c) rfl
  · exact rcert_sound (((qvar 0)*(qvar 4))*(qvar 8)).c1 ((qvar 0)*((qvar 4)*(qvar 8))).c1 (quatEnv3 a b c) rfl
  · exact rcert_sound (((qvar 0)*(qvar 4))*(qvar 8)).c2 ((qvar 0)*((qvar 4)*(qvar 8))).c2 (quatEnv3 a b c) rfl
  · exact rcert_sound (((qvar 0)*(qvar 4))*(qvar 8)).c3 ((qvar 0)*((qvar 4)*(qvar 8))).c3 (quatEnv3 a b c) rfl

/-- Left and right quaternion multiplication maps commute; this is associativity in operator form. -/
theorem quat_left_right_comm (a x b : Quat) : a*(x*b) = (a*x)*b :=
  (quat_assoc a x b).symm

/-- Generic eight-component octonion, stored scalar-first as a Cayley-Dickson quaternion pair. -/
structure OctC (α : Type) where
  c0 : α
  c1 : α
  c2 : α
  c3 : α
  c4 : α
  c5 : α
  c6 : α
  c7 : α
deriving DecidableEq

abbrev Oct := OctC Int

def octLo (x : OctC α) : QuatC α where
  c0 := x.c0
  c1 := x.c1
  c2 := x.c2
  c3 := x.c3

def octHi (x : OctC α) : QuatC α where
  c0 := x.c4
  c1 := x.c5
  c2 := x.c6
  c3 := x.c7

def octCAdd [Add α] (x y : OctC α) : OctC α where
  c0 := x.c0 + y.c0
  c1 := x.c1 + y.c1
  c2 := x.c2 + y.c2
  c3 := x.c3 + y.c3
  c4 := x.c4 + y.c4
  c5 := x.c5 + y.c5
  c6 := x.c6 + y.c6
  c7 := x.c7 + y.c7

def octCNeg [Neg α] (x : OctC α) : OctC α where
  c0 := -x.c0
  c1 := -x.c1
  c2 := -x.c2
  c3 := -x.c3
  c4 := -x.c4
  c5 := -x.c5
  c6 := -x.c6
  c7 := -x.c7

def octCSub [Sub α] (x y : OctC α) : OctC α where
  c0 := x.c0 - y.c0
  c1 := x.c1 - y.c1
  c2 := x.c2 - y.c2
  c3 := x.c3 - y.c3
  c4 := x.c4 - y.c4
  c5 := x.c5 - y.c5
  c6 := x.c6 - y.c6
  c7 := x.c7 - y.c7

/-- Cayley-Dickson multiplication `(a,b)*(c,d) = (a*c - conj d*b, d*a + b*conj c)`. -/
def octCMul [Add α] [Sub α] [Neg α] [Mul α] (x y : OctC α) : OctC α :=
  let a := octLo x
  let b := octHi x
  let c := octLo y
  let d := octHi y
  let lo := a*c - (quatCConj d)*b
  let hi := d*a + b*(quatCConj c)
  { c0 := lo.c0, c1 := lo.c1, c2 := lo.c2, c3 := lo.c3,
    c4 := hi.c0, c5 := hi.c1, c6 := hi.c2, c7 := hi.c3 }

instance [Add α] : Add (OctC α) := ⟨octCAdd⟩
instance [Neg α] : Neg (OctC α) := ⟨octCNeg⟩
instance [Sub α] : Sub (OctC α) := ⟨octCSub⟩
instance [Add α] [Sub α] [Neg α] [Mul α] : Mul (OctC α) := ⟨octCMul⟩

def octCConj [Neg α] (x : OctC α) : OctC α where
  c0 := x.c0
  c1 := -x.c1
  c2 := -x.c2
  c3 := -x.c3
  c4 := -x.c4
  c5 := -x.c5
  c6 := -x.c6
  c7 := -x.c7

def scale (k : Int) (x : Oct) : Oct where
  c0 := k*x.c0
  c1 := k*x.c1
  c2 := k*x.c2
  c3 := k*x.c3
  c4 := k*x.c4
  c5 := k*x.c5
  c6 := k*x.c6
  c7 := k*x.c7

def octNormSq (x : Oct) : Int :=
  x.c0*x.c0 + x.c1*x.c1 + x.c2*x.c2 + x.c3*x.c3 +
  x.c4*x.c4 + x.c5*x.c5 + x.c6*x.c6 + x.c7*x.c7

def e0 : Oct := ⟨1,0,0,0,0,0,0,0⟩
def e1 : Oct := ⟨0,1,0,0,0,0,0,0⟩
def e2 : Oct := ⟨0,0,1,0,0,0,0,0⟩
def e3 : Oct := ⟨0,0,0,1,0,0,0,0⟩
def e4 : Oct := ⟨0,0,0,0,1,0,0,0⟩
def e5 : Oct := ⟨0,0,0,0,0,1,0,0⟩
def e6 : Oct := ⟨0,0,0,0,0,0,1,0⟩
def e7 : Oct := ⟨0,0,0,0,0,0,0,1⟩

/-- Componentwise equality of octonions, without function extensionality. -/
theorem oct_ext (x y : Oct)
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3)
    (h4 : x.c4 = y.c4) (h5 : x.c5 = y.c5)
    (h6 : x.c6 = y.c6) (h7 : x.c7 = y.c7) : x = y := by
  cases x
  cases y
  congr

/-- Environment assigning two octonions in blocks of eight coordinates. -/
def octEnv2 (x y : Oct) : Nat → Int
  | 0 => x.c0
  | 1 => x.c1
  | 2 => x.c2
  | 3 => x.c3
  | 4 => x.c4
  | 5 => x.c5
  | 6 => x.c6
  | 7 => x.c7
  | 8 => y.c0
  | 9 => y.c1
  | 10 => y.c2
  | 11 => y.c3
  | 12 => y.c4
  | 13 => y.c5
  | 14 => y.c6
  | 15 => y.c7
  | _ => 0

def ovar (base : Nat) : OctC RCert where
  c0 := rcvar base
  c1 := rcvar (base+1)
  c2 := rcvar (base+2)
  c3 := rcvar (base+3)
  c4 := rcvar (base+4)
  c5 := rcvar (base+5)
  c6 := rcvar (base+6)
  c7 := rcvar (base+7)

/-- Octonion left alternativity, coordinatewise by sorted-polynomial reflection. -/
theorem oct_left_alt (x y : Oct) : (x*x)*y = x*(x*y) := by
  apply oct_ext
  · exact rcert_sound (((ovar 0)*(ovar 0))*(ovar 8)).c0 ((ovar 0)*((ovar 0)*(ovar 8))).c0 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 0))*(ovar 8)).c1 ((ovar 0)*((ovar 0)*(ovar 8))).c1 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 0))*(ovar 8)).c2 ((ovar 0)*((ovar 0)*(ovar 8))).c2 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 0))*(ovar 8)).c3 ((ovar 0)*((ovar 0)*(ovar 8))).c3 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 0))*(ovar 8)).c4 ((ovar 0)*((ovar 0)*(ovar 8))).c4 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 0))*(ovar 8)).c5 ((ovar 0)*((ovar 0)*(ovar 8))).c5 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 0))*(ovar 8)).c6 ((ovar 0)*((ovar 0)*(ovar 8))).c6 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 0))*(ovar 8)).c7 ((ovar 0)*((ovar 0)*(ovar 8))).c7 (octEnv2 x y) rfl

/-- Octonion right alternativity, coordinatewise by sorted-polynomial reflection. -/
theorem oct_right_alt (x y : Oct) : (x*y)*y = x*(y*y) := by
  apply oct_ext
  · exact rcert_sound (((ovar 0)*(ovar 8))*(ovar 8)).c0 ((ovar 0)*((ovar 8)*(ovar 8))).c0 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 8))*(ovar 8)).c1 ((ovar 0)*((ovar 8)*(ovar 8))).c1 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 8))*(ovar 8)).c2 ((ovar 0)*((ovar 8)*(ovar 8))).c2 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 8))*(ovar 8)).c3 ((ovar 0)*((ovar 8)*(ovar 8))).c3 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 8))*(ovar 8)).c4 ((ovar 0)*((ovar 8)*(ovar 8))).c4 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 8))*(ovar 8)).c5 ((ovar 0)*((ovar 8)*(ovar 8))).c5 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 8))*(ovar 8)).c6 ((ovar 0)*((ovar 8)*(ovar 8))).c6 (octEnv2 x y) rfl
  · exact rcert_sound (((ovar 0)*(ovar 8))*(ovar 8)).c7 ((ovar 0)*((ovar 8)*(ovar 8))).c7 (octEnv2 x y) rfl

def octCNormSq [Add α] [Mul α] (x : OctC α) : α :=
  x.c0*x.c0 + x.c1*x.c1 + x.c2*x.c2 + x.c3*x.c3 +
  x.c4*x.c4 + x.c5*x.c5 + x.c6*x.c6 + x.c7*x.c7

/-- Multiplicativity of octonion norm squared. -/
def octRExprNormSq (x : OctC RCert) : RCert :=
  (rcsq x.c0) + (rcsq x.c1) + (rcsq x.c2) + (rcsq x.c3) +
  (rcsq x.c4) + (rcsq x.c5) + (rcsq x.c6) + (rcsq x.c7)

set_option maxRecDepth 4096 in
theorem oct_norm_mul (x y : Oct) : octNormSq (x*y) = octNormSq x * octNormSq y := by
  exact rcert_sound (octRExprNormSq ((ovar 0)*(ovar 8)))
    ((octRExprNormSq (ovar 0))*(octRExprNormSq (ovar 8))) (octEnv2 x y) rfl

def bracket (x y : Oct) : Oct := x*y - y*x

def jacobi (x y z : Oct) : Oct :=
  bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y

theorem oct_nonassoc_witness : (e1*e2)*e4 ≠ e1*(e2*e4) := by
  decide

theorem oct_jacobi_defect :
    jacobi e2 e1 e4 = scale (-12) e7 ∧ jacobi e1 e2 e4 = scale 12 e7 :=
  ⟨rfl, rfl⟩

theorem int_sub_eq_zero_of_eq {x y : Int} (h : x = y) : x - y = 0 := by
  rw [h]
  change y + -y = 0
  exact int_add_right_neg2 y

/-- Constructive two-torsion elimination in the integers. -/
theorem int_two_mul_eq_zero (x : Int) (h : 2*x = 0) : x = 0 := by
  cases x with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => cases h
  | negSucc n => cases h

theorem int_neg_two_mul_eq_zero (x : Int) (h : (-2)*x = 0) : x = 0 := by
  cases x with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => cases h
  | negSucc n => cases h

/-- Embed a constant integer octonion as a symbolic expression octonion. -/
def octRE (x : Oct) : OctC RCert where
  c0 := rclit x.c0
  c1 := rclit x.c1
  c2 := rclit x.c2
  c3 := rclit x.c3
  c4 := rclit x.c4
  c5 := rclit x.c5
  c6 := rclit x.c6
  c7 := rclit x.c7

def octEnv1 (x : Oct) : Nat → Int
  | 0 => x.c0
  | 1 => x.c1
  | 2 => x.c2
  | 3 => x.c3
  | 4 => x.c4
  | 5 => x.c5
  | 6 => x.c6
  | 7 => x.c7
  | _ => 0

/-- Linear coefficients of the right associator at `(e1,e2)`. -/
theorem oct_assoc12_c7 (c : Oct) :
    (((e1*e2)*c).c7 - (e1*(e2*c)).c7) = 2*c.c4 := by
  exact rcert_sound ((((octRE e1)*(octRE e2))*(ovar 0)).c7 - ((octRE e1)*((octRE e2)*(ovar 0))).c7)
    (2*(rcvar 4)) (octEnv1 c) rfl

theorem oct_assoc12_c6 (c : Oct) :
    (((e1*e2)*c).c6 - (e1*(e2*c)).c6) = (-2)*c.c5 := by
  exact rcert_sound ((((octRE e1)*(octRE e2))*(ovar 0)).c6 - ((octRE e1)*((octRE e2)*(ovar 0))).c6)
    ((-2)*(rcvar 5)) (octEnv1 c) rfl

theorem oct_assoc12_c5 (c : Oct) :
    (((e1*e2)*c).c5 - (e1*(e2*c)).c5) = 2*c.c6 := by
  exact rcert_sound ((((octRE e1)*(octRE e2))*(ovar 0)).c5 - ((octRE e1)*((octRE e2)*(ovar 0))).c5)
    (2*(rcvar 6)) (octEnv1 c) rfl

theorem oct_assoc12_c4 (c : Oct) :
    (((e1*e2)*c).c4 - (e1*(e2*c)).c4) = (-2)*c.c7 := by
  exact rcert_sound ((((octRE e1)*(octRE e2))*(ovar 0)).c4 - ((octRE e1)*((octRE e2)*(ovar 0))).c4)
    ((-2)*(rcvar 7)) (octEnv1 c) rfl

/-- Additional coefficient certificates at `(e1,e4)` and `(e2,e4)`. -/
theorem oct_assoc14_c7 (c : Oct) :
    (((e1*e4)*c).c7 - (e1*(e4*c)).c7) = (-2)*c.c2 := by
  exact rcert_sound ((((octRE e1)*(octRE e4))*(ovar 0)).c7 - ((octRE e1)*((octRE e4)*(ovar 0))).c7)
    ((-2)*(rcvar 2)) (octEnv1 c) rfl

theorem oct_assoc24_c7 (c : Oct) :
    (((e2*e4)*c).c7 - (e2*(e4*c)).c7) = 2*c.c1 := by
  exact rcert_sound ((((octRE e2)*(octRE e4))*(ovar 0)).c7 - ((octRE e2)*((octRE e4)*(ovar 0))).c7)
    (2*(rcvar 1)) (octEnv1 c) rfl

theorem oct_assoc24_c5 (c : Oct) :
    (((e2*e4)*c).c5 - (e2*(e4*c)).c5) = (-2)*c.c3 := by
  exact rcert_sound ((((octRE e2)*(octRE e4))*(ovar 0)).c5 - ((octRE e2)*((octRE e4)*(ovar 0))).c5)
    ((-2)*(rcvar 3)) (octEnv1 c) rfl

/-- If `c` is in the right nucleus, all non-scalar coordinates vanish.
The proof uses exactly the associativity constraints at `(e1,e2)`, `(e1,e4)`, and `(e2,e4)`. -/
theorem oct_right_nucleus_scalar (c : Oct)
    (h : ∀ a b, (a*b)*c = a*(b*c)) :
    c.c1 = 0 ∧ c.c2 = 0 ∧ c.c3 = 0 ∧ c.c4 = 0 ∧
    c.c5 = 0 ∧ c.c6 = 0 ∧ c.c7 = 0 := by
  have p24c7 : (((e2*e4)*c).c7) = ((e2*(e4*c)).c7) :=
    congrArg (fun z : Oct => z.c7) (h e2 e4)
  have z24c7 : (((e2*e4)*c).c7 - (e2*(e4*c)).c7) = 0 :=
    int_sub_eq_zero_of_eq p24c7
  have n1 : 2*c.c1 = 0 := by
    rw [← oct_assoc24_c7 c]
    exact z24c7
  have h1 : c.c1 = 0 := int_two_mul_eq_zero c.c1 n1

  have p14c7 : (((e1*e4)*c).c7) = ((e1*(e4*c)).c7) :=
    congrArg (fun z : Oct => z.c7) (h e1 e4)
  have z14c7 : (((e1*e4)*c).c7 - (e1*(e4*c)).c7) = 0 :=
    int_sub_eq_zero_of_eq p14c7
  have n2 : (-2)*c.c2 = 0 := by
    rw [← oct_assoc14_c7 c]
    exact z14c7
  have h2 : c.c2 = 0 := int_neg_two_mul_eq_zero c.c2 n2

  have p24c5 : (((e2*e4)*c).c5) = ((e2*(e4*c)).c5) :=
    congrArg (fun z : Oct => z.c5) (h e2 e4)
  have z24c5 : (((e2*e4)*c).c5 - (e2*(e4*c)).c5) = 0 :=
    int_sub_eq_zero_of_eq p24c5
  have n3 : (-2)*c.c3 = 0 := by
    rw [← oct_assoc24_c5 c]
    exact z24c5
  have h3 : c.c3 = 0 := int_neg_two_mul_eq_zero c.c3 n3

  have p12c7 : (((e1*e2)*c).c7) = ((e1*(e2*c)).c7) :=
    congrArg (fun z : Oct => z.c7) (h e1 e2)
  have z12c7 : (((e1*e2)*c).c7 - (e1*(e2*c)).c7) = 0 :=
    int_sub_eq_zero_of_eq p12c7
  have n4 : 2*c.c4 = 0 := by
    rw [← oct_assoc12_c7 c]
    exact z12c7
  have h4 : c.c4 = 0 := int_two_mul_eq_zero c.c4 n4

  have p12c6 : (((e1*e2)*c).c6) = ((e1*(e2*c)).c6) :=
    congrArg (fun z : Oct => z.c6) (h e1 e2)
  have z12c6 : (((e1*e2)*c).c6 - (e1*(e2*c)).c6) = 0 :=
    int_sub_eq_zero_of_eq p12c6
  have n5 : (-2)*c.c5 = 0 := by
    rw [← oct_assoc12_c6 c]
    exact z12c6
  have h5 : c.c5 = 0 := int_neg_two_mul_eq_zero c.c5 n5

  have p12c5 : (((e1*e2)*c).c5) = ((e1*(e2*c)).c5) :=
    congrArg (fun z : Oct => z.c5) (h e1 e2)
  have z12c5 : (((e1*e2)*c).c5 - (e1*(e2*c)).c5) = 0 :=
    int_sub_eq_zero_of_eq p12c5
  have n6 : 2*c.c6 = 0 := by
    rw [← oct_assoc12_c5 c]
    exact z12c5
  have h6 : c.c6 = 0 := int_two_mul_eq_zero c.c6 n6

  have p12c4 : (((e1*e2)*c).c4) = ((e1*(e2*c)).c4) :=
    congrArg (fun z : Oct => z.c4) (h e1 e2)
  have z12c4 : (((e1*e2)*c).c4 - (e1*(e2*c)).c4) = 0 :=
    int_sub_eq_zero_of_eq p12c4
  have n7 : (-2)*c.c7 = 0 := by
    rw [← oct_assoc12_c4 c]
    exact z12c4
  have h7 : c.c7 = 0 := int_neg_two_mul_eq_zero c.c7 n7

  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

def octScalar (s : Int) : Oct := ⟨s,0,0,0,0,0,0,0⟩

def octScalarRE (s : RCert) : OctC RCert := ⟨s,0,0,0,0,0,0,0⟩

def scaleRE (k : RCert) (x : OctC RCert) : OctC RCert :=
  ⟨k*x.c0, k*x.c1, k*x.c2, k*x.c3, k*x.c4, k*x.c5, k*x.c6, k*x.c7⟩

def octEnvScalar (x : Oct) (s : Int) : Nat → Int
  | 0 => x.c0
  | 1 => x.c1
  | 2 => x.c2
  | 3 => x.c3
  | 4 => x.c4
  | 5 => x.c5
  | 6 => x.c6
  | 7 => x.c7
  | 8 => s
  | _ => 0

/-- `e0` is a right unit. -/
theorem oct_mul_e0_right (x : Oct) : x*e0 = x := by
  apply oct_ext
  · exact rcert_sound (((ovar 0)*(octRE e0)).c0) (rcvar 0) (octEnv1 x) rfl
  · exact rcert_sound (((ovar 0)*(octRE e0)).c1) (rcvar 1) (octEnv1 x) rfl
  · exact rcert_sound (((ovar 0)*(octRE e0)).c2) (rcvar 2) (octEnv1 x) rfl
  · exact rcert_sound (((ovar 0)*(octRE e0)).c3) (rcvar 3) (octEnv1 x) rfl
  · exact rcert_sound (((ovar 0)*(octRE e0)).c4) (rcvar 4) (octEnv1 x) rfl
  · exact rcert_sound (((ovar 0)*(octRE e0)).c5) (rcvar 5) (octEnv1 x) rfl
  · exact rcert_sound (((ovar 0)*(octRE e0)).c6) (rcvar 6) (octEnv1 x) rfl
  · exact rcert_sound (((ovar 0)*(octRE e0)).c7) (rcvar 7) (octEnv1 x) rfl

/-- `e0` is a left unit. -/
theorem oct_e0_mul_left (x : Oct) : e0*x = x := by
  apply oct_ext
  · exact rcert_sound (((octRE e0)*(ovar 0)).c0) (rcvar 0) (octEnv1 x) rfl
  · exact rcert_sound (((octRE e0)*(ovar 0)).c1) (rcvar 1) (octEnv1 x) rfl
  · exact rcert_sound (((octRE e0)*(ovar 0)).c2) (rcvar 2) (octEnv1 x) rfl
  · exact rcert_sound (((octRE e0)*(ovar 0)).c3) (rcvar 3) (octEnv1 x) rfl
  · exact rcert_sound (((octRE e0)*(ovar 0)).c4) (rcvar 4) (octEnv1 x) rfl
  · exact rcert_sound (((octRE e0)*(ovar 0)).c5) (rcvar 5) (octEnv1 x) rfl
  · exact rcert_sound (((octRE e0)*(ovar 0)).c6) (rcvar 6) (octEnv1 x) rfl
  · exact rcert_sound (((octRE e0)*(ovar 0)).c7) (rcvar 7) (octEnv1 x) rfl

/-- Right multiplication by a scalar octonion is integer scaling. -/
theorem oct_mul_scalar (x : Oct) (s : Int) : x*octScalar s = scale s x := by
  apply oct_ext
  · exact rcert_sound (((ovar 0)*(octScalarRE (rcvar 8))).c0) ((scaleRE (rcvar 8) (ovar 0)).c0) (octEnvScalar x s) rfl
  · exact rcert_sound (((ovar 0)*(octScalarRE (rcvar 8))).c1) ((scaleRE (rcvar 8) (ovar 0)).c1) (octEnvScalar x s) rfl
  · exact rcert_sound (((ovar 0)*(octScalarRE (rcvar 8))).c2) ((scaleRE (rcvar 8) (ovar 0)).c2) (octEnvScalar x s) rfl
  · exact rcert_sound (((ovar 0)*(octScalarRE (rcvar 8))).c3) ((scaleRE (rcvar 8) (ovar 0)).c3) (octEnvScalar x s) rfl
  · exact rcert_sound (((ovar 0)*(octScalarRE (rcvar 8))).c4) ((scaleRE (rcvar 8) (ovar 0)).c4) (octEnvScalar x s) rfl
  · exact rcert_sound (((ovar 0)*(octScalarRE (rcvar 8))).c5) ((scaleRE (rcvar 8) (ovar 0)).c5) (octEnvScalar x s) rfl
  · exact rcert_sound (((ovar 0)*(octScalarRE (rcvar 8))).c6) ((scaleRE (rcvar 8) (ovar 0)).c6) (octEnvScalar x s) rfl
  · exact rcert_sound (((ovar 0)*(octScalarRE (rcvar 8))).c7) ((scaleRE (rcvar 8) (ovar 0)).c7) (octEnvScalar x s) rfl

/-- Left multiplication by a scalar octonion is integer scaling. -/
theorem oct_scalar_mul (s : Int) (x : Oct) : octScalar s*x = scale s x := by
  apply oct_ext
  · exact rcert_sound (((octScalarRE (rcvar 8))*(ovar 0)).c0) ((scaleRE (rcvar 8) (ovar 0)).c0) (octEnvScalar x s) rfl
  · exact rcert_sound (((octScalarRE (rcvar 8))*(ovar 0)).c1) ((scaleRE (rcvar 8) (ovar 0)).c1) (octEnvScalar x s) rfl
  · exact rcert_sound (((octScalarRE (rcvar 8))*(ovar 0)).c2) ((scaleRE (rcvar 8) (ovar 0)).c2) (octEnvScalar x s) rfl
  · exact rcert_sound (((octScalarRE (rcvar 8))*(ovar 0)).c3) ((scaleRE (rcvar 8) (ovar 0)).c3) (octEnvScalar x s) rfl
  · exact rcert_sound (((octScalarRE (rcvar 8))*(ovar 0)).c4) ((scaleRE (rcvar 8) (ovar 0)).c4) (octEnvScalar x s) rfl
  · exact rcert_sound (((octScalarRE (rcvar 8))*(ovar 0)).c5) ((scaleRE (rcvar 8) (ovar 0)).c5) (octEnvScalar x s) rfl
  · exact rcert_sound (((octScalarRE (rcvar 8))*(ovar 0)).c6) ((scaleRE (rcvar 8) (ovar 0)).c6) (octEnvScalar x s) rfl
  · exact rcert_sound (((octScalarRE (rcvar 8))*(ovar 0)).c7) ((scaleRE (rcvar 8) (ovar 0)).c7) (octEnvScalar x s) rfl

theorem oct_eq_scalar_of_nonscalar_zero (c : Oct)
    (h1 : c.c1 = 0) (h2 : c.c2 = 0) (h3 : c.c3 = 0)
    (h4 : c.c4 = 0) (h5 : c.c5 = 0) (h6 : c.c6 = 0) (h7 : c.c7 = 0) :
    c = octScalar c.c0 := by
  apply oct_ext
  · rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem oct_scale_one (x : Oct) : scale 1 x = x := by
  apply oct_ext <;> exact int_one_mul2 _

theorem oct_scale_mul (k l : Int) (x : Oct) : scale k (scale l x) = scale (k*l) x := by
  apply oct_ext <;> exact (int_mul_assoc2 k l _).symm

theorem oct_scale_comm (k l : Int) (x : Oct) : scale k (scale l x) = scale l (scale k x) := by
  apply oct_ext <;> exact int_mul_left_comm2 k l _

theorem oct_scale_add (k : Int) (x y : Oct) : scale k (x+y) = scale k x + scale k y := by
  apply oct_ext <;> exact int_mul_add2 k _ _

theorem oct_scale_add_scalar (k l : Int) (x : Oct) : scale (k+l) x = scale k x + scale l x := by
  apply oct_ext <;> exact int_add_mul2 k l _

theorem oct_scale_zero (x : Oct) : scale 0 x = octScalar 0 := by
  apply oct_ext <;> exact int_zero_mul2 _

theorem int_mul_sub2 (a b c : Int) : a*(b-c) = a*b - a*c := by
  change a*(b + -c) = a*b + -(a*c)
  rw [int_mul_add2, int_mul_neg2]

theorem oct_scale_sub (k : Int) (x y : Oct) : scale k (x-y) = scale k x - scale k y := by
  apply oct_ext <;> exact int_mul_sub2 k _ _

/-- A left-intertwined endomap is right scalar multiplication by its value at `e0`. -/
theorem oct_left_endo_scalar (T : Oct → Oct)
    (h : ∀ a x, T (a*x) = a*T x) (x : Oct) :
    T x = scale (T e0).c0 x := by
  have hxunit : T x = x*T e0 := by
    have hh := h x e0
    rw [oct_mul_e0_right x] at hh
    exact hh
  have hnucleus : ∀ a b, (a*b)*(T e0) = a*(b*(T e0)) := by
    intro a b
    have hab0 := h (a*b) e0
    rw [oct_mul_e0_right (a*b)] at hab0
    have hb0 := h b e0
    rw [oct_mul_e0_right b] at hb0
    have hab := h a b
    calc
      (a*b)*(T e0) = T (a*b) := hab0.symm
      _ = a*T b := hab
      _ = a*(b*(T e0)) := congrArg (fun z => a*z) hb0
  have hzero := oct_right_nucleus_scalar (T e0) hnucleus
  have hscalar : T e0 = octScalar (T e0).c0 :=
    oct_eq_scalar_of_nonscalar_zero (T e0)
      hzero.1 hzero.2.1 hzero.2.2.1 hzero.2.2.2.1
      hzero.2.2.2.2.1 hzero.2.2.2.2.2.1 hzero.2.2.2.2.2.2
  calc
    T x = x*(T e0) := hxunit
    _ = x*octScalar (T e0).c0 := congrArg (fun z => x*z) hscalar
    _ = scale (T e0).c0 x := oct_mul_scalar x (T e0).c0

/-! ## Hermitian Jordan matrices -/

section

local instance : OfNat (Fin 3) 0 := ⟨⟨0, by decide⟩⟩
local instance : OfNat (Fin 3) 1 := ⟨⟨1, by decide⟩⟩
local instance : OfNat (Fin 3) 2 := ⟨⟨2, by decide⟩⟩
local instance : OfNat (Fin 4) 0 := ⟨⟨0, by decide⟩⟩
local instance : OfNat (Fin 4) 1 := ⟨⟨1, by decide⟩⟩
local instance : OfNat (Fin 4) 2 := ⟨⟨2, by decide⟩⟩
local instance : OfNat (Fin 4) 3 := ⟨⟨3, by decide⟩⟩

abbrev octScale := scale

structure Row3 (α : Type) where
  mk :: (v0 v1 v2 : α)

structure Row4 (α : Type) where
  mk :: (v0 v1 v2 v3 : α)

def row3Get (r : Row3 α) (i : Fin 3) : α :=
  match i.val with
  | 0 => r.v0
  | 1 => r.v1
  | _ => r.v2

def row4Get (r : Row4 α) (i : Fin 4) : α :=
  match i.val with
  | 0 => r.v0
  | 1 => r.v1
  | 2 => r.v2
  | _ => r.v3

instance : CoeFun (Row3 α) (fun _ => Fin 3 → α) := ⟨row3Get⟩
instance : CoeFun (Row4 α) (fun _ => Fin 4 → α) := ⟨row4Get⟩

def row3Tab (f : Fin 3 → α) : Row3 α := ⟨f 0, f 1, f 2⟩
def row4Tab (f : Fin 4 → α) : Row4 α := ⟨f 0, f 1, f 2, f 3⟩

abbrev Mat3Oct := Row3 (Row3 Oct)
abbrev Mat4Oct := Row4 (Row4 Oct)

def mat3Add (A B : Mat3Oct) : Mat3Oct :=
  row3Tab fun i => row3Tab fun j => A i j + B i j

def mat3Neg (A : Mat3Oct) : Mat3Oct :=
  row3Tab fun i => row3Tab fun j => -(A i j)

def mat3Sub (A B : Mat3Oct) : Mat3Oct :=
  row3Tab fun i => row3Tab fun j => A i j - B i j

def mat3Mul (A B : Mat3Oct) : Mat3Oct :=
  row3Tab fun i => row3Tab fun j =>
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def mat4Add (A B : Mat4Oct) : Mat4Oct :=
  row4Tab fun i => row4Tab fun j => A i j + B i j

def mat4Neg (A : Mat4Oct) : Mat4Oct :=
  row4Tab fun i => row4Tab fun j => -(A i j)

def mat4Sub (A B : Mat4Oct) : Mat4Oct :=
  row4Tab fun i => row4Tab fun j => A i j - B i j

def mat4Mul (A B : Mat4Oct) : Mat4Oct :=
  row4Tab fun i => row4Tab fun j =>
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j

instance : Add Mat3Oct := ⟨mat3Add⟩
instance : Neg Mat3Oct := ⟨mat3Neg⟩
instance : Sub Mat3Oct := ⟨mat3Sub⟩
instance : Mul Mat3Oct := ⟨mat3Mul⟩
instance : Add Mat4Oct := ⟨mat4Add⟩
instance : Neg Mat4Oct := ⟨mat4Neg⟩
instance : Sub Mat4Oct := ⟨mat4Sub⟩
instance : Mul Mat4Oct := ⟨mat4Mul⟩

def zeroMat3 : Mat3Oct := row3Tab fun _ => row3Tab fun _ => octScalar 0
def zeroMat4 : Mat4Oct := row4Tab fun _ => row4Tab fun _ => octScalar 0

def jprod2 (A B : Mat4Oct) : Mat4Oct := A*B+B*A
def jordanator4 (X Y : Mat4Oct) : Mat4Oct :=
  jprod2 (jprod2 (X*X) Y) X - jprod2 (X*X) (jprod2 Y X)

def jprod2₃ (A B : Mat3Oct) : Mat3Oct := A*B+B*A
def jordanator3 (X Y : Mat3Oct) : Mat3Oct :=
  jprod2₃ (jprod2₃ (X*X) Y) X - jprod2₃ (X*X) (jprod2₃ Y X)


def hermitian3 (d0 d1 d2 : Int) (x01 x02 x12 : Oct) : Mat3Oct :=
  ⟨⟨octScalar d0, x01, x02⟩,
   ⟨octCConj x01, octScalar d1, x12⟩,
   ⟨octCConj x02, octCConj x12, octScalar d2⟩⟩

def hermitian4 (d0 d1 d2 d3 : Int) (x01 x02 x03 x12 x13 x23 : Oct) : Mat4Oct :=
  ⟨⟨octScalar d0, x01, x02, x03⟩,
   ⟨octCConj x01, octScalar d1, x12, x13⟩,
   ⟨octCConj x02, octCConj x12, octScalar d2, x23⟩,
   ⟨octCConj x03, octCConj x13, octCConj x23, octScalar d3⟩⟩

def X_w : Mat4Oct := hermitian4 0 0 0 0 e1 (octScalar 0) (octScalar 0) e2 (octScalar 0) (octScalar 0)
def Y_w : Mat4Oct := hermitian4 0 0 0 0 (octScalar 0) (octScalar 0) (octScalar 0) (octScalar 0) (octScalar 0) e4

def X3_w : Mat3Oct := hermitian3 0 0 0 e1 e4 e2
def Y3_w : Mat3Oct := hermitian3 0 0 0 e3 e6 e5

def IsHermitian3 (M : Mat3Oct) : Prop :=
  (∃ d0, M 0 0 = octScalar d0) ∧ (∃ d1, M 1 1 = octScalar d1) ∧ (∃ d2, M 2 2 = octScalar d2) ∧
    M 0 1 = octCConj (M 1 0) ∧ M 0 2 = octCConj (M 2 0) ∧ M 1 2 = octCConj (M 2 1)

def IsHermitian4 (M : Mat4Oct) : Prop :=
  (∃ d0, M 0 0 = octScalar d0) ∧ (∃ d1, M 1 1 = octScalar d1) ∧
    (∃ d2, M 2 2 = octScalar d2) ∧ (∃ d3, M 3 3 = octScalar d3) ∧
    M 0 1 = octCConj (M 1 0) ∧ M 0 2 = octCConj (M 2 0) ∧ M 0 3 = octCConj (M 3 0) ∧
    M 1 2 = octCConj (M 2 1) ∧ M 1 3 = octCConj (M 3 1) ∧ M 2 3 = octCConj (M 3 2)

theorem octCConj_involutive (x : Oct) : octCConj (octCConj x) = x := by
  apply oct_ext
  · rfl
  · exact int_neg_neg2 _
  · exact int_neg_neg2 _
  · exact int_neg_neg2 _
  · exact int_neg_neg2 _
  · exact int_neg_neg2 _
  · exact int_neg_neg2 _
  · exact int_neg_neg2 _

theorem hermitian3_is_hermitian (d0 d1 d2 : Int) (x01 x02 x12 : Oct) :
    IsHermitian3 (hermitian3 d0 d1 d2 x01 x02 x12) := by
  unfold IsHermitian3 hermitian3
  constructor
  · exact ⟨d0, rfl⟩
  constructor
  · exact ⟨d1, rfl⟩
  constructor
  · exact ⟨d2, rfl⟩
  constructor
  · exact (octCConj_involutive x01).symm
  constructor
  · exact (octCConj_involutive x02).symm
  · exact (octCConj_involutive x12).symm

theorem hermitian4_is_hermitian (d0 d1 d2 d3 : Int) (x01 x02 x03 x12 x13 x23 : Oct) :
    IsHermitian4 (hermitian4 d0 d1 d2 d3 x01 x02 x03 x12 x13 x23) := by
  unfold IsHermitian4 hermitian4
  constructor
  · exact ⟨d0, rfl⟩
  constructor
  · exact ⟨d1, rfl⟩
  constructor
  · exact ⟨d2, rfl⟩
  constructor
  · exact ⟨d3, rfl⟩
  constructor
  · exact (octCConj_involutive x01).symm
  constructor
  · exact (octCConj_involutive x02).symm
  constructor
  · exact (octCConj_involutive x03).symm
  constructor
  · exact (octCConj_involutive x12).symm
  constructor
  · exact (octCConj_involutive x13).symm
  · exact (octCConj_involutive x23).symm

theorem j4_witness_hermitian : IsHermitian4 X_w ∧ IsHermitian4 Y_w :=
  ⟨hermitian4_is_hermitian _ _ _ _ _ _ _ _ _ _, hermitian4_is_hermitian _ _ _ _ _ _ _ _ _ _⟩

theorem j3_witness_hermitian : IsHermitian3 X3_w ∧ IsHermitian3 Y3_w :=
  ⟨hermitian3_is_hermitian _ _ _ _ _ _, hermitian3_is_hermitian _ _ _ _ _ _⟩

theorem j4_jordanator_24 : (jordanator4 X_w Y_w) 1 3 = octScale (-2) e6 := rfl
theorem j4_jordanator_42 : (jordanator4 X_w Y_w) 3 1 = octScale 2 e6 := rfl
theorem j3_jordanator_witness_zero : jordanator3 X3_w Y3_w = zeroMat3 := rfl


theorem row3_ext_pointwise (r s : Row3 α) (h : ∀ i, r i = s i) : r = s := by
  cases r
  cases s
  congr
  · exact h 0
  · exact h 1
  · exact h 2

theorem row4_ext_pointwise (r s : Row4 α) (h : ∀ i, r i = s i) : r = s := by
  cases r
  cases s
  congr
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3

theorem mat3_ext_pointwise (A B : Mat3Oct) (h : ∀ i j, A i j = B i j) : A = B := by
  apply row3_ext_pointwise
  intro i
  apply row3_ext_pointwise
  intro j
  exact h i j

theorem mat4_ext_pointwise (A B : Mat4Oct) (h : ∀ i j, A i j = B i j) : A = B := by
  apply row4_ext_pointwise
  intro i
  apply row4_ext_pointwise
  intro j
  exact h i j

theorem oct_add_comm2 (x y : Oct) : x+y = y+x := by
  apply oct_ext <;> exact int_add_comm2 _ _

theorem oct_add_assoc2 (x y z : Oct) : x+y+z = x+(y+z) := by
  apply oct_ext <;> exact int_add_assoc2 _ _ _

theorem oct_zero_add2 (x : Oct) : octScalar 0+x = x := by
  apply oct_ext <;> exact int_zero_add2 _

theorem oct_add_zero2 (x : Oct) : x+octScalar 0 = x := by
  apply oct_ext <;> exact Int.add_zero _

theorem oct_add_left_neg2 (x : Oct) : -x+x = octScalar 0 := by
  apply oct_ext <;> exact int_add_left_neg2 _

theorem oct_add_right_neg2 (x : Oct) : x+ -x = octScalar 0 := by
  apply oct_ext <;> exact int_add_right_neg2 _

theorem oct_sub_self2 (x : Oct) : x-x = octScalar 0 := by
  change x+ -x = octScalar 0
  exact oct_add_right_neg2 x

theorem oct_zero_mul2 (x : Oct) : octScalar 0*x = octScalar 0 := by
  rw [oct_scalar_mul]
  exact oct_scale_zero x

theorem oct_mul_zero2 (x : Oct) : x*octScalar 0 = octScalar 0 := by
  rw [oct_mul_scalar]
  exact oct_scale_zero x

theorem octScalar_mul2 (s t : Int) : octScalar s*octScalar t = octScalar (s*t) := by
  rw [oct_scalar_mul]
  apply oct_ext
  · rfl
  · exact int_mul_zero2 s
  · exact int_mul_zero2 s
  · exact int_mul_zero2 s
  · exact int_mul_zero2 s
  · exact int_mul_zero2 s
  · exact int_mul_zero2 s
  · exact int_mul_zero2 s

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  obtain ⟨n,h⟩ := i
  cases n with
  | zero => exact .inl rfl
  | succ n =>
      cases n with
      | zero => exact .inr (.inl rfl)
      | succ n =>
          cases n with
          | zero => exact .inr (.inr rfl)
          | succ n =>
              exact False.elim ((Nat.not_lt_zero n)
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))))

theorem fin3_ind (p : Fin 3 → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2) (i : Fin 3) : p i := by
  cases fin3_cases i with
  | inl hi => subst i; exact h0
  | inr hrest =>
      cases hrest with
      | inl hi => subst i; exact h1
      | inr hi => subst i; exact h2

theorem mat3Mul_apply (A B : Mat3Oct) (i j : Fin 3) :
    (A*B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  induction i using fin3_ind <;> induction j using fin3_ind <;> rfl

theorem row3Get_zero (x y z : α) : (Row3.mk x y z) 0 = x := rfl
theorem row3Get_one (x y z : α) : (Row3.mk x y z) 1 = y := rfl
theorem row3Get_two (x y z : α) : (Row3.mk x y z) 2 = z := rfl
theorem octCConj_zero : octCConj (octScalar 0) = octScalar 0 := rfl

def diag3 (a b c : Int) : Mat3Oct := hermitian3 a b c (octScalar 0) (octScalar 0) (octScalar 0)

def scaleRows3 (a b c : Int) (Y : Mat3Oct) : Mat3Oct :=
  ⟨⟨scale a (Y 0 0), scale a (Y 0 1), scale a (Y 0 2)⟩,
   ⟨scale b (Y 1 0), scale b (Y 1 1), scale b (Y 1 2)⟩,
   ⟨scale c (Y 2 0), scale c (Y 2 1), scale c (Y 2 2)⟩⟩

theorem row3_ext_fields (r s : Row3 α)
    (h0 : r 0 = s 0) (h1 : r 1 = s 1) (h2 : r 2 = s 2) : r = s := by
  cases r
  cases s
  congr

theorem mat3_ext_fields (A B : Mat3Oct)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  apply row3_ext_fields
  · apply row3_ext_fields
    · exact h00
    · exact h01
    · exact h02
  · apply row3_ext_fields
    · exact h10
    · exact h11
    · exact h12
  · apply row3_ext_fields
    · exact h20
    · exact h21
    · exact h22

theorem diag3_mul (a b c : Int) (Y : Mat3Oct) :
    diag3 a b c * Y = scaleRows3 a b c Y := by
  apply mat3_ext_fields <;>
    rw [mat3Mul_apply] <;>
    unfold diag3 scaleRows3 hermitian3 <;>
    simp [row3Get_zero, row3Get_one, row3Get_two, octCConj_zero] <;>
    repeat rw [oct_scalar_mul] <;>
    repeat rw [oct_scale_zero] <;>
    repeat rw [oct_add_zero2] <;>
    repeat rw [oct_zero_add2]

theorem mat3Add_apply (A B : Mat3Oct) (i j : Fin 3) :
    (A+B) i j = A i j + B i j := by
  induction i using fin3_ind <;> induction j using fin3_ind <;> rfl

theorem mat3Sub_apply (A B : Mat3Oct) (i j : Fin 3) :
    (A-B) i j = A i j - B i j := by
  induction i using fin3_ind <;> induction j using fin3_ind <;> rfl

def scaleCols3 (a b c : Int) (Y : Mat3Oct) : Mat3Oct :=
  ⟨⟨scale a (Y 0 0), scale b (Y 0 1), scale c (Y 0 2)⟩,
   ⟨scale a (Y 1 0), scale b (Y 1 1), scale c (Y 1 2)⟩,
   ⟨scale a (Y 2 0), scale b (Y 2 1), scale c (Y 2 2)⟩⟩

theorem mul_diag3 (a b c : Int) (Y : Mat3Oct) :
    Y * diag3 a b c = scaleCols3 a b c Y := by
  apply mat3_ext_fields <;>
    rw [mat3Mul_apply] <;>
    unfold diag3 scaleCols3 hermitian3 <;>
    simp [row3Get_zero, row3Get_one, row3Get_two, octCConj_zero] <;>
    repeat rw [oct_mul_scalar] <;>
    repeat rw [oct_scale_zero] <;>
    repeat rw [oct_add_zero2] <;>
    repeat rw [oct_zero_add2]

def diagCoeff3 (a b c : Int) (i : Fin 3) : Int :=
  match i.val with
  | 0 => a
  | 1 => b
  | _ => c

theorem jprod3_apply (A B : Mat3Oct) (i j : Fin 3) :
    (jprod2₃ A B) i j = (A*B) i j + (B*A) i j := by
  unfold jprod2₃
  rw [mat3Add_apply]

theorem jprod3_diag_entry (a b c : Int) (Y : Mat3Oct) (i j : Fin 3) :
    (jprod2₃ (diag3 a b c) Y) i j =
      scale (diagCoeff3 a b c i + diagCoeff3 a b c j) (Y i j) := by
  induction i using fin3_ind <;> induction j using fin3_ind <;>
    rw [jprod3_apply, diag3_mul, mul_diag3] <;>
    exact (oct_scale_add_scalar _ _ _).symm

theorem diag3_sq (a b c : Int) :
    diag3 a b c * diag3 a b c = diag3 (a*a) (b*b) (c*c) := by
  apply mat3_ext_fields <;>
    rw [mat3Mul_apply] <;>
    unfold diag3 hermitian3 <;>
    simp only [row3Get_zero, row3Get_one, row3Get_two, octCConj_zero] <;>
    repeat (first | rw [octScalar_mul2] | rw [int_mul_zero2] | rw [int_zero_mul2] | rw [oct_add_zero2] | rw [oct_zero_add2])

theorem oct_scale_cross_sub_self (u v : Int) (x : Oct) :
    scale (u*v) x - scale (v*u) x = octScalar 0 := by
  rw [int_mul_comm2 u v]
  exact oct_sub_self2 (scale (v*u) x)

theorem oct_diag_jordan_entry (x : Oct) (ci cj qi qj : Int) :
    (scale cj (scale (qi+qj) x) + scale ci (scale (qi+qj) x)) -
      (scale qi (scale (ci+cj) x) + scale qj (scale (ci+cj) x)) = octScalar 0 := by
  rw [← oct_scale_add_scalar cj ci (scale (qi+qj) x)]
  rw [int_add_comm2 cj ci]
  rw [oct_scale_mul]
  rw [← oct_scale_add_scalar qi qj (scale (ci+cj) x)]
  rw [oct_scale_mul]
  exact oct_scale_cross_sub_self (ci+cj) (qi+qj) x

theorem mat3_add_comm (A B : Mat3Oct) : A+B = B+A := by
  apply mat3_ext_pointwise
  intro i j
  rw [mat3Add_apply, mat3Add_apply, oct_add_comm2]

theorem jprod3_comm (A B : Mat3Oct) : jprod2₃ A B = jprod2₃ B A := by
  unfold jprod2₃
  exact mat3_add_comm (A*B) (B*A)

theorem j3_diag_offdiag_jordan_zero (a b c : Int) (Y : Mat3Oct) :
    jordanator3 (diag3 a b c) Y = zeroMat3 := by
  apply mat3_ext_fields <;>
    unfold jordanator3 <;>
    rw [mat3Sub_apply] <;>
    rw [diag3_sq] <;>
    rw [jprod3_apply] <;>
    rw [jprod3_apply] <;>
    rw [mul_diag3] <;>
    rw [diag3_mul] <;>
    rw [diag3_mul] <;>
    rw [mul_diag3] <;>
    simp only [scaleRows3, scaleCols3, zeroMat3, row3Get_zero, row3Get_one, row3Get_two] <;>
    rw [jprod3_comm Y (diag3 a b c)] <;>
    rw [jprod3_diag_entry (a*a) (b*b) (c*c) Y] <;>
    rw [jprod3_diag_entry a b c Y] <;>
    exact oct_diag_jordan_entry _ _ _ _ _

theorem j4_jordanator_other_zero :
    (jordanator4 X_w Y_w) 0 0 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 0 1 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 0 2 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 0 3 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 1 0 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 1 1 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 1 2 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 2 0 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 2 1 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 2 2 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 2 3 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 3 0 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 3 2 = octScalar 0 ∧
    (jordanator4 X_w Y_w) 3 3 = octScalar 0 := by
  repeat constructor

theorem j4_not_jordan : jordanator4 X_w Y_w ≠ zeroMat4 := by
  intro h
  have hc := congrArg (fun M : Mat4Oct => (M 1 3).c6) h
  change (-2 : Int) = 0 at hc
  nomatch hc

end

/-! ## Invariants on the Cartan section and the trace-zero diagonal plane -/

def w5Env : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n+1 => w5Env xs n

theorem w5_pow2 (x : Int) : x^2 = x*x := by
  cases x with
  | ofNat n => change Int.ofNat (1*n*n) = Int.ofNat (n*n); rw [Nat.one_mul]
  | negSucc n => change Int.ofNat (1*(n+1)*(n+1)) = Int.ofNat ((n+1)*(n+1)); rw [Nat.one_mul]

theorem w5_pow3 (x : Int) : x^3 = x*x*x := by
  cases x with
  | ofNat n => change Int.ofNat (1*n*n*n) = Int.ofNat (n*n*n); rw [Nat.one_mul]
  | negSucc n => change Int.negOfNat (1*(n+1)*(n+1)*(n+1)) = Int.negOfNat ((n+1)*(n+1)*(n+1)); rw [Nat.one_mul]

theorem w5_cancel_pos (n : Nat) (x : Int) (h : Int.ofNat (n+1)*x = 0) : x=0 := by
  cases x with
  | ofNat m => cases m with | zero => rfl | succ m => cases h
  | negSucc m => cases h

theorem w5_gap (n : Nat) {a b u v : Int} (h : u=v)
    (cert : Int.ofNat (n+1)*(a-b) = u-v) : a=b := by
  have hz := w5_cancel_pos n _ (cert.trans (int_sub_eq_zero_of_eq h))
  calc a = (a-b)+b := by exact cert_sound (RExpr.var 0) (((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 1)) (w5Env [a, b]) rfl
       _ = b := by rw [hz, int_zero_add2]

def p2 (x y z w : Int) := x*x+y*y+z*z+w*w
def p4 (x y z w : Int) := x*x*(x*x)+y*y*(y*y)+z*z*(z*z)+w*w*(w*w)
def e2sq (x y z w : Int) := x*x*(y*y+z*z+w*w)+y*y*(z*z+w*w)+z*z*(w*w)
def e3sq (x y z w : Int) := x*x*y*y*(z*z+w*w)+(x*x+y*y)*z*z*w*w
def J6 (x y z w : Int) := 6*e3sq x y z w - p2 x y z w * e2sq x y z w
def r4_2 (x y z w : Int) := (x+y+z+w, x+y-z-w, x-y+z-w, x-y-z+w)

abbrev Form4 := Int → Int → Int → Int → Int
structure SignInvariant (f : Form4) : Prop where
  sx : ∀ x y z w, f (-x) y z w = f x y z w
  sy : ∀ x y z w, f x (-y) z w = f x y z w
  sz : ∀ x y z w, f x y (-z) w = f x y z w
  sw : ∀ x y z w, f x y z (-w) = f x y z w
structure SwapInvariant (f : Form4) : Prop where
  s12 : ∀ x y z w, f y x z w = f x y z w
  s23 : ∀ x y z w, f x z y w = f x y z w
  s34 : ∀ x y z w, f x y w z = f x y z w

theorem J6_b4_invariant : SignInvariant J6 ∧ SwapInvariant J6 := by
  constructor
  · constructor
    · intro x y z w; unfold J6 p2 e2sq e3sq; exact cert_sound (((RExpr.lit 6).mul ((((((RExpr.var 0).neg.mul (RExpr.var 0).neg).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).neg.mul (RExpr.var 0).neg).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).neg.mul (RExpr.var 0).neg).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).neg.mul (RExpr.var 0).neg).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (w5Env [x, y, z, w]) rfl
    · intro x y z w; unfold J6 p2 e2sq e3sq; exact cert_sound (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1).neg).mul (RExpr.var 1).neg).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).neg.mul (RExpr.var 1).neg)).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).neg.mul (RExpr.var 1).neg)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).neg.mul (RExpr.var 1).neg).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).neg.mul (RExpr.var 1).neg).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (w5Env [x, y, z, w]) rfl
    · intro x y z w; unfold J6 p2 e2sq e3sq; exact cert_sound (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).neg.mul (RExpr.var 2).neg).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2).neg).mul (RExpr.var 2).neg).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).neg.mul (RExpr.var 2).neg)).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).neg.mul (RExpr.var 2).neg)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).neg.mul (RExpr.var 2).neg).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).neg.mul (RExpr.var 2).neg).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (w5Env [x, y, z, w]) rfl
    · intro x y z w; unfold J6 p2 e2sq e3sq; exact cert_sound (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).neg.mul (RExpr.var 3).neg))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3).neg).mul (RExpr.var 3).neg))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).neg.mul (RExpr.var 3).neg)).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).neg.mul (RExpr.var 3).neg))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).neg.mul (RExpr.var 3).neg)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).neg.mul (RExpr.var 3).neg)))).neg) (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (w5Env [x, y, z, w]) rfl
  · constructor
    · intro x y z w; unfold J6 p2 e2sq e3sq; exact cert_sound (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (((RExpr.lit 6).mul ((((((RExpr.var 1).mul (RExpr.var 1)).mul (RExpr.var 0)).mul (RExpr.var 0)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 0).mul (RExpr.var 0))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 0).mul (RExpr.var 0))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 1).mul (RExpr.var 1)).mul ((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 0).mul (RExpr.var 0)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (w5Env [y, x, z, w]) rfl
    · intro x y z w; unfold J6 p2 e2sq e3sq; exact cert_sound (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 2).mul (RExpr.var 2))).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul (((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (w5Env [x, z, y, w]) rfl
    · intro x y z w; unfold J6 p2 e2sq e3sq; exact cert_sound (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg) (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 3).mul (RExpr.var 3)).add ((RExpr.var 2).mul (RExpr.var 2)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 3)).mul (RExpr.var 3)).mul (RExpr.var 2)).mul (RExpr.var 2)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 3).mul (RExpr.var 3))).add ((RExpr.var 2).mul (RExpr.var 2))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 3).mul (RExpr.var 3))).add ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 3).mul (RExpr.var 3)).add ((RExpr.var 2).mul (RExpr.var 2))))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 2).mul (RExpr.var 2))))).neg) (w5Env [x, y, w, z]) rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem J6_r4_2 (x y z w : Int) :
    let t := r4_2 x y z w
    J6 t.1 t.2.1 t.2.2.1 t.2.2.2 = 64 * J6 x y z w := by
  dsimp only [r4_2, J6, e3sq, p2, e2sq]; exact cert_sound (((RExpr.lit 6).mul (((((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3))).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg)).mul ((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).add (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3))))).add ((((((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3))).add (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg))).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3))).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3))))).add (((((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3))).add (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg))).add (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg))).add (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)))).mul ((((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3))).mul (((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg)).add (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg))).add (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3))))).add ((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg)).mul ((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).add (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)))))).add ((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)))))).neg) ((RExpr.lit 64).mul (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg)) (w5Env [x, y, z, w]) rfl

theorem J6_separates_orbits :
    J6 2 0 0 0 = 0 ∧ J6 1 1 1 1 = 0 ∧ J6 2 2 0 0 = -128 ∧
    J6 2 0 0 0 * (p2 2 2 0 0)^3 ≠ J6 2 2 0 0 * (p2 2 0 0 0)^3 :=
  ⟨rfl, rfl, rfl, by decide⟩

theorem b4_p4_invariant_and_separates :
    SignInvariant p4 ∧ SwapInvariant p4 ∧ p2 2 0 0 0 = 4 ∧ p2 1 1 1 1 = 4 ∧
    p4 2 0 0 0 = 16 ∧ p4 1 1 1 1 = 4 ∧ p4 2 0 0 0 ≠ p4 1 1 1 1 := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, by decide⟩
  · constructor
    · intro x y z w; unfold p4; exact cert_sound ((((((RExpr.var 0).neg.mul (RExpr.var 0).neg).mul ((RExpr.var 0).neg.mul (RExpr.var 0).neg)).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) (w5Env [x, y, z, w]) rfl
    · intro x y z w; unfold p4; exact cert_sound ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).neg.mul (RExpr.var 1).neg).mul ((RExpr.var 1).neg.mul (RExpr.var 1).neg))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) (w5Env [x, y, z, w]) rfl
    · intro x y z w; unfold p4; exact cert_sound ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 2).neg.mul (RExpr.var 2).neg).mul ((RExpr.var 2).neg.mul (RExpr.var 2).neg))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) (w5Env [x, y, z, w]) rfl
    · intro x y z w; unfold p4; exact cert_sound ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).neg.mul (RExpr.var 3).neg).mul ((RExpr.var 3).neg.mul (RExpr.var 3).neg))) ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) (w5Env [x, y, z, w]) rfl
  · constructor
    · intro x y z w; unfold p4; exact cert_sound ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) ((((((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1))).add (((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) (w5Env [y, x, z, w]) rfl
    · intro x y z w; unfold p4; exact cert_sound ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) (w5Env [x, z, y, w]) rfl
    · intro x y z w; unfold p4; exact cert_sound ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))) ((((((RExpr.var 0).mul (RExpr.var 0)).mul ((RExpr.var 0).mul (RExpr.var 0))).add (((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))) (w5Env [x, y, w, z]) rfl

-- The twelve antipodal pairs of doubled short roots: four axes and eight corners.
def shortPairSum (f : Int → Int) (x y z w : Int) : Int :=
  2*(f (2*x)+f (2*y)+f (2*z)+f (2*w)+
    f (x+y+z+w)+f (x+y+z-w)+f (x+y-z+w)+f (x+y-z-w)+
    f (x-y+z+w)+f (x-y+z-w)+f (x-y-z+w)+f (x-y-z-w))

/-- Exact fixed-denominator units. The moments use denominators 16 and 64,
    respectively; the unit-root sixth moment at (1,0,0,0) is 9/4, not an Int. -/
structure RootMoment (den : Nat) where
  numerator : Int
def RootMoment.ofInt {den : Nat} (n : Int) : RootMoment den := ⟨(den : Int)*n⟩
instance : HMul Int (RootMoment d) (RootMoment d) := ⟨fun k t => ⟨k*t.numerator⟩⟩
instance : Sub (RootMoment d) := ⟨fun a b => ⟨a.numerator-b.numerator⟩⟩
def sumShort4 (x y z w : Int) : RootMoment 16 := ⟨shortPairSum (fun t => t*t*(t*t)) x y z w⟩
def sumShort6 (x y z w : Int) : RootMoment 64 := ⟨shortPairSum (fun t => t*t*(t*t)*(t*t)) x y z w⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem sumShort4_isotropic (x y z w : Int) :
    sumShort4 x y z w = RootMoment.ofInt (3*(p2 x y z w)^2) := by
  refine congrArg RootMoment.mk ?_
  change shortPairSum (fun t => t*t*(t*t)) x y z w = 16*(3*(p2 x y z w)^2)
  rw [w5_pow2]; dsimp only [shortPairSum, p2]; exact cert_sound ((RExpr.lit 2).mul (((((((((((((((RExpr.lit 2).mul (RExpr.var 0)).mul ((RExpr.lit 2).mul (RExpr.var 0))).mul (((RExpr.lit 2).mul (RExpr.var 0)).mul ((RExpr.lit 2).mul (RExpr.var 0)))).add ((((RExpr.lit 2).mul (RExpr.var 1)).mul ((RExpr.lit 2).mul (RExpr.var 1))).mul (((RExpr.lit 2).mul (RExpr.var 1)).mul ((RExpr.lit 2).mul (RExpr.var 1))))).add ((((RExpr.lit 2).mul (RExpr.var 2)).mul ((RExpr.lit 2).mul (RExpr.var 2))).mul (((RExpr.lit 2).mul (RExpr.var 2)).mul ((RExpr.lit 2).mul (RExpr.var 2))))).add ((((RExpr.lit 2).mul (RExpr.var 3)).mul ((RExpr.lit 2).mul (RExpr.var 3))).mul (((RExpr.lit 2).mul (RExpr.var 3)).mul ((RExpr.lit 2).mul (RExpr.var 3))))).add ((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3))).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3))))).add ((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3).neg)).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3).neg)))).add ((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3))).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3))))).add ((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg)).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg)))).add ((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3))).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3))))).add ((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)))).add ((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3))).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3))))).add ((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3).neg)).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3).neg))))) ((RExpr.lit 16).mul ((RExpr.lit 3).mul ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))))) (w5Env [x, y, z, w]) rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem sumShort6_identity (x y z w : Int) :
    (4 : Int) * sumShort6 x y z w - RootMoment.ofInt (9*(p2 x y z w)^3) =
      RootMoment.ofInt (12*J6 x y z w) := by
  refine congrArg RootMoment.mk ?_
  change 4*shortPairSum (fun t => t*t*(t*t)*(t*t)) x y z w -
    64*(9*(p2 x y z w)^3) = 64*(12*J6 x y z w)
  rw [w5_pow3]; dsimp only [shortPairSum, J6, p2, e2sq, e3sq]; exact cert_sound (((RExpr.lit 4).mul ((RExpr.lit 2).mul ((((((((((((((((RExpr.lit 2).mul (RExpr.var 0)).mul ((RExpr.lit 2).mul (RExpr.var 0))).mul (((RExpr.lit 2).mul (RExpr.var 0)).mul ((RExpr.lit 2).mul (RExpr.var 0)))).mul (((RExpr.lit 2).mul (RExpr.var 0)).mul ((RExpr.lit 2).mul (RExpr.var 0)))).add (((((RExpr.lit 2).mul (RExpr.var 1)).mul ((RExpr.lit 2).mul (RExpr.var 1))).mul (((RExpr.lit 2).mul (RExpr.var 1)).mul ((RExpr.lit 2).mul (RExpr.var 1)))).mul (((RExpr.lit 2).mul (RExpr.var 1)).mul ((RExpr.lit 2).mul (RExpr.var 1))))).add (((((RExpr.lit 2).mul (RExpr.var 2)).mul ((RExpr.lit 2).mul (RExpr.var 2))).mul (((RExpr.lit 2).mul (RExpr.var 2)).mul ((RExpr.lit 2).mul (RExpr.var 2)))).mul (((RExpr.lit 2).mul (RExpr.var 2)).mul ((RExpr.lit 2).mul (RExpr.var 2))))).add (((((RExpr.lit 2).mul (RExpr.var 3)).mul ((RExpr.lit 2).mul (RExpr.var 3))).mul (((RExpr.lit 2).mul (RExpr.var 3)).mul ((RExpr.lit 2).mul (RExpr.var 3)))).mul (((RExpr.lit 2).mul (RExpr.var 3)).mul ((RExpr.lit 2).mul (RExpr.var 3))))).add (((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3))).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)))).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3))))).add (((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3).neg)).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3).neg))).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3).neg)))).add (((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3))).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3)))).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3))))).add (((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg)).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg))).mul (((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg)))).add (((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3))).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3)))).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3))))).add (((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg))).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)))).add (((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3))).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)))).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3)).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3))))).add (((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3).neg)).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3).neg))).mul (((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3).neg).mul ((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2).neg).add (RExpr.var 3).neg)))))).add ((RExpr.lit 64).mul ((RExpr.lit 9).mul (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).mul (((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))))).neg) ((RExpr.lit 64).mul ((RExpr.lit 12).mul (((RExpr.lit 6).mul ((((((RExpr.var 0).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)))).add ((((((RExpr.var 0).mul (RExpr.var 0)).add ((RExpr.var 1).mul (RExpr.var 1))).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).mul (((((RExpr.var 0).mul (RExpr.var 0)).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 1).mul (RExpr.var 1)).mul (((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 3).mul (RExpr.var 3))))).neg))) (w5Env [x, y, z, w]) rfl

structure Quadratic4Coeffs where
  c2000 : Int
  c1100 : Int
  c1010 : Int
  c1001 : Int
  c0200 : Int
  c0110 : Int
  c0101 : Int
  c0020 : Int
  c0011 : Int
  c0002 : Int

def quadratic4 (q : Quadratic4Coeffs) (x y z w : Int) : Int :=
  q.c2000*x*x +
  q.c1100*x*y +
  q.c1010*x*z +
  q.c1001*x*w +
  q.c0200*y*y +
  q.c0110*y*z +
  q.c0101*y*w +
  q.c0020*z*z +
  q.c0011*z*w +
  q.c0002*w*w

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Coefficients recovered from signed and permuted integer evaluations. -/
theorem quadratic4_coefficients (q : Quadratic4Coeffs)
    (sg : SignInvariant (quadratic4 q)) (sw : SwapInvariant (quadratic4 q)) :
    q.c1100 = 0 ∧
    q.c1010 = 0 ∧
    q.c1001 = 0 ∧
    q.c0200 = q.c2000 ∧
    q.c0110 = 0 ∧
    q.c0101 = 0 ∧
    q.c0020 = q.c2000 ∧
    q.c0011 = 0 ∧
    q.c0002 = q.c2000 := by
  have h0 : -2*q.c0011 = 0 := calc
    _ = quadratic4 q 0 0 (-1) 1 - quadratic4 q 0 0 1 1 := by unfold quadratic4; exact cert_sound ((RExpr.lit (-2)).mul (RExpr.var 0)) (((((((((((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((((((((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0011, q.c2000, q.c1100, q.c1010, q.c1001, q.c0200, q.c0110, q.c0101, q.c0020, q.c0002]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sz 0 0 1 1)
  have h1 : -2*q.c0101 = 0 := calc
    _ = quadratic4 q 0 (-1) 0 1 - quadratic4 q 0 1 0 1 := by unfold quadratic4; exact cert_sound ((RExpr.lit (-2)).mul (RExpr.var 0)) (((((((((((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((((((((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0101, q.c2000, q.c1100, q.c1010, q.c1001, q.c0200, q.c0110, q.c0020, q.c0011, q.c0002]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sy 0 1 0 1)
  have h2 : -2*q.c0110 = 0 := calc
    _ = quadratic4 q 0 (-1) 1 0 - quadratic4 q 0 1 1 0 := by unfold quadratic4; exact cert_sound ((RExpr.lit (-2)).mul (RExpr.var 0)) (((((((((((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((((((((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c0110, q.c2000, q.c1100, q.c1010, q.c1001, q.c0200, q.c0101, q.c0020, q.c0011, q.c0002]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sy 0 1 1 0)
  have h3 : -2*q.c1001 = 0 := calc
    _ = quadratic4 q (-1) 0 0 1 - quadratic4 q 1 0 0 1 := by unfold quadratic4; exact cert_sound ((RExpr.lit (-2)).mul (RExpr.var 0)) (((((((((((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((((((((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c1001, q.c2000, q.c1100, q.c1010, q.c0200, q.c0110, q.c0101, q.c0020, q.c0011, q.c0002]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 0 0 1)
  have h4 : -2*q.c1010 = 0 := calc
    _ = quadratic4 q (-1) 0 1 0 - quadratic4 q 1 0 1 0 := by unfold quadratic4; exact cert_sound ((RExpr.lit (-2)).mul (RExpr.var 0)) (((((((((((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((((((((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c1010, q.c2000, q.c1100, q.c1001, q.c0200, q.c0110, q.c0101, q.c0020, q.c0011, q.c0002]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 0 1 0)
  have h5 : -2*q.c1100 = 0 := calc
    _ = quadratic4 q (-1) 1 0 0 - quadratic4 q 1 1 0 0 := by unfold quadratic4; exact cert_sound ((RExpr.lit (-2)).mul (RExpr.var 0)) (((((((((((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((((((((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c1100, q.c2000, q.c1010, q.c1001, q.c0200, q.c0110, q.c0101, q.c0020, q.c0011, q.c0002]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 1 0 0)
  have h6 : q.c0020 - q.c0002 = 0 := calc
    _ = quadratic4 q 0 0 1 0 - quadratic4 q 0 0 0 1 := by unfold quadratic4; exact cert_sound ((RExpr.var 0).add (RExpr.var 1).neg) (((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0020, q.c0002, q.c2000, q.c1100, q.c1010, q.c1001, q.c0200, q.c0110, q.c0101, q.c0011]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s34 0 0 0 1)
  have h7 : q.c0200 - q.c0020 = 0 := calc
    _ = quadratic4 q 0 1 0 0 - quadratic4 q 0 0 1 0 := by unfold quadratic4; exact cert_sound ((RExpr.var 0).add (RExpr.var 1).neg) (((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c0200, q.c0020, q.c2000, q.c1100, q.c1010, q.c1001, q.c0110, q.c0101, q.c0011, q.c0002]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s23 0 0 1 0)
  have h8 : q.c2000 - q.c0200 = 0 := calc
    _ = quadratic4 q 1 0 0 0 - quadratic4 q 0 1 0 0 := by unfold quadratic4; exact cert_sound ((RExpr.var 0).add (RExpr.var 1).neg) (((((((((((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((((((((((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c2000, q.c0200, q.c1100, q.c1010, q.c1001, q.c0110, q.c0101, q.c0020, q.c0011, q.c0002]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s12 0 1 0 0)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply w5_gap 1 (show -(-2*q.c1100) = (0 : Int) by rw [h5] <;> rfl)
    change 2*(q.c1100-(0)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) (((RExpr.lit (-2)).mul (RExpr.var 0)).neg.add (RExpr.lit 0).neg) (w5Env [q.c1100]) rfl
  · apply w5_gap 1 (show -(-2*q.c1010) = (0 : Int) by rw [h4] <;> rfl)
    change 2*(q.c1010-(0)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) (((RExpr.lit (-2)).mul (RExpr.var 0)).neg.add (RExpr.lit 0).neg) (w5Env [q.c1010]) rfl
  · apply w5_gap 1 (show -(-2*q.c1001) = (0 : Int) by rw [h3] <;> rfl)
    change 2*(q.c1001-(0)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) (((RExpr.lit (-2)).mul (RExpr.var 0)).neg.add (RExpr.lit 0).neg) (w5Env [q.c1001]) rfl
  · apply w5_gap 0 (show -(q.c2000 - q.c0200) = (0 : Int) by rw [h8] <;> rfl)
    change 1*(q.c0200-(q.c2000)) = _; exact cert_sound ((RExpr.lit 1).mul ((RExpr.var 0).add (RExpr.var 1).neg)) (((RExpr.var 1).add (RExpr.var 0).neg).neg.add (RExpr.lit 0).neg) (w5Env [q.c0200, q.c2000]) rfl
  · apply w5_gap 1 (show -(-2*q.c0110) = (0 : Int) by rw [h2] <;> rfl)
    change 2*(q.c0110-(0)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) (((RExpr.lit (-2)).mul (RExpr.var 0)).neg.add (RExpr.lit 0).neg) (w5Env [q.c0110]) rfl
  · apply w5_gap 1 (show -(-2*q.c0101) = (0 : Int) by rw [h1] <;> rfl)
    change 2*(q.c0101-(0)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) (((RExpr.lit (-2)).mul (RExpr.var 0)).neg.add (RExpr.lit 0).neg) (w5Env [q.c0101]) rfl
  · apply w5_gap 0 (show -(q.c0200 - q.c0020) - (q.c2000 - q.c0200) = (0 : Int) by rw [h7, h8] <;> rfl)
    change 1*(q.c0020-(q.c2000)) = _; exact cert_sound ((RExpr.lit 1).mul ((RExpr.var 0).add (RExpr.var 1).neg)) ((((RExpr.var 2).add (RExpr.var 0).neg).neg.add ((RExpr.var 1).add (RExpr.var 2).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c0020, q.c2000, q.c0200]) rfl
  · apply w5_gap 1 (show -(-2*q.c0011) = (0 : Int) by rw [h0] <;> rfl)
    change 2*(q.c0011-(0)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) (((RExpr.lit (-2)).mul (RExpr.var 0)).neg.add (RExpr.lit 0).neg) (w5Env [q.c0011]) rfl
  · apply w5_gap 0 (show -(q.c0020 - q.c0002) - (q.c0200 - q.c0020) - (q.c2000 - q.c0200) = (0 : Int) by rw [h6, h7, h8] <;> rfl)
    change 1*(q.c0002-(q.c2000)) = _; exact cert_sound ((RExpr.lit 1).mul ((RExpr.var 0).add (RExpr.var 1).neg)) (((((RExpr.var 2).add (RExpr.var 0).neg).neg.add ((RExpr.var 3).add (RExpr.var 2).neg).neg).add ((RExpr.var 1).add (RExpr.var 3).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c0002, q.c2000, q.c0020, q.c0200]) rfl

theorem b4_quadratic_isotropic (q : Quadratic4Coeffs)
    (sg : SignInvariant (quadratic4 q)) (sw : SwapInvariant (quadratic4 q)) (x y z w : Int) :
    quadratic4 q x y z w = q.c2000*p2 x y z w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := quadratic4_coefficients q sg sw
  unfold quadratic4; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  unfold p2; exact cert_sound ((((((((((((RExpr.var 0).mul (RExpr.var 1)).mul (RExpr.var 1)).add (((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 2))).add (((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 3))).add (((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 4))).add (((RExpr.var 0).mul (RExpr.var 2)).mul (RExpr.var 2))).add (((RExpr.lit 0).mul (RExpr.var 2)).mul (RExpr.var 3))).add (((RExpr.lit 0).mul (RExpr.var 2)).mul (RExpr.var 4))).add (((RExpr.var 0).mul (RExpr.var 3)).mul (RExpr.var 3))).add (((RExpr.lit 0).mul (RExpr.var 3)).mul (RExpr.var 4))).add (((RExpr.var 0).mul (RExpr.var 4)).mul (RExpr.var 4))) ((RExpr.var 0).mul (((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).add ((RExpr.var 4).mul (RExpr.var 4)))) (w5Env [q.c2000, x, y, z, w]) rfl

structure Quartic4Coeffs where
  c4000 : Int
  c3100 : Int
  c3010 : Int
  c3001 : Int
  c2200 : Int
  c2110 : Int
  c2101 : Int
  c2020 : Int
  c2011 : Int
  c2002 : Int
  c1300 : Int
  c1210 : Int
  c1201 : Int
  c1120 : Int
  c1111 : Int
  c1102 : Int
  c1030 : Int
  c1021 : Int
  c1012 : Int
  c1003 : Int
  c0400 : Int
  c0310 : Int
  c0301 : Int
  c0220 : Int
  c0211 : Int
  c0202 : Int
  c0130 : Int
  c0121 : Int
  c0112 : Int
  c0103 : Int
  c0040 : Int
  c0031 : Int
  c0022 : Int
  c0013 : Int
  c0004 : Int

def quartic4 (q : Quartic4Coeffs) (x y z w : Int) : Int :=
  q.c4000*x*x*x*x +
  q.c3100*x*x*x*y +
  q.c3010*x*x*x*z +
  q.c3001*x*x*x*w +
  q.c2200*x*x*y*y +
  q.c2110*x*x*y*z +
  q.c2101*x*x*y*w +
  q.c2020*x*x*z*z +
  q.c2011*x*x*z*w +
  q.c2002*x*x*w*w +
  q.c1300*x*y*y*y +
  q.c1210*x*y*y*z +
  q.c1201*x*y*y*w +
  q.c1120*x*y*z*z +
  q.c1111*x*y*z*w +
  q.c1102*x*y*w*w +
  q.c1030*x*z*z*z +
  q.c1021*x*z*z*w +
  q.c1012*x*z*w*w +
  q.c1003*x*w*w*w +
  q.c0400*y*y*y*y +
  q.c0310*y*y*y*z +
  q.c0301*y*y*y*w +
  q.c0220*y*y*z*z +
  q.c0211*y*y*z*w +
  q.c0202*y*y*w*w +
  q.c0130*y*z*z*z +
  q.c0121*y*z*z*w +
  q.c0112*y*z*w*w +
  q.c0103*y*w*w*w +
  q.c0040*z*z*z*z +
  q.c0031*z*z*z*w +
  q.c0022*z*z*w*w +
  q.c0013*z*w*w*w +
  q.c0004*w*w*w*w

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Coefficients recovered from signed and permuted integer evaluations. -/
theorem quartic4_coefficients (q : Quartic4Coeffs)
    (sg : SignInvariant (quartic4 q)) (sw : SwapInvariant (quartic4 q)) :
    q.c3100 = 0 ∧
    q.c3010 = 0 ∧
    q.c3001 = 0 ∧
    q.c2110 = 0 ∧
    q.c2101 = 0 ∧
    q.c2020 = q.c2200 ∧
    q.c2011 = 0 ∧
    q.c2002 = q.c2200 ∧
    q.c1300 = 0 ∧
    q.c1210 = 0 ∧
    q.c1201 = 0 ∧
    q.c1120 = 0 ∧
    q.c1111 = 0 ∧
    q.c1102 = 0 ∧
    q.c1030 = 0 ∧
    q.c1021 = 0 ∧
    q.c1012 = 0 ∧
    q.c1003 = 0 ∧
    q.c0400 = q.c4000 ∧
    q.c0310 = 0 ∧
    q.c0301 = 0 ∧
    q.c0220 = q.c2200 ∧
    q.c0211 = 0 ∧
    q.c0202 = q.c2200 ∧
    q.c0130 = 0 ∧
    q.c0121 = 0 ∧
    q.c0112 = 0 ∧
    q.c0103 = 0 ∧
    q.c0040 = q.c4000 ∧
    q.c0031 = 0 ∧
    q.c0022 = q.c2200 ∧
    q.c0013 = 0 ∧
    q.c0004 = q.c4000 := by
  have h0 : q.c0040 - q.c0004 = 0 := calc
    _ = quartic4 q 0 0 1 0 - quartic4 q 0 0 0 1 := by unfold quartic4; exact cert_sound ((RExpr.var 0).add (RExpr.var 1).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0040, q.c0004, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0031, q.c0022, q.c0013]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s34 0 0 0 1)
  have h1 : q.c0400 - q.c0040 = 0 := calc
    _ = quartic4 q 0 1 0 0 - quartic4 q 0 0 1 0 := by unfold quartic4; exact cert_sound ((RExpr.var 0).add (RExpr.var 1).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c0400, q.c0040, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s23 0 0 1 0)
  have h2 : q.c4000 - q.c0400 = 0 := calc
    _ = quartic4 q 1 0 0 0 - quartic4 q 0 1 0 0 := by unfold quartic4; exact cert_sound ((RExpr.var 0).add (RExpr.var 1).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c4000, q.c0400, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s12 0 1 0 0)
  have h3 : -2*q.c0031 - 2*q.c0013 = 0 := calc
    _ = quartic4 q 0 0 (-1) 1 - quartic4 q 0 0 1 1 := by unfold quartic4; exact cert_sound (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0031, q.c0013, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0022, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sz 0 0 1 1)
  have h4 : -2*q.c0301 - 2*q.c0103 = 0 := calc
    _ = quartic4 q 0 (-1) 0 1 - quartic4 q 0 1 0 1 := by unfold quartic4; exact cert_sound (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 23).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0301, q.c0103, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sy 0 1 0 1)
  have h5 : -2*q.c0310 - 2*q.c0130 = 0 := calc
    _ = quartic4 q 0 (-1) 1 0 - quartic4 q 0 1 1 0 := by unfold quartic4; exact cert_sound (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c0310, q.c0130, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0301, q.c0220, q.c0211, q.c0202, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sy 0 1 1 0)
  have h6 : -2*q.c3001 - 2*q.c1003 = 0 := calc
    _ = quartic4 q (-1) 0 0 1 - quartic4 q 1 0 0 1 := by unfold quartic4; exact cert_sound (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c3001, q.c1003, q.c4000, q.c3100, q.c3010, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 0 0 1)
  have h7 : -2*q.c3010 - 2*q.c1030 = 0 := calc
    _ = quartic4 q (-1) 0 1 0 - quartic4 q 1 0 1 0 := by unfold quartic4; exact cert_sound (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c3010, q.c1030, q.c4000, q.c3100, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 0 1 0)
  have h8 : -2*q.c3100 - 2*q.c1300 = 0 := calc
    _ = quartic4 q (-1) 1 0 0 - quartic4 q 1 1 0 0 := by unfold quartic4; exact cert_sound (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c3100, q.c1300, q.c4000, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 1 0 0)
  have h9 : -4*q.c0031 - 16*q.c0013 = 0 := calc
    _ = quartic4 q 0 0 (-1) 2 - quartic4 q 0 0 1 2 := by unfold quartic4; exact cert_sound (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 32).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 33).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 34).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 34).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).neg) (w5Env [q.c0031, q.c0013, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0022, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sz 0 0 1 2)
  have h10 : -4*q.c0301 - 16*q.c0103 = 0 := calc
    _ = quartic4 q 0 (-1) 0 2 - quartic4 q 0 1 0 2 := by unfold quartic4; exact cert_sound (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 22).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 23).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 24).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 26).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 27).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 29).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 34).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 34).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).neg) (w5Env [q.c0301, q.c0103, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sy 0 1 0 2)
  have h11 : -4*q.c0310 - 16*q.c0130 = 0 := calc
    _ = quartic4 q 0 (-1) 2 0 - quartic4 q 0 1 2 0 := by unfold quartic4; exact cert_sound (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 23).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 25).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 27).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 31).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 31).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c0310, q.c0130, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0301, q.c0220, q.c0211, q.c0202, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sy 0 1 2 0)
  have h12 : -4*q.c3001 - 16*q.c1003 = 0 := calc
    _ = quartic4 q (-1) 0 0 2 - quartic4 q 1 0 0 2 := by unfold quartic4; exact cert_sound (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 14).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 16).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 17).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 19).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 34).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 34).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).neg) (w5Env [q.c3001, q.c1003, q.c4000, q.c3100, q.c3010, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 0 0 2)
  have h13 : -4*q.c3010 - 16*q.c1030 = 0 := calc
    _ = quartic4 q (-1) 0 2 0 - quartic4 q 1 0 2 0 := by unfold quartic4; exact cert_sound (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 15).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 17).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 31).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 31).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c3010, q.c1030, q.c4000, q.c3100, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 0 2 0)
  have h14 : -4*q.c3100 - 16*q.c1300 = 0 := calc
    _ = quartic4 q (-1) 2 0 0 - quartic4 q 1 2 0 0 := by unfold quartic4; exact cert_sound (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit (-1))).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 21).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 21).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c3100, q.c1300, q.c4000, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 2 0 0)
  have h15 : -2*q.c0310 - 2*q.c0301 - 2*q.c0130 - 2*q.c0121 - 2*q.c0112 - 2*q.c0103 = 0 := calc
    _ = quartic4 q 0 (-1) 1 1 - quartic4 q 0 1 1 1 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0310, q.c0301, q.c0130, q.c0121, q.c0112, q.c0103, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0220, q.c0211, q.c0202, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sy 0 1 1 1)
  have h16 : -2*q.c0310 - 2*q.c0211 - 2*q.c0130 - 2*q.c0112 - 2*q.c0031 - 2*q.c0013 = 0 := calc
    _ = quartic4 q 0 1 (-1) 1 - quartic4 q 0 1 1 1 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0310, q.c0211, q.c0130, q.c0112, q.c0031, q.c0013, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0301, q.c0220, q.c0202, q.c0121, q.c0103, q.c0040, q.c0022, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sz 0 1 1 1)
  have h17 : -2*q.c0301 - 2*q.c0211 - 2*q.c0121 - 2*q.c0103 - 2*q.c0031 - 2*q.c0013 = 0 := calc
    _ = quartic4 q 0 1 1 (-1) - quartic4 q 0 1 1 1 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 34).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0301, q.c0211, q.c0121, q.c0103, q.c0031, q.c0013, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0220, q.c0202, q.c0130, q.c0112, q.c0040, q.c0022, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sw 0 1 1 1)
  have h18 : -2*q.c3010 - 2*q.c3001 - 2*q.c1030 - 2*q.c1021 - 2*q.c1012 - 2*q.c1003 = 0 := calc
    _ = quartic4 q (-1) 0 1 1 - quartic4 q 1 0 1 1 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c3010, q.c3001, q.c1030, q.c1021, q.c1012, q.c1003, q.c4000, q.c3100, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 0 1 1)
  have h19 : -2*q.c3010 - 2*q.c2011 - 2*q.c1030 - 2*q.c1012 - 2*q.c0031 - 2*q.c0013 = 0 := calc
    _ = quartic4 q 1 0 (-1) 1 - quartic4 q 1 0 1 1 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c3010, q.c2011, q.c1030, q.c1012, q.c0031, q.c0013, q.c4000, q.c3100, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1021, q.c1003, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0022, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sz 1 0 1 1)
  have h20 : -2*q.c3001 - 2*q.c2011 - 2*q.c1021 - 2*q.c1003 - 2*q.c0031 - 2*q.c0013 = 0 := calc
    _ = quartic4 q 1 0 1 (-1) - quartic4 q 1 0 1 1 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 34).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c3001, q.c2011, q.c1021, q.c1003, q.c0031, q.c0013, q.c4000, q.c3100, q.c3010, q.c2200, q.c2110, q.c2101, q.c2020, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1012, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0022, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sw 1 0 1 1)
  have h21 : -2*q.c3100 - 2*q.c3001 - 2*q.c1300 - 2*q.c1201 - 2*q.c1102 - 2*q.c1003 = 0 := calc
    _ = quartic4 q (-1) 1 0 1 - quartic4 q 1 1 0 1 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c3100, q.c3001, q.c1300, q.c1201, q.c1102, q.c1003, q.c4000, q.c3010, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1210, q.c1120, q.c1111, q.c1030, q.c1021, q.c1012, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 1 0 1)
  have h22 : -2*q.c3100 - 2*q.c2101 - 2*q.c1300 - 2*q.c1102 - 2*q.c0301 - 2*q.c0103 = 0 := calc
    _ = quartic4 q 1 (-1) 0 1 - quartic4 q 1 1 0 1 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 23).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c3100, q.c2101, q.c1300, q.c1102, q.c0301, q.c0103, q.c4000, q.c3010, q.c3001, q.c2200, q.c2110, q.c2020, q.c2011, q.c2002, q.c1210, q.c1201, q.c1120, q.c1111, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sy 1 1 0 1)
  have h23 : -2*q.c3001 - 2*q.c2101 - 2*q.c1201 - 2*q.c1003 - 2*q.c0301 - 2*q.c0103 = 0 := calc
    _ = quartic4 q 1 1 0 (-1) - quartic4 q 1 1 0 1 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 34).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c3001, q.c2101, q.c1201, q.c1003, q.c0301, q.c0103, q.c4000, q.c3100, q.c3010, q.c2200, q.c2110, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c0400, q.c0310, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sw 1 1 0 1)
  have h24 : -2*q.c3100 - 2*q.c3010 - 2*q.c1300 - 2*q.c1210 - 2*q.c1120 - 2*q.c1030 = 0 := calc
    _ = quartic4 q (-1) 1 1 0 - quartic4 q 1 1 1 0 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c3100, q.c3010, q.c1300, q.c1210, q.c1120, q.c1030, q.c4000, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1201, q.c1111, q.c1102, q.c1021, q.c1012, q.c1003, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 1 1 0)
  have h25 : -2*q.c3100 - 2*q.c2110 - 2*q.c1300 - 2*q.c1120 - 2*q.c0310 - 2*q.c0130 = 0 := calc
    _ = quartic4 q 1 (-1) 1 0 - quartic4 q 1 1 1 0 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c3100, q.c2110, q.c1300, q.c1120, q.c0310, q.c0130, q.c4000, q.c3010, q.c3001, q.c2200, q.c2101, q.c2020, q.c2011, q.c2002, q.c1210, q.c1201, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0301, q.c0220, q.c0211, q.c0202, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sy 1 1 1 0)
  have h26 : -2*q.c3010 - 2*q.c2110 - 2*q.c1210 - 2*q.c1030 - 2*q.c0310 - 2*q.c0130 = 0 := calc
    _ = quartic4 q 1 1 (-1) 0 - quartic4 q 1 1 1 0 := by unfold quartic4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 31).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c3010, q.c2110, q.c1210, q.c1030, q.c0310, q.c0130, q.c4000, q.c3100, q.c3001, q.c2200, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1201, q.c1120, q.c1111, q.c1102, q.c1021, q.c1012, q.c1003, q.c0400, q.c0301, q.c0220, q.c0211, q.c0202, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sz 1 1 1 0)
  have h27 : q.c0400 + q.c0301 + q.c0202 + q.c0103 - q.c0040 - q.c0031 - q.c0022 - q.c0013 = 0 := calc
    _ = quartic4 q 0 1 0 1 - quartic4 q 0 0 1 1 := by unfold quartic4; exact cert_sound ((((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).add (RExpr.var 4).neg).add (RExpr.var 5).neg).add (RExpr.var 6).neg).add (RExpr.var 7).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0400, q.c0301, q.c0202, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0310, q.c0220, q.c0211, q.c0130, q.c0121, q.c0112, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s23 0 0 1 1)
  have h28 : q.c0310 - q.c0301 + q.c0220 - q.c0202 + q.c0130 - q.c0103 + q.c0040 - q.c0004 = 0 := calc
    _ = quartic4 q 0 1 1 0 - quartic4 q 0 1 0 1 := by unfold quartic4; exact cert_sound ((((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).add (RExpr.var 4)).add (RExpr.var 5).neg).add (RExpr.var 6)).add (RExpr.var 7).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c0310, q.c0301, q.c0220, q.c0202, q.c0130, q.c0103, q.c0040, q.c0004, q.c4000, q.c3100, q.c3010, q.c3001, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c0400, q.c0211, q.c0121, q.c0112, q.c0031, q.c0022, q.c0013]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s34 0 1 0 1)
  have h29 : q.c4000 + q.c3001 + q.c2002 + q.c1003 - q.c0400 - q.c0301 - q.c0202 - q.c0103 = 0 := calc
    _ = quartic4 q 1 0 0 1 - quartic4 q 0 1 0 1 := by unfold quartic4; exact cert_sound ((((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).add (RExpr.var 4).neg).add (RExpr.var 5).neg).add (RExpr.var 6).neg).add (RExpr.var 7).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c4000, q.c3001, q.c2002, q.c1003, q.c0400, q.c0301, q.c0202, q.c0103, q.c3100, q.c3010, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c0310, q.c0220, q.c0211, q.c0130, q.c0121, q.c0112, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s12 0 1 0 1)
  have h30 : q.c4000 + q.c3010 + q.c2020 + q.c1030 - q.c0400 - q.c0310 - q.c0220 - q.c0130 = 0 := calc
    _ = quartic4 q 1 0 1 0 - quartic4 q 0 1 1 0 := by unfold quartic4; exact cert_sound ((((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).add (RExpr.var 4).neg).add (RExpr.var 5).neg).add (RExpr.var 6).neg).add (RExpr.var 7).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c4000, q.c3010, q.c2020, q.c1030, q.c0400, q.c0310, q.c0220, q.c0130, q.c3100, q.c3001, q.c2200, q.c2110, q.c2101, q.c2011, q.c2002, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1021, q.c1012, q.c1003, q.c0301, q.c0211, q.c0202, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s12 0 1 1 0)
  have h31 : q.c3100 - q.c3010 + q.c2200 - q.c2020 + q.c1300 - q.c1030 + q.c0400 - q.c0040 = 0 := calc
    _ = quartic4 q 1 1 0 0 - quartic4 q 1 0 1 0 := by unfold quartic4; exact cert_sound ((((((((RExpr.var 0).add (RExpr.var 1).neg).add (RExpr.var 2)).add (RExpr.var 3).neg).add (RExpr.var 4)).add (RExpr.var 5).neg).add (RExpr.var 6)).add (RExpr.var 7).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 31).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 22).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 24).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 26).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 27).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 29).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 30).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 34).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).neg) (w5Env [q.c3100, q.c3010, q.c2200, q.c2020, q.c1300, q.c1030, q.c0400, q.c0040, q.c4000, q.c3001, q.c2110, q.c2101, q.c2011, q.c2002, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1021, q.c1012, q.c1003, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s23 1 0 1 0)
  have h32 : -2*q.c3100 - 2*q.c3010 - 2*q.c3001 - 2*q.c1300 - 2*q.c1210 - 2*q.c1201 - 2*q.c1120 - 2*q.c1111 - 2*q.c1102 - 2*q.c1030 - 2*q.c1021 - 2*q.c1012 - 2*q.c1003 = 0 := calc
    _ = quartic4 q (-1) 1 1 1 - quartic4 q 1 1 1 1 := by unfold quartic4; exact cert_sound ((((((((((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).add ((RExpr.lit 2).mul (RExpr.var 9)).neg).add ((RExpr.lit 2).mul (RExpr.var 10)).neg).add ((RExpr.lit 2).mul (RExpr.var 11)).neg).add ((RExpr.lit 2).mul (RExpr.var 12)).neg) ((((((((((((((((((((((((((((((((((((((((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((((((((((((((((((((((((((((((((((((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 14).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 15).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 16).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 17).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 18).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 19).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 20).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 21).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 22).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 23).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 24).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 25).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 26).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 27).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 28).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 29).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 30).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 31).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 32).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 33).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 34).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).neg) (w5Env [q.c3100, q.c3010, q.c3001, q.c1300, q.c1210, q.c1201, q.c1120, q.c1111, q.c1102, q.c1030, q.c1021, q.c1012, q.c1003, q.c4000, q.c2200, q.c2110, q.c2101, q.c2020, q.c2011, q.c2002, q.c0400, q.c0310, q.c0301, q.c0220, q.c0211, q.c0202, q.c0130, q.c0121, q.c0112, q.c0103, q.c0040, q.c0031, q.c0022, q.c0013, q.c0004]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg.sx 1 1 1 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply w5_gap 11 (show -8*(-2*q.c3100 - 2*q.c1300) + (-4*q.c3100 - 16*q.c1300) = (0 : Int) by rw [h8, h14] <;> rfl)
    change 12*(q.c3100-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit (-8)).mul (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c3100, q.c1300]) rfl
  · apply w5_gap 11 (show -8*(-2*q.c3010 - 2*q.c1030) + (-4*q.c3010 - 16*q.c1030) = (0 : Int) by rw [h7, h13] <;> rfl)
    change 12*(q.c3010-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit (-8)).mul (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c3010, q.c1030]) rfl
  · apply w5_gap 11 (show -8*(-2*q.c3001 - 2*q.c1003) + (-4*q.c3001 - 16*q.c1003) = (0 : Int) by rw [h6, h12] <;> rfl)
    change 12*(q.c3001-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit (-8)).mul (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c3001, q.c1003]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c0310 - 2*q.c0130) + (-2*q.c3100 - 2*q.c3010 - 2*q.c1300 - 2*q.c1210 - 2*q.c1120 - 2*q.c1030) - (-2*q.c3100 - 2*q.c2110 - 2*q.c1300 - 2*q.c1120 - 2*q.c0310 - 2*q.c0130) - (-2*q.c3010 - 2*q.c2110 - 2*q.c1210 - 2*q.c1030 - 2*q.c0310 - 2*q.c0130) = (0 : Int) by rw [h5, h24, h25, h26] <;> rfl)
    change 4*(q.c2110-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c2110, q.c0310, q.c0130, q.c3100, q.c3010, q.c1300, q.c1210, q.c1120, q.c1030]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c0301 - 2*q.c0103) + (-2*q.c3100 - 2*q.c3001 - 2*q.c1300 - 2*q.c1201 - 2*q.c1102 - 2*q.c1003) - (-2*q.c3100 - 2*q.c2101 - 2*q.c1300 - 2*q.c1102 - 2*q.c0301 - 2*q.c0103) - (-2*q.c3001 - 2*q.c2101 - 2*q.c1201 - 2*q.c1003 - 2*q.c0301 - 2*q.c0103) = (0 : Int) by rw [h4, h21, h22, h23] <;> rfl)
    change 4*(q.c2101-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c2101, q.c0301, q.c0103, q.c3100, q.c3001, q.c1300, q.c1201, q.c1102, q.c1003]) rfl
  · apply w5_gap 1 (show 2*(q.c0400 - q.c0040) + (-2*q.c3010 - 2*q.c1030) - (-2*q.c3100 - 2*q.c1300) - 2*(q.c3100 - q.c3010 + q.c2200 - q.c2020 + q.c1300 - q.c1030 + q.c0400 - q.c0040) = (0 : Int) by rw [h1, h7, h8, h31] <;> rfl)
    change 2*(q.c2020-(q.c2200)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.var 1).neg)) ((((((RExpr.lit 2).mul ((RExpr.var 2).add (RExpr.var 3).neg)).add (((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 5)).neg)).add (((RExpr.lit (-2)).mul (RExpr.var 6)).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 6).add (RExpr.var 4).neg).add (RExpr.var 1)).add (RExpr.var 0).neg).add (RExpr.var 7)).add (RExpr.var 5).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).neg).add (RExpr.lit 0).neg) (w5Env [q.c2020, q.c2200, q.c0400, q.c0040, q.c3010, q.c1030, q.c3100, q.c1300]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c0031 - 2*q.c0013) + (-2*q.c3010 - 2*q.c3001 - 2*q.c1030 - 2*q.c1021 - 2*q.c1012 - 2*q.c1003) - (-2*q.c3010 - 2*q.c2011 - 2*q.c1030 - 2*q.c1012 - 2*q.c0031 - 2*q.c0013) - (-2*q.c3001 - 2*q.c2011 - 2*q.c1021 - 2*q.c1003 - 2*q.c0031 - 2*q.c0013) = (0 : Int) by rw [h3, h18, h19, h20] <;> rfl)
    change 4*(q.c2011-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c2011, q.c0031, q.c0013, q.c3010, q.c3001, q.c1030, q.c1021, q.c1012, q.c1003]) rfl
  · apply w5_gap 1 (show 2*(q.c0040 - q.c0004) + 2*(q.c0400 - q.c0040) + (-2*q.c3001 - 2*q.c1003) - (-2*q.c3100 - 2*q.c1300) - 2*(q.c0310 - q.c0301 + q.c0220 - q.c0202 + q.c0130 - q.c0103 + q.c0040 - q.c0004) + 2*(q.c4000 + q.c3001 + q.c2002 + q.c1003 - q.c0400 - q.c0301 - q.c0202 - q.c0103) - 2*(q.c4000 + q.c3010 + q.c2020 + q.c1030 - q.c0400 - q.c0310 - q.c0220 - q.c0130) - 2*(q.c3100 - q.c3010 + q.c2200 - q.c2020 + q.c1300 - q.c1030 + q.c0400 - q.c0040) = (0 : Int) by rw [h0, h1, h6, h8, h28, h29, h30, h31] <;> rfl)
    change 2*(q.c2002-(q.c2200)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.var 1).neg)) ((((((((((RExpr.lit 2).mul ((RExpr.var 2).add (RExpr.var 3).neg)).add ((RExpr.lit 2).mul ((RExpr.var 4).add (RExpr.var 2).neg))).add (((RExpr.lit (-2)).mul (RExpr.var 5)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg)).add (((RExpr.lit (-2)).mul (RExpr.var 7)).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 9).add (RExpr.var 10).neg).add (RExpr.var 11)).add (RExpr.var 12).neg).add (RExpr.var 13)).add (RExpr.var 14).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 15).add (RExpr.var 5)).add (RExpr.var 0)).add (RExpr.var 6)).add (RExpr.var 4).neg).add (RExpr.var 10).neg).add (RExpr.var 12).neg).add (RExpr.var 14).neg))).add ((RExpr.lit 2).mul ((((((((RExpr.var 15).add (RExpr.var 16)).add (RExpr.var 17)).add (RExpr.var 18)).add (RExpr.var 4).neg).add (RExpr.var 9).neg).add (RExpr.var 11).neg).add (RExpr.var 13).neg)).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 7).add (RExpr.var 16).neg).add (RExpr.var 1)).add (RExpr.var 17).neg).add (RExpr.var 8)).add (RExpr.var 18).neg).add (RExpr.var 4)).add (RExpr.var 2).neg)).neg).add (RExpr.lit 0).neg) (w5Env [q.c2002, q.c2200, q.c0040, q.c0004, q.c0400, q.c3001, q.c1003, q.c3100, q.c1300, q.c0310, q.c0301, q.c0220, q.c0202, q.c0130, q.c0103, q.c4000, q.c3010, q.c2020, q.c1030]) rfl
  · apply w5_gap 11 (show 2*(-2*q.c3100 - 2*q.c1300) - (-4*q.c3100 - 16*q.c1300) = (0 : Int) by rw [h8, h14] <;> rfl)
    change 12*(q.c1300-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 1)).add ((RExpr.lit 16).mul (RExpr.var 0)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c1300, q.c3100]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c3010 - 2*q.c1030) - (-2*q.c3100 - 2*q.c3010 - 2*q.c1300 - 2*q.c1210 - 2*q.c1120 - 2*q.c1030) + (-2*q.c3100 - 2*q.c2110 - 2*q.c1300 - 2*q.c1120 - 2*q.c0310 - 2*q.c0130) - (-2*q.c3010 - 2*q.c2110 - 2*q.c1210 - 2*q.c1030 - 2*q.c0310 - 2*q.c0130) = (0 : Int) by rw [h7, h24, h25, h26] <;> rfl)
    change 4*(q.c1210-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c1210, q.c3010, q.c1030, q.c3100, q.c1300, q.c1120, q.c2110, q.c0310, q.c0130]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c3001 - 2*q.c1003) - (-2*q.c3100 - 2*q.c3001 - 2*q.c1300 - 2*q.c1201 - 2*q.c1102 - 2*q.c1003) + (-2*q.c3100 - 2*q.c2101 - 2*q.c1300 - 2*q.c1102 - 2*q.c0301 - 2*q.c0103) - (-2*q.c3001 - 2*q.c2101 - 2*q.c1201 - 2*q.c1003 - 2*q.c0301 - 2*q.c0103) = (0 : Int) by rw [h6, h21, h22, h23] <;> rfl)
    change 4*(q.c1201-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c1201, q.c3001, q.c1003, q.c3100, q.c1300, q.c1102, q.c2101, q.c0301, q.c0103]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c3100 - 2*q.c1300) - (-2*q.c3100 - 2*q.c3010 - 2*q.c1300 - 2*q.c1210 - 2*q.c1120 - 2*q.c1030) - (-2*q.c3100 - 2*q.c2110 - 2*q.c1300 - 2*q.c1120 - 2*q.c0310 - 2*q.c0130) + (-2*q.c3010 - 2*q.c2110 - 2*q.c1210 - 2*q.c1030 - 2*q.c0310 - 2*q.c0130) = (0 : Int) by rw [h8, h24, h25, h26] <;> rfl)
    change 4*(q.c1120-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c1120, q.c3100, q.c1300, q.c3010, q.c1210, q.c1030, q.c2110, q.c0310, q.c0130]) rfl
  · apply w5_gap 1 (show -(-2*q.c3001 - 2*q.c1003) - (-2*q.c3010 - 2*q.c1030) - (-2*q.c3100 - 2*q.c1300) + (-2*q.c3010 - 2*q.c3001 - 2*q.c1030 - 2*q.c1021 - 2*q.c1012 - 2*q.c1003) + (-2*q.c3100 - 2*q.c3001 - 2*q.c1300 - 2*q.c1201 - 2*q.c1102 - 2*q.c1003) + (-2*q.c3100 - 2*q.c3010 - 2*q.c1300 - 2*q.c1210 - 2*q.c1120 - 2*q.c1030) - (-2*q.c3100 - 2*q.c3010 - 2*q.c3001 - 2*q.c1300 - 2*q.c1210 - 2*q.c1201 - 2*q.c1120 - 2*q.c1111 - 2*q.c1102 - 2*q.c1030 - 2*q.c1021 - 2*q.c1012 - 2*q.c1003) = (0 : Int) by rw [h6, h7, h8, h18, h21, h24, h32] <;> rfl)
    change 2*(q.c1111-(0)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg.add (((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).neg).add (((RExpr.lit (-2)).mul (RExpr.var 5)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 5)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 9)).neg).add ((RExpr.lit 2).mul (RExpr.var 10)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 5)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 11)).neg).add ((RExpr.lit 2).mul (RExpr.var 12)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg)).add ((((((((((((((RExpr.lit (-2)).mul (RExpr.var 5)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 11)).neg).add ((RExpr.lit 2).mul (RExpr.var 9)).neg).add ((RExpr.lit 2).mul (RExpr.var 12)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 10)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c1111, q.c3001, q.c1003, q.c3010, q.c1030, q.c3100, q.c1300, q.c1021, q.c1012, q.c1201, q.c1102, q.c1210, q.c1120]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c3100 - 2*q.c1300) - (-2*q.c3100 - 2*q.c3001 - 2*q.c1300 - 2*q.c1201 - 2*q.c1102 - 2*q.c1003) - (-2*q.c3100 - 2*q.c2101 - 2*q.c1300 - 2*q.c1102 - 2*q.c0301 - 2*q.c0103) + (-2*q.c3001 - 2*q.c2101 - 2*q.c1201 - 2*q.c1003 - 2*q.c0301 - 2*q.c0103) = (0 : Int) by rw [h8, h21, h22, h23] <;> rfl)
    change 4*(q.c1102-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c1102, q.c3100, q.c1300, q.c3001, q.c1201, q.c1003, q.c2101, q.c0301, q.c0103]) rfl
  · apply w5_gap 11 (show 2*(-2*q.c3010 - 2*q.c1030) - (-4*q.c3010 - 16*q.c1030) = (0 : Int) by rw [h7, h13] <;> rfl)
    change 12*(q.c1030-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 1)).add ((RExpr.lit 16).mul (RExpr.var 0)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c1030, q.c3010]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c3001 - 2*q.c1003) - (-2*q.c3010 - 2*q.c3001 - 2*q.c1030 - 2*q.c1021 - 2*q.c1012 - 2*q.c1003) + (-2*q.c3010 - 2*q.c2011 - 2*q.c1030 - 2*q.c1012 - 2*q.c0031 - 2*q.c0013) - (-2*q.c3001 - 2*q.c2011 - 2*q.c1021 - 2*q.c1003 - 2*q.c0031 - 2*q.c0013) = (0 : Int) by rw [h6, h18, h19, h20] <;> rfl)
    change 4*(q.c1021-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c1021, q.c3001, q.c1003, q.c3010, q.c1030, q.c1012, q.c2011, q.c0031, q.c0013]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c3010 - 2*q.c1030) - (-2*q.c3010 - 2*q.c3001 - 2*q.c1030 - 2*q.c1021 - 2*q.c1012 - 2*q.c1003) - (-2*q.c3010 - 2*q.c2011 - 2*q.c1030 - 2*q.c1012 - 2*q.c0031 - 2*q.c0013) + (-2*q.c3001 - 2*q.c2011 - 2*q.c1021 - 2*q.c1003 - 2*q.c0031 - 2*q.c0013) = (0 : Int) by rw [h7, h18, h19, h20] <;> rfl)
    change 4*(q.c1012-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c1012, q.c3010, q.c1030, q.c3001, q.c1021, q.c1003, q.c2011, q.c0031, q.c0013]) rfl
  · apply w5_gap 11 (show 2*(-2*q.c3001 - 2*q.c1003) - (-4*q.c3001 - 16*q.c1003) = (0 : Int) by rw [h6, h12] <;> rfl)
    change 12*(q.c1003-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 1)).add ((RExpr.lit 16).mul (RExpr.var 0)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c1003, q.c3001]) rfl
  · apply w5_gap 0 (show -(q.c4000 - q.c0400) = (0 : Int) by rw [h2] <;> rfl)
    change 1*(q.c0400-(q.c4000)) = _; exact cert_sound ((RExpr.lit 1).mul ((RExpr.var 0).add (RExpr.var 1).neg)) (((RExpr.var 1).add (RExpr.var 0).neg).neg.add (RExpr.lit 0).neg) (w5Env [q.c0400, q.c4000]) rfl
  · apply w5_gap 11 (show -8*(-2*q.c0310 - 2*q.c0130) + (-4*q.c0310 - 16*q.c0130) = (0 : Int) by rw [h5, h11] <;> rfl)
    change 12*(q.c0310-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit (-8)).mul (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c0310, q.c0130]) rfl
  · apply w5_gap 11 (show -8*(-2*q.c0301 - 2*q.c0103) + (-4*q.c0301 - 16*q.c0103) = (0 : Int) by rw [h4, h10] <;> rfl)
    change 12*(q.c0301-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit (-8)).mul (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c0301, q.c0103]) rfl
  · apply w5_gap 1 (show 2*(q.c0400 - q.c0040) + 2*(q.c4000 - q.c0400) + (-2*q.c0310 - 2*q.c0130) - (-2*q.c3100 - 2*q.c1300) - 2*(q.c4000 + q.c3010 + q.c2020 + q.c1030 - q.c0400 - q.c0310 - q.c0220 - q.c0130) - 2*(q.c3100 - q.c3010 + q.c2200 - q.c2020 + q.c1300 - q.c1030 + q.c0400 - q.c0040) = (0 : Int) by rw [h1, h2, h5, h8, h30, h31] <;> rfl)
    change 2*(q.c0220-(q.c2200)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.var 1).neg)) ((((((((RExpr.lit 2).mul ((RExpr.var 2).add (RExpr.var 3).neg)).add ((RExpr.lit 2).mul ((RExpr.var 4).add (RExpr.var 2).neg))).add (((RExpr.lit (-2)).mul (RExpr.var 5)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg)).add (((RExpr.lit (-2)).mul (RExpr.var 7)).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 4).add (RExpr.var 9)).add (RExpr.var 10)).add (RExpr.var 11)).add (RExpr.var 2).neg).add (RExpr.var 5).neg).add (RExpr.var 0).neg).add (RExpr.var 6).neg)).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 7).add (RExpr.var 9).neg).add (RExpr.var 1)).add (RExpr.var 10).neg).add (RExpr.var 8)).add (RExpr.var 11).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).neg).add (RExpr.lit 0).neg) (w5Env [q.c0220, q.c2200, q.c0400, q.c0040, q.c4000, q.c0310, q.c0130, q.c3100, q.c1300, q.c3010, q.c2020, q.c1030]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c0031 - 2*q.c0013) + (-2*q.c0310 - 2*q.c0301 - 2*q.c0130 - 2*q.c0121 - 2*q.c0112 - 2*q.c0103) - (-2*q.c0310 - 2*q.c0211 - 2*q.c0130 - 2*q.c0112 - 2*q.c0031 - 2*q.c0013) - (-2*q.c0301 - 2*q.c0211 - 2*q.c0121 - 2*q.c0103 - 2*q.c0031 - 2*q.c0013) = (0 : Int) by rw [h3, h15, h16, h17] <;> rfl)
    change 4*(q.c0211-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c0211, q.c0031, q.c0013, q.c0310, q.c0301, q.c0130, q.c0121, q.c0112, q.c0103]) rfl
  · apply w5_gap 1 (show 2*(q.c0040 - q.c0004) + 2*(q.c0400 - q.c0040) + 2*(q.c4000 - q.c0400) + (-2*q.c0301 - 2*q.c0103) - (-2*q.c3100 - 2*q.c1300) - 2*(q.c0310 - q.c0301 + q.c0220 - q.c0202 + q.c0130 - q.c0103 + q.c0040 - q.c0004) - 2*(q.c4000 + q.c3010 + q.c2020 + q.c1030 - q.c0400 - q.c0310 - q.c0220 - q.c0130) - 2*(q.c3100 - q.c3010 + q.c2200 - q.c2020 + q.c1300 - q.c1030 + q.c0400 - q.c0040) = (0 : Int) by rw [h0, h1, h2, h4, h8, h28, h30, h31] <;> rfl)
    change 2*(q.c0202-(q.c2200)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.var 1).neg)) ((((((((((RExpr.lit 2).mul ((RExpr.var 2).add (RExpr.var 3).neg)).add ((RExpr.lit 2).mul ((RExpr.var 4).add (RExpr.var 2).neg))).add ((RExpr.lit 2).mul ((RExpr.var 5).add (RExpr.var 4).neg))).add (((RExpr.lit (-2)).mul (RExpr.var 6)).add ((RExpr.lit 2).mul (RExpr.var 7)).neg)).add (((RExpr.lit (-2)).mul (RExpr.var 8)).add ((RExpr.lit 2).mul (RExpr.var 9)).neg).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 10).add (RExpr.var 6).neg).add (RExpr.var 11)).add (RExpr.var 0).neg).add (RExpr.var 12)).add (RExpr.var 7).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 5).add (RExpr.var 13)).add (RExpr.var 14)).add (RExpr.var 15)).add (RExpr.var 4).neg).add (RExpr.var 10).neg).add (RExpr.var 11).neg).add (RExpr.var 12).neg)).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 8).add (RExpr.var 13).neg).add (RExpr.var 1)).add (RExpr.var 14).neg).add (RExpr.var 9)).add (RExpr.var 15).neg).add (RExpr.var 4)).add (RExpr.var 2).neg)).neg).add (RExpr.lit 0).neg) (w5Env [q.c0202, q.c2200, q.c0040, q.c0004, q.c0400, q.c4000, q.c0301, q.c0103, q.c3100, q.c1300, q.c0310, q.c0220, q.c0130, q.c3010, q.c2020, q.c1030]) rfl
  · apply w5_gap 11 (show 2*(-2*q.c0310 - 2*q.c0130) - (-4*q.c0310 - 16*q.c0130) = (0 : Int) by rw [h5, h11] <;> rfl)
    change 12*(q.c0130-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 1)).add ((RExpr.lit 16).mul (RExpr.var 0)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c0130, q.c0310]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c0301 - 2*q.c0103) - (-2*q.c0310 - 2*q.c0301 - 2*q.c0130 - 2*q.c0121 - 2*q.c0112 - 2*q.c0103) + (-2*q.c0310 - 2*q.c0211 - 2*q.c0130 - 2*q.c0112 - 2*q.c0031 - 2*q.c0013) - (-2*q.c0301 - 2*q.c0211 - 2*q.c0121 - 2*q.c0103 - 2*q.c0031 - 2*q.c0013) = (0 : Int) by rw [h4, h15, h16, h17] <;> rfl)
    change 4*(q.c0121-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c0121, q.c0301, q.c0103, q.c0310, q.c0130, q.c0112, q.c0211, q.c0031, q.c0013]) rfl
  · apply w5_gap 3 (show 2*(-2*q.c0310 - 2*q.c0130) - (-2*q.c0310 - 2*q.c0301 - 2*q.c0130 - 2*q.c0121 - 2*q.c0112 - 2*q.c0103) - (-2*q.c0310 - 2*q.c0211 - 2*q.c0130 - 2*q.c0112 - 2*q.c0031 - 2*q.c0013) + (-2*q.c0301 - 2*q.c0211 - 2*q.c0121 - 2*q.c0103 - 2*q.c0031 - 2*q.c0013) = (0 : Int) by rw [h5, h15, h16, h17] <;> rfl)
    change 4*(q.c0112-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 8)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c0112, q.c0310, q.c0130, q.c0301, q.c0121, q.c0103, q.c0211, q.c0031, q.c0013]) rfl
  · apply w5_gap 11 (show 2*(-2*q.c0301 - 2*q.c0103) - (-4*q.c0301 - 16*q.c0103) = (0 : Int) by rw [h4, h10] <;> rfl)
    change 12*(q.c0103-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 1)).add ((RExpr.lit 16).mul (RExpr.var 0)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c0103, q.c0301]) rfl
  · apply w5_gap 0 (show -(q.c0400 - q.c0040) - (q.c4000 - q.c0400) = (0 : Int) by rw [h1, h2] <;> rfl)
    change 1*(q.c0040-(q.c4000)) = _; exact cert_sound ((RExpr.lit 1).mul ((RExpr.var 0).add (RExpr.var 1).neg)) ((((RExpr.var 2).add (RExpr.var 0).neg).neg.add ((RExpr.var 1).add (RExpr.var 2).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c0040, q.c4000, q.c0400]) rfl
  · apply w5_gap 11 (show -8*(-2*q.c0031 - 2*q.c0013) + (-4*q.c0031 - 16*q.c0013) = (0 : Int) by rw [h3, h9] <;> rfl)
    change 12*(q.c0031-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit (-8)).mul (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c0031, q.c0013]) rfl
  · apply w5_gap 1 (show 2*(q.c0040 - q.c0004) + 4*(q.c0400 - q.c0040) + 2*(q.c4000 - q.c0400) + (-2*q.c0031 - 2*q.c0013) - (-2*q.c3100 - 2*q.c1300) - 2*(q.c0400 + q.c0301 + q.c0202 + q.c0103 - q.c0040 - q.c0031 - q.c0022 - q.c0013) - 2*(q.c0310 - q.c0301 + q.c0220 - q.c0202 + q.c0130 - q.c0103 + q.c0040 - q.c0004) - 2*(q.c4000 + q.c3010 + q.c2020 + q.c1030 - q.c0400 - q.c0310 - q.c0220 - q.c0130) - 2*(q.c3100 - q.c3010 + q.c2200 - q.c2020 + q.c1300 - q.c1030 + q.c0400 - q.c0040) = (0 : Int) by rw [h0, h1, h2, h3, h8, h27, h28, h30, h31] <;> rfl)
    change 2*(q.c0022-(q.c2200)) = _; exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.var 1).neg)) (((((((((((RExpr.lit 2).mul ((RExpr.var 2).add (RExpr.var 3).neg)).add ((RExpr.lit 4).mul ((RExpr.var 4).add (RExpr.var 2).neg))).add ((RExpr.lit 2).mul ((RExpr.var 5).add (RExpr.var 4).neg))).add (((RExpr.lit (-2)).mul (RExpr.var 6)).add ((RExpr.lit 2).mul (RExpr.var 7)).neg)).add (((RExpr.lit (-2)).mul (RExpr.var 8)).add ((RExpr.lit 2).mul (RExpr.var 9)).neg).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 4).add (RExpr.var 10)).add (RExpr.var 11)).add (RExpr.var 12)).add (RExpr.var 2).neg).add (RExpr.var 6).neg).add (RExpr.var 0).neg).add (RExpr.var 7).neg)).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 13).add (RExpr.var 10).neg).add (RExpr.var 14)).add (RExpr.var 11).neg).add (RExpr.var 15)).add (RExpr.var 12).neg).add (RExpr.var 2)).add (RExpr.var 3).neg)).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 5).add (RExpr.var 16)).add (RExpr.var 17)).add (RExpr.var 18)).add (RExpr.var 4).neg).add (RExpr.var 13).neg).add (RExpr.var 14).neg).add (RExpr.var 15).neg)).neg).add ((RExpr.lit 2).mul ((((((((RExpr.var 8).add (RExpr.var 16).neg).add (RExpr.var 1)).add (RExpr.var 17).neg).add (RExpr.var 9)).add (RExpr.var 18).neg).add (RExpr.var 4)).add (RExpr.var 2).neg)).neg).add (RExpr.lit 0).neg) (w5Env [q.c0022, q.c2200, q.c0040, q.c0004, q.c0400, q.c4000, q.c0031, q.c0013, q.c3100, q.c1300, q.c0301, q.c0202, q.c0103, q.c0310, q.c0220, q.c0130, q.c3010, q.c2020, q.c1030]) rfl
  · apply w5_gap 11 (show 2*(-2*q.c0031 - 2*q.c0013) - (-4*q.c0031 - 16*q.c0013) = (0 : Int) by rw [h3, h9] <;> rfl)
    change 12*(q.c0013-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg)).add (((RExpr.lit (-4)).mul (RExpr.var 1)).add ((RExpr.lit 16).mul (RExpr.var 0)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c0013, q.c0031]) rfl
  · apply w5_gap 0 (show -(q.c0040 - q.c0004) - (q.c0400 - q.c0040) - (q.c4000 - q.c0400) = (0 : Int) by rw [h0, h1, h2] <;> rfl)
    change 1*(q.c0004-(q.c4000)) = _; exact cert_sound ((RExpr.lit 1).mul ((RExpr.var 0).add (RExpr.var 1).neg)) (((((RExpr.var 2).add (RExpr.var 0).neg).neg.add ((RExpr.var 3).add (RExpr.var 2).neg).neg).add ((RExpr.var 1).add (RExpr.var 3).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c0004, q.c4000, q.c0040, q.c0400]) rfl

theorem b4_quartic_reduction (q : Quartic4Coeffs)
    (sg : SignInvariant (quartic4 q)) (sw : SwapInvariant (quartic4 q)) (x y z w : Int) :
    quartic4 q x y z w = q.c4000*p4 x y z w + q.c2200*e2sq x y z w := by
  obtain ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34⟩ := quartic4_coefficients q sg sw
  unfold quartic4; rw [h1, h2, h3, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34]
  unfold p4 e2sq; exact cert_sound (((((((((((((((((((((((((((((((((((((((RExpr.var 0).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 1)).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 2))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 3))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 4))).add (((((RExpr.var 5).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 2))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 3))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 4))).add (((((RExpr.var 5).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 3)).mul (RExpr.var 3))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 3)).mul (RExpr.var 4))).add (((((RExpr.var 5).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 4)).mul (RExpr.var 4))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 2))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 4))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 4))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 4)).mul (RExpr.var 4))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 3)).mul (RExpr.var 3)).mul (RExpr.var 3))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 3)).mul (RExpr.var 3)).mul (RExpr.var 4))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 3)).mul (RExpr.var 4)).mul (RExpr.var 4))).add (((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 4)).mul (RExpr.var 4)).mul (RExpr.var 4))).add (((((RExpr.var 0).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 2))).add (((((RExpr.lit 0).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3))).add (((((RExpr.lit 0).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 4))).add (((((RExpr.var 5).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3))).add (((((RExpr.lit 0).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 4))).add (((((RExpr.var 5).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 4)).mul (RExpr.var 4))).add (((((RExpr.lit 0).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)).mul (RExpr.var 3))).add (((((RExpr.lit 0).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 3)).mul (RExpr.var 4))).add (((((RExpr.lit 0).mul (RExpr.var 2)).mul (RExpr.var 3)).mul (RExpr.var 4)).mul (RExpr.var 4))).add (((((RExpr.lit 0).mul (RExpr.var 2)).mul (RExpr.var 4)).mul (RExpr.var 4)).mul (RExpr.var 4))).add (((((RExpr.var 0).mul (RExpr.var 3)).mul (RExpr.var 3)).mul (RExpr.var 3)).mul (RExpr.var 3))).add (((((RExpr.lit 0).mul (RExpr.var 3)).mul (RExpr.var 3)).mul (RExpr.var 3)).mul (RExpr.var 4))).add (((((RExpr.var 5).mul (RExpr.var 3)).mul (RExpr.var 3)).mul (RExpr.var 4)).mul (RExpr.var 4))).add (((((RExpr.lit 0).mul (RExpr.var 3)).mul (RExpr.var 4)).mul (RExpr.var 4)).mul (RExpr.var 4))).add (((((RExpr.var 0).mul (RExpr.var 4)).mul (RExpr.var 4)).mul (RExpr.var 4)).mul (RExpr.var 4))) (((RExpr.var 0).mul ((((((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 4).mul (RExpr.var 4)).mul ((RExpr.var 4).mul (RExpr.var 4))))).add ((RExpr.var 5).mul (((((RExpr.var 1).mul (RExpr.var 1)).mul ((((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))).add ((RExpr.var 4).mul (RExpr.var 4)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul (((RExpr.var 3).mul (RExpr.var 3)).add ((RExpr.var 4).mul (RExpr.var 4))))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 4).mul (RExpr.var 4)))))) (w5Env [q.c4000, x, y, z, w, q.c2200]) rfl

structure S3Invariant (P : Int → Int → Int) : Prop where
  s12 : ∀ a b, P b a = P a b
  s23 : ∀ a b, P a (-(a+b)) = P a b
def planeE2 (a b : Int) := a*a+a*b+b*b


structure Planethrough4Coeffs where
  c40 : Int
  c31 : Int
  c30 : Int
  c22 : Int
  c21 : Int
  c20 : Int
  c13 : Int
  c12 : Int
  c11 : Int
  c10 : Int
  c04 : Int
  c03 : Int
  c02 : Int
  c01 : Int
  c00 : Int

def planeThrough4 (q : Planethrough4Coeffs) (x y : Int) : Int :=
  q.c40*x*x*x*x +
  q.c31*x*x*x*y +
  q.c30*x*x*x +
  q.c22*x*x*y*y +
  q.c21*x*x*y +
  q.c20*x*x +
  q.c13*x*y*y*y +
  q.c12*x*y*y +
  q.c11*x*y +
  q.c10*x +
  q.c04*y*y*y*y +
  q.c03*y*y*y +
  q.c02*y*y +
  q.c01*y +
  q.c00

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- Coefficients recovered from signed and permuted integer evaluations. -/
theorem planeThrough4_coefficients (q : Planethrough4Coeffs)
    (sg : ∀ a b, planeThrough4 q (-a) (-b) = planeThrough4 q a b)
    (sw : S3Invariant (planeThrough4 q)) :
    q.c31 = 2*q.c40 ∧
    q.c30 = 0 ∧
    q.c22 = 3*q.c40 ∧
    q.c21 = 0 ∧
    q.c13 = 2*q.c40 ∧
    q.c12 = 0 ∧
    q.c11 = q.c20 ∧
    q.c10 = 0 ∧
    q.c04 = q.c40 ∧
    q.c03 = 0 ∧
    q.c02 = q.c20 ∧
    q.c01 = 0 := by
  have h0 : -2*q.c03 - 2*q.c01 = 0 := calc
    _ = planeThrough4 q 0 (-1) - planeThrough4 q 0 1 := by unfold planeThrough4; exact cert_sound (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg) ((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add ((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit (-1)))).add ((RExpr.var 11).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((RExpr.var 1).mul (RExpr.lit (-1)))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add ((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add ((RExpr.var 11).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((RExpr.var 1).mul (RExpr.lit 1))).add (RExpr.var 14)).neg) (w5Env [q.c03, q.c01, q.c40, q.c31, q.c30, q.c22, q.c21, q.c20, q.c13, q.c12, q.c11, q.c10, q.c04, q.c02, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg 0 1)
  have h1 : -2*q.c30 - 2*q.c10 = 0 := calc
    _ = planeThrough4 q (-1) 0 - planeThrough4 q 1 0 := by unfold planeThrough4; exact cert_sound (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg) ((((((((((((((((((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 3).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add ((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 5).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit 0))).add ((RExpr.var 1).mul (RExpr.lit (-1)))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((RExpr.var 13).mul (RExpr.lit 0))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add ((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add ((RExpr.var 1).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((RExpr.var 13).mul (RExpr.lit 0))).add (RExpr.var 14)).neg) (w5Env [q.c30, q.c10, q.c40, q.c31, q.c22, q.c21, q.c20, q.c13, q.c12, q.c11, q.c04, q.c03, q.c02, q.c01, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg 1 0)
  have h2 : -16*q.c03 - 4*q.c01 = 0 := calc
    _ = planeThrough4 q 0 (-2) - planeThrough4 q 0 2 := by unfold planeThrough4; exact cert_sound (((RExpr.lit (-16)).mul (RExpr.var 0)).add ((RExpr.lit 4).mul (RExpr.var 1)).neg) ((((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-2)))).add ((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit (-2)))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add (((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit (-2)))).add ((RExpr.var 11).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 0).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add (((RExpr.var 13).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((RExpr.var 1).mul (RExpr.lit (-2)))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 3).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add ((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add ((RExpr.var 11).mul (RExpr.lit 0))).add (((((RExpr.var 12).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 0).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((RExpr.var 13).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((RExpr.var 1).mul (RExpr.lit 2))).add (RExpr.var 14)).neg) (w5Env [q.c03, q.c01, q.c40, q.c31, q.c30, q.c22, q.c21, q.c20, q.c13, q.c12, q.c11, q.c10, q.c04, q.c02, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg 0 2)
  have h3 : -16*q.c30 - 4*q.c10 = 0 := calc
    _ = planeThrough4 q (-2) 0 - planeThrough4 q 2 0 := by unfold planeThrough4; exact cert_sound (((RExpr.lit (-16)).mul (RExpr.var 0)).add ((RExpr.lit 4).mul (RExpr.var 1)).neg) ((((((((((((((((((((RExpr.var 2).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).add (((((RExpr.var 3).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit 0))).add ((((RExpr.var 0).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add (((((RExpr.var 4).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 5).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add (((((RExpr.var 7).mul (RExpr.lit (-2))).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 8).mul (RExpr.lit (-2))).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit (-2))).mul (RExpr.lit 0))).add ((RExpr.var 1).mul (RExpr.lit (-2)))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((RExpr.var 13).mul (RExpr.lit 0))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 2).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).add (((((RExpr.var 3).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add ((((RExpr.var 0).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 4).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 5).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 7).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 8).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 9).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add ((RExpr.var 1).mul (RExpr.lit 2))).add (((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((RExpr.var 13).mul (RExpr.lit 0))).add (RExpr.var 14)).neg) (w5Env [q.c30, q.c10, q.c40, q.c31, q.c22, q.c21, q.c20, q.c13, q.c12, q.c11, q.c04, q.c03, q.c02, q.c01, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg 2 0)
  have h4 : -2*q.c30 - 2*q.c21 - 2*q.c12 - 2*q.c10 - 2*q.c03 - 2*q.c01 = 0 := calc
    _ = planeThrough4 q (-1) (-1) - planeThrough4 q 1 1 := by unfold planeThrough4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg) ((((((((((((((((((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((RExpr.var 3).mul (RExpr.lit (-1)))).add (((((RExpr.var 12).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((((RExpr.var 4).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((RExpr.var 13).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((RExpr.var 5).mul (RExpr.lit (-1)))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((RExpr.var 3).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((RExpr.var 5).mul (RExpr.lit 1))).add (RExpr.var 14)).neg) (w5Env [q.c30, q.c21, q.c12, q.c10, q.c03, q.c01, q.c40, q.c31, q.c22, q.c20, q.c13, q.c11, q.c04, q.c02, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg 1 1)
  have h5 : -2*q.c30 - 4*q.c21 - 8*q.c12 - 2*q.c10 - 16*q.c03 - 4*q.c01 = 0 := calc
    _ = planeThrough4 q (-1) (-2) - planeThrough4 q 1 2 := by unfold planeThrough4; exact cert_sound (((((((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 4).mul (RExpr.var 1)).neg).add ((RExpr.lit 8).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg).add ((RExpr.lit 16).mul (RExpr.var 4)).neg).add ((RExpr.lit 4).mul (RExpr.var 5)).neg) ((((((((((((((((((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).add (((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-2)))).add ((((RExpr.var 0).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 1).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-2)))).add (((RExpr.var 9).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((((RExpr.var 10).mul (RExpr.lit (-1))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 2).mul (RExpr.lit (-1))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add (((RExpr.var 11).mul (RExpr.lit (-1))).mul (RExpr.lit (-2)))).add ((RExpr.var 3).mul (RExpr.lit (-1)))).add (((((RExpr.var 12).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 4).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add (((RExpr.var 13).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((RExpr.var 5).mul (RExpr.lit (-2)))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add ((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add ((RExpr.var 3).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 4).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((RExpr.var 13).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((RExpr.var 5).mul (RExpr.lit 2))).add (RExpr.var 14)).neg) (w5Env [q.c30, q.c21, q.c12, q.c10, q.c03, q.c01, q.c40, q.c31, q.c22, q.c20, q.c13, q.c11, q.c04, q.c02, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sg 1 2)
  have h6 : q.c40 + q.c30 + q.c20 + q.c10 - q.c04 - q.c03 - q.c02 - q.c01 = 0 := calc
    _ = planeThrough4 q 1 0 - planeThrough4 q 0 1 := by unfold planeThrough4; exact cert_sound ((((((((RExpr.var 0).add (RExpr.var 1)).add (RExpr.var 2)).add (RExpr.var 3)).add (RExpr.var 4).neg).add (RExpr.var 5).neg).add (RExpr.var 6).neg).add (RExpr.var 7).neg) ((((((((((((((((((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add ((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add ((RExpr.var 3).mul (RExpr.lit 1))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((RExpr.var 7).mul (RExpr.lit 0))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add ((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add (((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 1))).add ((RExpr.var 3).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((RExpr.var 7).mul (RExpr.lit 1))).add (RExpr.var 14)).neg) (w5Env [q.c40, q.c30, q.c20, q.c10, q.c04, q.c03, q.c02, q.c01, q.c31, q.c22, q.c21, q.c13, q.c12, q.c11, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s12 0 1)
  have h7 : 16*q.c40 + 8*q.c30 + 4*q.c20 + 2*q.c10 - 16*q.c04 - 8*q.c03 - 4*q.c02 - 2*q.c01 = 0 := calc
    _ = planeThrough4 q 2 0 - planeThrough4 q 0 2 := by unfold planeThrough4; exact cert_sound (((((((((RExpr.lit 16).mul (RExpr.var 0)).add ((RExpr.lit 8).mul (RExpr.var 1))).add ((RExpr.lit 4).mul (RExpr.var 2))).add ((RExpr.lit 2).mul (RExpr.var 3))).add ((RExpr.lit 16).mul (RExpr.var 4)).neg).add ((RExpr.lit 8).mul (RExpr.var 5)).neg).add ((RExpr.lit 4).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg) ((((((((((((((((((((RExpr.var 0).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).add (((((RExpr.var 8).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add ((((RExpr.var 1).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 9).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 10).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((RExpr.var 2).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 11).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 12).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 13).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add ((RExpr.var 3).mul (RExpr.lit 2))).add (((((RExpr.var 4).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 5).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((RExpr.var 7).mul (RExpr.lit 0))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 0).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).add (((((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add ((((RExpr.var 1).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 9).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 10).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add (((RExpr.var 2).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((((RExpr.var 11).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 12).mul (RExpr.lit 0)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((RExpr.var 13).mul (RExpr.lit 0)).mul (RExpr.lit 2))).add ((RExpr.var 3).mul (RExpr.lit 0))).add (((((RExpr.var 4).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 5).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((RExpr.var 6).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((RExpr.var 7).mul (RExpr.lit 2))).add (RExpr.var 14)).neg) (w5Env [q.c40, q.c30, q.c20, q.c10, q.c04, q.c03, q.c02, q.c01, q.c31, q.c22, q.c21, q.c13, q.c12, q.c11, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s12 0 2)
  have h8 : -q.c31 + q.c22 - q.c21 - q.c13 + q.c12 - q.c11 + q.c04 - q.c03 + q.c02 - q.c01 = 0 := calc
    _ = planeThrough4 q 1 (-1) - planeThrough4 q 1 0 := by unfold planeThrough4; exact cert_sound ((((((((((RExpr.var 0).neg.add (RExpr.var 1)).add (RExpr.var 2).neg).add (RExpr.var 3).neg).add (RExpr.var 4)).add (RExpr.var 5).neg).add (RExpr.var 6)).add (RExpr.var 7).neg).add (RExpr.var 8)).add (RExpr.var 9).neg) ((((((((((((((((((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add ((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add (((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit (-1)))).add ((RExpr.var 13).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((((RExpr.var 7).mul (RExpr.lit (-1))).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add (((RExpr.var 8).mul (RExpr.lit (-1))).mul (RExpr.lit (-1)))).add ((RExpr.var 9).mul (RExpr.lit (-1)))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add ((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add (((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 0))).add ((RExpr.var 13).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((RExpr.var 9).mul (RExpr.lit 0))).add (RExpr.var 14)).neg) (w5Env [q.c31, q.c22, q.c21, q.c13, q.c12, q.c11, q.c04, q.c03, q.c02, q.c01, q.c40, q.c30, q.c20, q.c10, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s23 1 0)
  have h9 : -3*q.c31 + 3*q.c22 - 3*q.c21 - 9*q.c13 + 3*q.c12 - 3*q.c11 + 15*q.c04 - 9*q.c03 + 3*q.c02 - 3*q.c01 = 0 := calc
    _ = planeThrough4 q 1 (-2) - planeThrough4 q 1 1 := by unfold planeThrough4; exact cert_sound (((((((((((RExpr.lit (-3)).mul (RExpr.var 0)).add ((RExpr.lit 3).mul (RExpr.var 1))).add ((RExpr.lit 3).mul (RExpr.var 2)).neg).add ((RExpr.lit 9).mul (RExpr.var 3)).neg).add ((RExpr.lit 3).mul (RExpr.var 4))).add ((RExpr.lit 3).mul (RExpr.var 5)).neg).add ((RExpr.lit 15).mul (RExpr.var 6))).add ((RExpr.lit 9).mul (RExpr.var 7)).neg).add ((RExpr.lit 3).mul (RExpr.var 8))).add ((RExpr.lit 3).mul (RExpr.var 9)).neg) ((((((((((((((((((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-2)))).add ((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit (-2)))).add (((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add (((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit (-2)))).add ((RExpr.var 13).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 7).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add (((RExpr.var 8).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((RExpr.var 9).mul (RExpr.lit (-2)))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 11).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((RExpr.var 13).mul (RExpr.lit 1))).add (((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 7).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((RExpr.var 9).mul (RExpr.lit 1))).add (RExpr.var 14)).neg) (w5Env [q.c31, q.c22, q.c21, q.c13, q.c12, q.c11, q.c04, q.c03, q.c02, q.c01, q.c40, q.c30, q.c20, q.c10, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s23 1 1)
  have h10 : -16*q.c31 + 16*q.c22 - 8*q.c21 - 16*q.c13 + 8*q.c12 - 4*q.c11 + 16*q.c04 - 8*q.c03 + 4*q.c02 - 2*q.c01 = 0 := calc
    _ = planeThrough4 q 2 (-2) - planeThrough4 q 2 0 := by unfold planeThrough4; exact cert_sound (((((((((((RExpr.lit (-16)).mul (RExpr.var 0)).add ((RExpr.lit 16).mul (RExpr.var 1))).add ((RExpr.lit 8).mul (RExpr.var 2)).neg).add ((RExpr.lit 16).mul (RExpr.var 3)).neg).add ((RExpr.lit 8).mul (RExpr.var 4))).add ((RExpr.lit 4).mul (RExpr.var 5)).neg).add ((RExpr.lit 16).mul (RExpr.var 6))).add ((RExpr.lit 8).mul (RExpr.var 7)).neg).add ((RExpr.lit 4).mul (RExpr.var 8))).add ((RExpr.lit 2).mul (RExpr.var 9)).neg) ((((((((((((((((((((RExpr.var 10).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).add (((((RExpr.var 0).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit (-2)))).add ((((RExpr.var 11).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 1).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 2).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit (-2)))).add (((RExpr.var 12).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 3).mul (RExpr.lit 2)).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 4).mul (RExpr.lit 2)).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add (((RExpr.var 5).mul (RExpr.lit 2)).mul (RExpr.lit (-2)))).add ((RExpr.var 13).mul (RExpr.lit 2))).add (((((RExpr.var 6).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((((RExpr.var 7).mul (RExpr.lit (-2))).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add (((RExpr.var 8).mul (RExpr.lit (-2))).mul (RExpr.lit (-2)))).add ((RExpr.var 9).mul (RExpr.lit (-2)))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 10).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).add (((((RExpr.var 0).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add ((((RExpr.var 11).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 1).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 2).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add (((RExpr.var 12).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 3).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 4).mul (RExpr.lit 2)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 5).mul (RExpr.lit 2)).mul (RExpr.lit 0))).add ((RExpr.var 13).mul (RExpr.lit 2))).add (((((RExpr.var 6).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((((RExpr.var 7).mul (RExpr.lit 0)).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add (((RExpr.var 8).mul (RExpr.lit 0)).mul (RExpr.lit 0))).add ((RExpr.var 9).mul (RExpr.lit 0))).add (RExpr.var 14)).neg) (w5Env [q.c31, q.c22, q.c21, q.c13, q.c12, q.c11, q.c04, q.c03, q.c02, q.c01, q.c40, q.c30, q.c20, q.c10, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s23 2 0)
  have h11 : 15*q.c40 + 6*q.c31 + 7*q.c30 + 2*q.c21 + 3*q.c20 - 6*q.c13 - 2*q.c12 + q.c10 - 15*q.c04 - 7*q.c03 - 3*q.c02 - q.c01 = 0 := calc
    _ = planeThrough4 q 2 1 - planeThrough4 q 1 2 := by unfold planeThrough4; exact cert_sound (((((((((((((RExpr.lit 15).mul (RExpr.var 0)).add ((RExpr.lit 6).mul (RExpr.var 1))).add ((RExpr.lit 7).mul (RExpr.var 2))).add ((RExpr.lit 2).mul (RExpr.var 3))).add ((RExpr.lit 3).mul (RExpr.var 4))).add ((RExpr.lit 6).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add (RExpr.var 7)).add ((RExpr.lit 15).mul (RExpr.var 8)).neg).add ((RExpr.lit 7).mul (RExpr.var 9)).neg).add ((RExpr.lit 3).mul (RExpr.var 10)).neg).add (RExpr.var 11).neg) ((((((((((((((((((((RExpr.var 0).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).add (((((RExpr.var 1).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 1))).add ((((RExpr.var 2).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 12).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 3).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 1))).add (((RExpr.var 4).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((((RExpr.var 5).mul (RExpr.lit 2)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 6).mul (RExpr.lit 2)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 13).mul (RExpr.lit 2)).mul (RExpr.lit 1))).add ((RExpr.var 7).mul (RExpr.lit 2))).add (((((RExpr.var 8).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((((RExpr.var 9).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((RExpr.var 10).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add ((RExpr.var 11).mul (RExpr.lit 1))).add (RExpr.var 14)).add (((((((((((((((((((RExpr.var 0).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).add (((((RExpr.var 1).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add ((((RExpr.var 2).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 12).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 3).mul (RExpr.lit 1)).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add (((RExpr.var 4).mul (RExpr.lit 1)).mul (RExpr.lit 1))).add (((((RExpr.var 5).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 6).mul (RExpr.lit 1)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((RExpr.var 13).mul (RExpr.lit 1)).mul (RExpr.lit 2))).add ((RExpr.var 7).mul (RExpr.lit 1))).add (((((RExpr.var 8).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((((RExpr.var 9).mul (RExpr.lit 2)).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add (((RExpr.var 10).mul (RExpr.lit 2)).mul (RExpr.lit 2))).add ((RExpr.var 11).mul (RExpr.lit 2))).add (RExpr.var 14)).neg) (w5Env [q.c40, q.c31, q.c30, q.c21, q.c20, q.c13, q.c12, q.c10, q.c04, q.c03, q.c02, q.c01, q.c22, q.c11, q.c00]) rfl
    _ = 0 := int_sub_eq_zero_of_eq (sw.s12 1 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply w5_gap 11 (show -12*(-2*q.c03 - 2*q.c01) + 4*(-16*q.c03 - 4*q.c01) - (-16*q.c30 - 4*q.c10) + 6*(-2*q.c30 - 2*q.c21 - 2*q.c12 - 2*q.c10 - 2*q.c03 - 2*q.c01) - 2*(-2*q.c30 - 4*q.c21 - 8*q.c12 - 2*q.c10 - 16*q.c03 - 4*q.c01) + 10*(q.c40 + q.c30 + q.c20 + q.c10 - q.c04 - q.c03 - q.c02 - q.c01) - 4*(16*q.c40 + 8*q.c30 + 4*q.c20 + 2*q.c10 - 16*q.c04 - 8*q.c03 - 4*q.c02 - 2*q.c01) + 6*(-q.c31 + q.c22 - q.c21 - q.c13 + q.c12 - q.c11 + q.c04 - q.c03 + q.c02 - q.c01) - 2*(-3*q.c31 + 3*q.c22 - 3*q.c21 - 9*q.c13 + 3*q.c12 - 3*q.c11 + 15*q.c04 - 9*q.c03 + 3*q.c02 - 3*q.c01) + 2*(15*q.c40 + 6*q.c31 + 7*q.c30 + 2*q.c21 + 3*q.c20 - 6*q.c13 - 2*q.c12 + q.c10 - 15*q.c04 - 7*q.c03 - 3*q.c02 - q.c01) = (0 : Int) by rw [h0, h2, h3, h4, h5, h6, h7, h8, h9, h11] <;> rfl)
    change 12*(q.c31-(2*q.c40)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)) ((((((((((((RExpr.lit (-12)).mul (((RExpr.lit (-2)).mul (RExpr.var 2)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg)).add ((RExpr.lit 4).mul (((RExpr.lit (-16)).mul (RExpr.var 2)).add ((RExpr.lit 4).mul (RExpr.var 3)).neg))).add (((RExpr.lit (-16)).mul (RExpr.var 4)).add ((RExpr.lit 4).mul (RExpr.var 5)).neg).neg).add ((RExpr.lit 6).mul (((((((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg))).add ((RExpr.lit 2).mul (((((((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 4).mul (RExpr.var 6)).neg).add ((RExpr.lit 8).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 16).mul (RExpr.var 2)).neg).add ((RExpr.lit 4).mul (RExpr.var 3)).neg)).neg).add ((RExpr.lit 10).mul ((((((((RExpr.var 1).add (RExpr.var 4)).add (RExpr.var 8)).add (RExpr.var 5)).add (RExpr.var 9).neg).add (RExpr.var 2).neg).add (RExpr.var 10).neg).add (RExpr.var 3).neg))).add ((RExpr.lit 4).mul (((((((((RExpr.lit 16).mul (RExpr.var 1)).add ((RExpr.lit 8).mul (RExpr.var 4))).add ((RExpr.lit 4).mul (RExpr.var 8))).add ((RExpr.lit 2).mul (RExpr.var 5))).add ((RExpr.lit 16).mul (RExpr.var 9)).neg).add ((RExpr.lit 8).mul (RExpr.var 2)).neg).add ((RExpr.lit 4).mul (RExpr.var 10)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg)).neg).add ((RExpr.lit 6).mul ((((((((((RExpr.var 0).neg.add (RExpr.var 11)).add (RExpr.var 6).neg).add (RExpr.var 12).neg).add (RExpr.var 7)).add (RExpr.var 13).neg).add (RExpr.var 9)).add (RExpr.var 2).neg).add (RExpr.var 10)).add (RExpr.var 3).neg))).add ((RExpr.lit 2).mul (((((((((((RExpr.lit (-3)).mul (RExpr.var 0)).add ((RExpr.lit 3).mul (RExpr.var 11))).add ((RExpr.lit 3).mul (RExpr.var 6)).neg).add ((RExpr.lit 9).mul (RExpr.var 12)).neg).add ((RExpr.lit 3).mul (RExpr.var 7))).add ((RExpr.lit 3).mul (RExpr.var 13)).neg).add ((RExpr.lit 15).mul (RExpr.var 9))).add ((RExpr.lit 9).mul (RExpr.var 2)).neg).add ((RExpr.lit 3).mul (RExpr.var 10))).add ((RExpr.lit 3).mul (RExpr.var 3)).neg)).neg).add ((RExpr.lit 2).mul (((((((((((((RExpr.lit 15).mul (RExpr.var 1)).add ((RExpr.lit 6).mul (RExpr.var 0))).add ((RExpr.lit 7).mul (RExpr.var 4))).add ((RExpr.lit 2).mul (RExpr.var 6))).add ((RExpr.lit 3).mul (RExpr.var 8))).add ((RExpr.lit 6).mul (RExpr.var 12)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add (RExpr.var 5)).add ((RExpr.lit 15).mul (RExpr.var 9)).neg).add ((RExpr.lit 7).mul (RExpr.var 2)).neg).add ((RExpr.lit 3).mul (RExpr.var 10)).neg).add (RExpr.var 3).neg))).add (RExpr.lit 0).neg) (w5Env [q.c31, q.c40, q.c03, q.c01, q.c30, q.c10, q.c21, q.c12, q.c20, q.c04, q.c02, q.c22, q.c13, q.c11]) rfl
  · apply w5_gap 11 (show 2*(-2*q.c30 - 2*q.c10) - (-16*q.c30 - 4*q.c10) = (0 : Int) by rw [h1, h3] <;> rfl)
    change 12*(q.c30-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)).add (((RExpr.lit (-16)).mul (RExpr.var 0)).add ((RExpr.lit 4).mul (RExpr.var 1)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c30, q.c10]) rfl
  · apply w5_gap 23 (show -16*(-2*q.c03 - 2*q.c01) + 12*(-2*q.c30 - 2*q.c10) + 6*(-16*q.c03 - 4*q.c01) - 3*(-16*q.c30 - 4*q.c10) + 28*(q.c40 + q.c30 + q.c20 + q.c10 - q.c04 - q.c03 - q.c02 - q.c01) - 10*(16*q.c40 + 8*q.c30 + 4*q.c20 + 2*q.c10 - 16*q.c04 - 8*q.c03 - 4*q.c02 - 2*q.c01) + 16*(-q.c31 + q.c22 - q.c21 - q.c13 + q.c12 - q.c11 + q.c04 - q.c03 + q.c02 - q.c01) - 8*(-3*q.c31 + 3*q.c22 - 3*q.c21 - 9*q.c13 + 3*q.c12 - 3*q.c11 + 15*q.c04 - 9*q.c03 + 3*q.c02 - 3*q.c01) + 2*(-16*q.c31 + 16*q.c22 - 8*q.c21 - 16*q.c13 + 8*q.c12 - 4*q.c11 + 16*q.c04 - 8*q.c03 + 4*q.c02 - 2*q.c01) + 4*(15*q.c40 + 6*q.c31 + 7*q.c30 + 2*q.c21 + 3*q.c20 - 6*q.c13 - 2*q.c12 + q.c10 - 15*q.c04 - 7*q.c03 - 3*q.c02 - q.c01) = (0 : Int) by rw [h0, h1, h2, h3, h6, h7, h8, h9, h10, h11] <;> rfl)
    change 24*(q.c22-(3*q.c40)) = _; exact cert_sound ((RExpr.lit 24).mul ((RExpr.var 0).add ((RExpr.lit 3).mul (RExpr.var 1)).neg)) ((((((((((((RExpr.lit (-16)).mul (((RExpr.lit (-2)).mul (RExpr.var 2)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg)).add ((RExpr.lit 12).mul (((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 5)).neg))).add ((RExpr.lit 6).mul (((RExpr.lit (-16)).mul (RExpr.var 2)).add ((RExpr.lit 4).mul (RExpr.var 3)).neg))).add ((RExpr.lit 3).mul (((RExpr.lit (-16)).mul (RExpr.var 4)).add ((RExpr.lit 4).mul (RExpr.var 5)).neg)).neg).add ((RExpr.lit 28).mul ((((((((RExpr.var 1).add (RExpr.var 4)).add (RExpr.var 6)).add (RExpr.var 5)).add (RExpr.var 7).neg).add (RExpr.var 2).neg).add (RExpr.var 8).neg).add (RExpr.var 3).neg))).add ((RExpr.lit 10).mul (((((((((RExpr.lit 16).mul (RExpr.var 1)).add ((RExpr.lit 8).mul (RExpr.var 4))).add ((RExpr.lit 4).mul (RExpr.var 6))).add ((RExpr.lit 2).mul (RExpr.var 5))).add ((RExpr.lit 16).mul (RExpr.var 7)).neg).add ((RExpr.lit 8).mul (RExpr.var 2)).neg).add ((RExpr.lit 4).mul (RExpr.var 8)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg)).neg).add ((RExpr.lit 16).mul ((((((((((RExpr.var 9).neg.add (RExpr.var 0)).add (RExpr.var 10).neg).add (RExpr.var 11).neg).add (RExpr.var 12)).add (RExpr.var 13).neg).add (RExpr.var 7)).add (RExpr.var 2).neg).add (RExpr.var 8)).add (RExpr.var 3).neg))).add ((RExpr.lit 8).mul (((((((((((RExpr.lit (-3)).mul (RExpr.var 9)).add ((RExpr.lit 3).mul (RExpr.var 0))).add ((RExpr.lit 3).mul (RExpr.var 10)).neg).add ((RExpr.lit 9).mul (RExpr.var 11)).neg).add ((RExpr.lit 3).mul (RExpr.var 12))).add ((RExpr.lit 3).mul (RExpr.var 13)).neg).add ((RExpr.lit 15).mul (RExpr.var 7))).add ((RExpr.lit 9).mul (RExpr.var 2)).neg).add ((RExpr.lit 3).mul (RExpr.var 8))).add ((RExpr.lit 3).mul (RExpr.var 3)).neg)).neg).add ((RExpr.lit 2).mul (((((((((((RExpr.lit (-16)).mul (RExpr.var 9)).add ((RExpr.lit 16).mul (RExpr.var 0))).add ((RExpr.lit 8).mul (RExpr.var 10)).neg).add ((RExpr.lit 16).mul (RExpr.var 11)).neg).add ((RExpr.lit 8).mul (RExpr.var 12))).add ((RExpr.lit 4).mul (RExpr.var 13)).neg).add ((RExpr.lit 16).mul (RExpr.var 7))).add ((RExpr.lit 8).mul (RExpr.var 2)).neg).add ((RExpr.lit 4).mul (RExpr.var 8))).add ((RExpr.lit 2).mul (RExpr.var 3)).neg))).add ((RExpr.lit 4).mul (((((((((((((RExpr.lit 15).mul (RExpr.var 1)).add ((RExpr.lit 6).mul (RExpr.var 9))).add ((RExpr.lit 7).mul (RExpr.var 4))).add ((RExpr.lit 2).mul (RExpr.var 10))).add ((RExpr.lit 3).mul (RExpr.var 6))).add ((RExpr.lit 6).mul (RExpr.var 11)).neg).add ((RExpr.lit 2).mul (RExpr.var 12)).neg).add (RExpr.var 5)).add ((RExpr.lit 15).mul (RExpr.var 7)).neg).add ((RExpr.lit 7).mul (RExpr.var 2)).neg).add ((RExpr.lit 3).mul (RExpr.var 8)).neg).add (RExpr.var 3).neg))).add (RExpr.lit 0).neg) (w5Env [q.c22, q.c40, q.c03, q.c01, q.c30, q.c10, q.c20, q.c04, q.c02, q.c31, q.c21, q.c13, q.c12, q.c11]) rfl
  · apply w5_gap 3 (show 4*(-2*q.c03 - 2*q.c01) + 3*(-2*q.c30 - 2*q.c10) - (-16*q.c03 - 4*q.c01) - 4*(-2*q.c30 - 2*q.c21 - 2*q.c12 - 2*q.c10 - 2*q.c03 - 2*q.c01) + (-2*q.c30 - 4*q.c21 - 8*q.c12 - 2*q.c10 - 16*q.c03 - 4*q.c01) = (0 : Int) by rw [h0, h1, h2, h4, h5] <;> rfl)
    change 4*(q.c21-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) (((((((RExpr.lit 4).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add ((RExpr.lit 3).mul (((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 4)).neg))).add (((RExpr.lit (-16)).mul (RExpr.var 1)).add ((RExpr.lit 4).mul (RExpr.var 2)).neg).neg).add ((RExpr.lit 4).mul (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).neg).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 4).mul (RExpr.var 0)).neg).add ((RExpr.lit 8).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 16).mul (RExpr.var 1)).neg).add ((RExpr.lit 4).mul (RExpr.var 2)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c21, q.c03, q.c01, q.c30, q.c10, q.c12]) rfl
  · apply w5_gap 11 (show -6*(-2*q.c03 - 2*q.c01) + 4*(-2*q.c30 - 2*q.c10) + 2*(-16*q.c03 - 4*q.c01) - (-16*q.c30 - 4*q.c10) + 8*(q.c40 + q.c30 + q.c20 + q.c10 - q.c04 - q.c03 - q.c02 - q.c01) - 2*(16*q.c40 + 8*q.c30 + 4*q.c20 + 2*q.c10 - 16*q.c04 - 8*q.c03 - 4*q.c02 - 2*q.c01) + 6*(-q.c31 + q.c22 - q.c21 - q.c13 + q.c12 - q.c11 + q.c04 - q.c03 + q.c02 - q.c01) - 2*(-3*q.c31 + 3*q.c22 - 3*q.c21 - 9*q.c13 + 3*q.c12 - 3*q.c11 + 15*q.c04 - 9*q.c03 + 3*q.c02 - 3*q.c01) = (0 : Int) by rw [h0, h1, h2, h3, h6, h7, h8, h9] <;> rfl)
    change 12*(q.c13-(2*q.c40)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)) ((((((((((RExpr.lit (-6)).mul (((RExpr.lit (-2)).mul (RExpr.var 2)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg)).add ((RExpr.lit 4).mul (((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 5)).neg))).add ((RExpr.lit 2).mul (((RExpr.lit (-16)).mul (RExpr.var 2)).add ((RExpr.lit 4).mul (RExpr.var 3)).neg))).add (((RExpr.lit (-16)).mul (RExpr.var 4)).add ((RExpr.lit 4).mul (RExpr.var 5)).neg).neg).add ((RExpr.lit 8).mul ((((((((RExpr.var 1).add (RExpr.var 4)).add (RExpr.var 6)).add (RExpr.var 5)).add (RExpr.var 7).neg).add (RExpr.var 2).neg).add (RExpr.var 8).neg).add (RExpr.var 3).neg))).add ((RExpr.lit 2).mul (((((((((RExpr.lit 16).mul (RExpr.var 1)).add ((RExpr.lit 8).mul (RExpr.var 4))).add ((RExpr.lit 4).mul (RExpr.var 6))).add ((RExpr.lit 2).mul (RExpr.var 5))).add ((RExpr.lit 16).mul (RExpr.var 7)).neg).add ((RExpr.lit 8).mul (RExpr.var 2)).neg).add ((RExpr.lit 4).mul (RExpr.var 8)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg)).neg).add ((RExpr.lit 6).mul ((((((((((RExpr.var 9).neg.add (RExpr.var 10)).add (RExpr.var 11).neg).add (RExpr.var 0).neg).add (RExpr.var 12)).add (RExpr.var 13).neg).add (RExpr.var 7)).add (RExpr.var 2).neg).add (RExpr.var 8)).add (RExpr.var 3).neg))).add ((RExpr.lit 2).mul (((((((((((RExpr.lit (-3)).mul (RExpr.var 9)).add ((RExpr.lit 3).mul (RExpr.var 10))).add ((RExpr.lit 3).mul (RExpr.var 11)).neg).add ((RExpr.lit 9).mul (RExpr.var 0)).neg).add ((RExpr.lit 3).mul (RExpr.var 12))).add ((RExpr.lit 3).mul (RExpr.var 13)).neg).add ((RExpr.lit 15).mul (RExpr.var 7))).add ((RExpr.lit 9).mul (RExpr.var 2)).neg).add ((RExpr.lit 3).mul (RExpr.var 8))).add ((RExpr.lit 3).mul (RExpr.var 3)).neg)).neg).add (RExpr.lit 0).neg) (w5Env [q.c13, q.c40, q.c03, q.c01, q.c30, q.c10, q.c20, q.c04, q.c02, q.c31, q.c22, q.c21, q.c12, q.c11]) rfl
  · apply w5_gap 3 (show -2*(-2*q.c03 - 2*q.c01) - (-2*q.c30 - 2*q.c10) + (-16*q.c03 - 4*q.c01) + 2*(-2*q.c30 - 2*q.c21 - 2*q.c12 - 2*q.c10 - 2*q.c03 - 2*q.c01) - (-2*q.c30 - 4*q.c21 - 8*q.c12 - 2*q.c10 - 16*q.c03 - 4*q.c01) = (0 : Int) by rw [h0, h1, h2, h4, h5] <;> rfl)
    change 4*(q.c12-(0)) = _; exact cert_sound ((RExpr.lit 4).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) (((((((RExpr.lit (-2)).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 2)).neg)).add (((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).neg).add (((RExpr.lit (-16)).mul (RExpr.var 1)).add ((RExpr.lit 4).mul (RExpr.var 2)).neg)).add ((RExpr.lit 2).mul (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 2).mul (RExpr.var 1)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg))).add (((((((RExpr.lit (-2)).mul (RExpr.var 3)).add ((RExpr.lit 4).mul (RExpr.var 5)).neg).add ((RExpr.lit 8).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 4)).neg).add ((RExpr.lit 16).mul (RExpr.var 1)).neg).add ((RExpr.lit 4).mul (RExpr.var 2)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c12, q.c03, q.c01, q.c30, q.c10, q.c21]) rfl
  · apply w5_gap 23 (show 8*(-2*q.c03 - 2*q.c01) - 32*(-2*q.c30 - 2*q.c10) + 6*(-16*q.c03 - 4*q.c01) + (-16*q.c30 - 4*q.c10) + 24*(-2*q.c30 - 2*q.c21 - 2*q.c12 - 2*q.c10 - 2*q.c03 - 2*q.c01) - 8*(-2*q.c30 - 4*q.c21 - 8*q.c12 - 2*q.c10 - 16*q.c03 - 4*q.c01) - 32*(q.c40 + q.c30 + q.c20 + q.c10 - q.c04 - q.c03 - q.c02 - q.c01) + 2*(16*q.c40 + 8*q.c30 + 4*q.c20 + 2*q.c10 - 16*q.c04 - 8*q.c03 - 4*q.c02 - 2*q.c01) - 32*(-q.c31 + q.c22 - q.c21 - q.c13 + q.c12 - q.c11 + q.c04 - q.c03 + q.c02 - q.c01) + 2*(-16*q.c31 + 16*q.c22 - 8*q.c21 - 16*q.c13 + 8*q.c12 - 4*q.c11 + 16*q.c04 - 8*q.c03 + 4*q.c02 - 2*q.c01) = (0 : Int) by rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h10] <;> rfl)
    change 24*(q.c11-(q.c20)) = _; exact cert_sound ((RExpr.lit 24).mul ((RExpr.var 0).add (RExpr.var 1).neg)) ((((((((((((RExpr.lit 8).mul (((RExpr.lit (-2)).mul (RExpr.var 2)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg)).add ((RExpr.lit 32).mul (((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 5)).neg)).neg).add ((RExpr.lit 6).mul (((RExpr.lit (-16)).mul (RExpr.var 2)).add ((RExpr.lit 4).mul (RExpr.var 3)).neg))).add (((RExpr.lit (-16)).mul (RExpr.var 4)).add ((RExpr.lit 4).mul (RExpr.var 5)).neg)).add ((RExpr.lit 24).mul (((((((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 6)).neg).add ((RExpr.lit 2).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 2).mul (RExpr.var 2)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg))).add ((RExpr.lit 8).mul (((((((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 4).mul (RExpr.var 6)).neg).add ((RExpr.lit 8).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 5)).neg).add ((RExpr.lit 16).mul (RExpr.var 2)).neg).add ((RExpr.lit 4).mul (RExpr.var 3)).neg)).neg).add ((RExpr.lit 32).mul ((((((((RExpr.var 8).add (RExpr.var 4)).add (RExpr.var 1)).add (RExpr.var 5)).add (RExpr.var 9).neg).add (RExpr.var 2).neg).add (RExpr.var 10).neg).add (RExpr.var 3).neg)).neg).add ((RExpr.lit 2).mul (((((((((RExpr.lit 16).mul (RExpr.var 8)).add ((RExpr.lit 8).mul (RExpr.var 4))).add ((RExpr.lit 4).mul (RExpr.var 1))).add ((RExpr.lit 2).mul (RExpr.var 5))).add ((RExpr.lit 16).mul (RExpr.var 9)).neg).add ((RExpr.lit 8).mul (RExpr.var 2)).neg).add ((RExpr.lit 4).mul (RExpr.var 10)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg))).add ((RExpr.lit 32).mul ((((((((((RExpr.var 11).neg.add (RExpr.var 12)).add (RExpr.var 6).neg).add (RExpr.var 13).neg).add (RExpr.var 7)).add (RExpr.var 0).neg).add (RExpr.var 9)).add (RExpr.var 2).neg).add (RExpr.var 10)).add (RExpr.var 3).neg)).neg).add ((RExpr.lit 2).mul (((((((((((RExpr.lit (-16)).mul (RExpr.var 11)).add ((RExpr.lit 16).mul (RExpr.var 12))).add ((RExpr.lit 8).mul (RExpr.var 6)).neg).add ((RExpr.lit 16).mul (RExpr.var 13)).neg).add ((RExpr.lit 8).mul (RExpr.var 7))).add ((RExpr.lit 4).mul (RExpr.var 0)).neg).add ((RExpr.lit 16).mul (RExpr.var 9))).add ((RExpr.lit 8).mul (RExpr.var 2)).neg).add ((RExpr.lit 4).mul (RExpr.var 10))).add ((RExpr.lit 2).mul (RExpr.var 3)).neg))).add (RExpr.lit 0).neg) (w5Env [q.c11, q.c20, q.c03, q.c01, q.c30, q.c10, q.c21, q.c12, q.c40, q.c04, q.c02, q.c31, q.c22, q.c13]) rfl
  · apply w5_gap 11 (show -8*(-2*q.c30 - 2*q.c10) + (-16*q.c30 - 4*q.c10) = (0 : Int) by rw [h1, h3] <;> rfl)
    change 12*(q.c10-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit (-8)).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg)).add (((RExpr.lit (-16)).mul (RExpr.var 1)).add ((RExpr.lit 4).mul (RExpr.var 0)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c10, q.c30]) rfl
  · apply w5_gap 23 (show -4*(-2*q.c03 - 2*q.c01) + 4*(-2*q.c30 - 2*q.c10) + (-16*q.c03 - 4*q.c01) - (-16*q.c30 - 4*q.c10) + 8*(q.c40 + q.c30 + q.c20 + q.c10 - q.c04 - q.c03 - q.c02 - q.c01) - 2*(16*q.c40 + 8*q.c30 + 4*q.c20 + 2*q.c10 - 16*q.c04 - 8*q.c03 - 4*q.c02 - 2*q.c01) = (0 : Int) by rw [h0, h1, h2, h3, h6, h7] <;> rfl)
    change 24*(q.c04-(q.c40)) = _; exact cert_sound ((RExpr.lit 24).mul ((RExpr.var 0).add (RExpr.var 1).neg)) ((((((((RExpr.lit (-4)).mul (((RExpr.lit (-2)).mul (RExpr.var 2)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg)).add ((RExpr.lit 4).mul (((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 5)).neg))).add (((RExpr.lit (-16)).mul (RExpr.var 2)).add ((RExpr.lit 4).mul (RExpr.var 3)).neg)).add (((RExpr.lit (-16)).mul (RExpr.var 4)).add ((RExpr.lit 4).mul (RExpr.var 5)).neg).neg).add ((RExpr.lit 8).mul ((((((((RExpr.var 1).add (RExpr.var 4)).add (RExpr.var 6)).add (RExpr.var 5)).add (RExpr.var 0).neg).add (RExpr.var 2).neg).add (RExpr.var 7).neg).add (RExpr.var 3).neg))).add ((RExpr.lit 2).mul (((((((((RExpr.lit 16).mul (RExpr.var 1)).add ((RExpr.lit 8).mul (RExpr.var 4))).add ((RExpr.lit 4).mul (RExpr.var 6))).add ((RExpr.lit 2).mul (RExpr.var 5))).add ((RExpr.lit 16).mul (RExpr.var 0)).neg).add ((RExpr.lit 8).mul (RExpr.var 2)).neg).add ((RExpr.lit 4).mul (RExpr.var 7)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg)).neg).add (RExpr.lit 0).neg) (w5Env [q.c04, q.c40, q.c03, q.c01, q.c30, q.c10, q.c20, q.c02]) rfl
  · apply w5_gap 11 (show 2*(-2*q.c03 - 2*q.c01) - (-16*q.c03 - 4*q.c01) = (0 : Int) by rw [h0, h2] <;> rfl)
    change 12*(q.c03-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit 2).mul (((RExpr.lit (-2)).mul (RExpr.var 0)).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)).add (((RExpr.lit (-16)).mul (RExpr.var 0)).add ((RExpr.lit 4).mul (RExpr.var 1)).neg).neg).add (RExpr.lit 0).neg) (w5Env [q.c03, q.c01]) rfl
  · apply w5_gap 23 (show 16*(-2*q.c03 - 2*q.c01) - 16*(-2*q.c30 - 2*q.c10) - (-16*q.c03 - 4*q.c01) + (-16*q.c30 - 4*q.c10) - 32*(q.c40 + q.c30 + q.c20 + q.c10 - q.c04 - q.c03 - q.c02 - q.c01) + 2*(16*q.c40 + 8*q.c30 + 4*q.c20 + 2*q.c10 - 16*q.c04 - 8*q.c03 - 4*q.c02 - 2*q.c01) = (0 : Int) by rw [h0, h1, h2, h3, h6, h7] <;> rfl)
    change 24*(q.c02-(q.c20)) = _; exact cert_sound ((RExpr.lit 24).mul ((RExpr.var 0).add (RExpr.var 1).neg)) ((((((((RExpr.lit 16).mul (((RExpr.lit (-2)).mul (RExpr.var 2)).add ((RExpr.lit 2).mul (RExpr.var 3)).neg)).add ((RExpr.lit 16).mul (((RExpr.lit (-2)).mul (RExpr.var 4)).add ((RExpr.lit 2).mul (RExpr.var 5)).neg)).neg).add (((RExpr.lit (-16)).mul (RExpr.var 2)).add ((RExpr.lit 4).mul (RExpr.var 3)).neg).neg).add (((RExpr.lit (-16)).mul (RExpr.var 4)).add ((RExpr.lit 4).mul (RExpr.var 5)).neg)).add ((RExpr.lit 32).mul ((((((((RExpr.var 6).add (RExpr.var 4)).add (RExpr.var 1)).add (RExpr.var 5)).add (RExpr.var 7).neg).add (RExpr.var 2).neg).add (RExpr.var 0).neg).add (RExpr.var 3).neg)).neg).add ((RExpr.lit 2).mul (((((((((RExpr.lit 16).mul (RExpr.var 6)).add ((RExpr.lit 8).mul (RExpr.var 4))).add ((RExpr.lit 4).mul (RExpr.var 1))).add ((RExpr.lit 2).mul (RExpr.var 5))).add ((RExpr.lit 16).mul (RExpr.var 7)).neg).add ((RExpr.lit 8).mul (RExpr.var 2)).neg).add ((RExpr.lit 4).mul (RExpr.var 0)).neg).add ((RExpr.lit 2).mul (RExpr.var 3)).neg))).add (RExpr.lit 0).neg) (w5Env [q.c02, q.c20, q.c03, q.c01, q.c30, q.c10, q.c40, q.c04]) rfl
  · apply w5_gap 11 (show -8*(-2*q.c03 - 2*q.c01) + (-16*q.c03 - 4*q.c01) = (0 : Int) by rw [h0, h2] <;> rfl)
    change 12*(q.c01-(0)) = _; exact cert_sound ((RExpr.lit 12).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((((RExpr.lit (-8)).mul (((RExpr.lit (-2)).mul (RExpr.var 1)).add ((RExpr.lit 2).mul (RExpr.var 0)).neg)).add (((RExpr.lit (-16)).mul (RExpr.var 1)).add ((RExpr.lit 4).mul (RExpr.var 0)).neg)).add (RExpr.lit 0).neg) (w5Env [q.c01, q.c03]) rfl

theorem s3_j3o0_even_deg2_deg4_isotropic (q : Planethrough4Coeffs)
    (sg : ∀ a b, planeThrough4 q (-a) (-b) = planeThrough4 q a b)
    (sw : S3Invariant (planeThrough4 q)) (x y : Int) :
    planeThrough4 q x y = q.c00 + q.c20*planeE2 x y + q.c40*(planeE2 x y)^2 := by
  obtain ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13⟩ := planeThrough4_coefficients q sg sw
  unfold planeThrough4; rw [h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, h12, h13]
  rw [w5_pow2]; unfold planeE2; exact cert_sound (((((((((((((((((((RExpr.var 0).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 1)).add ((((((RExpr.lit 2).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 2))).add ((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 1))).add ((((((RExpr.lit 3).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 2))).add ((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 1)).mul (RExpr.var 2))).add (((RExpr.var 3).mul (RExpr.var 1)).mul (RExpr.var 1))).add ((((((RExpr.lit 2).mul (RExpr.var 0)).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 2))).add ((((RExpr.lit 0).mul (RExpr.var 1)).mul (RExpr.var 2)).mul (RExpr.var 2))).add (((RExpr.var 3).mul (RExpr.var 1)).mul (RExpr.var 2))).add ((RExpr.lit 0).mul (RExpr.var 1))).add (((((RExpr.var 0).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 2))).add ((((RExpr.lit 0).mul (RExpr.var 2)).mul (RExpr.var 2)).mul (RExpr.var 2))).add (((RExpr.var 3).mul (RExpr.var 2)).mul (RExpr.var 2))).add ((RExpr.lit 0).mul (RExpr.var 2))).add (RExpr.var 4)) (((RExpr.var 4).add ((RExpr.var 3).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 1).mul (RExpr.var 2))).add ((RExpr.var 2).mul (RExpr.var 2))))).add ((RExpr.var 0).mul (((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 1).mul (RExpr.var 2))).add ((RExpr.var 2).mul (RExpr.var 2))).mul ((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 1).mul (RExpr.var 2))).add ((RExpr.var 2).mul (RExpr.var 2)))))) (w5Env [q.c40, x, y, q.c20, q.c00]) rfl



def Antipodal (P : Form4) : Prop :=
  ∀ x y z w, P (-x) (-y) (-z) (-w) = P x y z w

def Hom4 : Nat → Type
  | 0 => Int
  | n+1 => Hom4 n × Hom4 n × Hom4 n × Hom4 n

def evalHom4 : (n : Nat) → Hom4 n → Int → Int → Int → Int → Int
  | 0, c, _, _, _, _ => c
  | n+1, c, x, y, z, w =>
      x*evalHom4 n c.1 x y z w +
      y*evalHom4 n c.2.1 x y z w +
      z*evalHom4 n c.2.2.1 x y z w +
      w*evalHom4 n c.2.2.2 x y z w

def altSign : Nat → Int
  | 0 => 1
  | n+1 => -altSign n

theorem evalHom4_neg (n : Nat) (c : Hom4 n) (x y z w : Int) :
    evalHom4 n c (-x) (-y) (-z) (-w) = altSign n * evalHom4 n c x y z w := by
  induction n generalizing x y z w with
  | zero =>
      exact (int_one_mul2 c).symm
  | succ n ih =>
      simp only [evalHom4, altSign, ih]
      exact cert_sound (((((RExpr.var 0).neg.mul ((RExpr.var 1).mul (RExpr.var 2))).add ((RExpr.var 3).neg.mul ((RExpr.var 1).mul (RExpr.var 4)))).add ((RExpr.var 5).neg.mul ((RExpr.var 1).mul (RExpr.var 6)))).add ((RExpr.var 7).neg.mul ((RExpr.var 1).mul (RExpr.var 8)))) ((RExpr.var 1).neg.mul (((((RExpr.var 0).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 4))).add ((RExpr.var 5).mul (RExpr.var 6))).add ((RExpr.var 7).mul (RExpr.var 8)))) (w5Env [x, altSign n, evalHom4 n c.fst x y z w, y, evalHom4 n c.snd.fst x y z w, z, evalHom4 n c.snd.snd.fst x y z w, w, evalHom4 n c.snd.snd.snd x y z w]) rfl

theorem antipodal_odd_forces_zero (P : Form4)
    (odd : ∀ x y z w, P (-x) (-y) (-z) (-w) = -P x y z w)
    (inv : Antipodal P) (x y z w : Int) : P x y z w = 0 := by
  have hneg : P x y z w = -P x y z w :=
    ((odd x y z w).symm.trans (inv x y z w)).symm
  apply w5_gap 1 hneg
  change 2*(P x y z w-0) = P x y z w - -P x y z w
  exact cert_sound ((RExpr.lit 2).mul ((RExpr.var 0).add (RExpr.lit 0).neg)) ((RExpr.var 0).add (RExpr.var 0).neg.neg) (w5Env [P x y z w]) rfl

theorem evalHom4_one_odd (c : Hom4 1) (x y z w : Int) :
    evalHom4 1 c (-x) (-y) (-z) (-w) = -evalHom4 1 c x y z w := by
  calc evalHom4 1 c (-x) (-y) (-z) (-w) = altSign 1 * evalHom4 1 c x y z w := evalHom4_neg 1 c x y z w
    _ = -evalHom4 1 c x y z w := by
      change (-1 : Int)*evalHom4 1 c x y z w = -evalHom4 1 c x y z w
      exact cert_sound ((RExpr.lit (-1)).mul (RExpr.var 0)) ((RExpr.var 0).neg) (w5Env [evalHom4 1 c x y z w]) rfl

theorem evalHom4_three_odd (c : Hom4 3) (x y z w : Int) :
    evalHom4 3 c (-x) (-y) (-z) (-w) = -evalHom4 3 c x y z w := by
  calc evalHom4 3 c (-x) (-y) (-z) (-w) = altSign 3 * evalHom4 3 c x y z w := evalHom4_neg 3 c x y z w
    _ = -evalHom4 3 c x y z w := by
      change (-1 : Int)*evalHom4 3 c x y z w = -evalHom4 3 c x y z w
      exact cert_sound ((RExpr.lit (-1)).mul (RExpr.var 0)) ((RExpr.var 0).neg) (w5Env [evalHom4 3 c x y z w]) rfl

theorem evalHom4_five_odd (c : Hom4 5) (x y z w : Int) :
    evalHom4 5 c (-x) (-y) (-z) (-w) = -evalHom4 5 c x y z w := by
  calc evalHom4 5 c (-x) (-y) (-z) (-w) = altSign 5 * evalHom4 5 c x y z w := evalHom4_neg 5 c x y z w
    _ = -evalHom4 5 c x y z w := by
      change (-1 : Int)*evalHom4 5 c x y z w = -evalHom4 5 c x y z w
      exact cert_sound ((RExpr.lit (-1)).mul (RExpr.var 0)) ((RExpr.var 0).neg) (w5Env [evalHom4 5 c x y z w]) rfl

theorem f4_linear_antipodal_vanishes (c : Hom4 1)
    (inv : Antipodal (evalHom4 1 c)) (x y z w : Int) :
    evalHom4 1 c x y z w = 0 :=
  antipodal_odd_forces_zero (evalHom4 1 c) (evalHom4_one_odd c) inv x y z w

theorem f4_cubic_antipodal_vanishes (c : Hom4 3)
    (inv : Antipodal (evalHom4 3 c)) (x y z w : Int) :
    evalHom4 3 c x y z w = 0 :=
  antipodal_odd_forces_zero (evalHom4 3 c) (evalHom4_three_odd c) inv x y z w

theorem f4_quintic_antipodal_vanishes (c : Hom4 5)
    (inv : Antipodal (evalHom4 5 c)) (x y z w : Int) :
    evalHom4 5 c x y z w = 0 :=
  antipodal_odd_forces_zero (evalHom4 5 c) (evalHom4_five_odd c) inv x y z w

def radQuart (a b : Int) (x y z w : Int) : Int :=
  a*p4 x y z w + b*e2sq x y z w

theorem f4_quartic_isotropic (a b : Int)
    (h : radQuart a b 2 0 0 0 = radQuart a b 1 1 1 1) :
    b = 2*a ∧ ∀ x y z w, radQuart a b x y z w = a*(p2 x y z w)^2 := by
  have hb : b = 2*a := by
    apply w5_gap 5 h.symm
    change 6*(b-2*a) = _
    unfold radQuart p4 e2sq
    exact cert_sound ((RExpr.lit 6).mul ((RExpr.var 0).add ((RExpr.lit 2).mul (RExpr.var 1)).neg)) ((((RExpr.var 1).mul ((((((RExpr.lit 1).mul (RExpr.lit 1)).mul ((RExpr.lit 1).mul (RExpr.lit 1))).add (((RExpr.lit 1).mul (RExpr.lit 1)).mul ((RExpr.lit 1).mul (RExpr.lit 1)))).add (((RExpr.lit 1).mul (RExpr.lit 1)).mul ((RExpr.lit 1).mul (RExpr.lit 1)))).add (((RExpr.lit 1).mul (RExpr.lit 1)).mul ((RExpr.lit 1).mul (RExpr.lit 1))))).add ((RExpr.var 0).mul (((((RExpr.lit 1).mul (RExpr.lit 1)).mul ((((RExpr.lit 1).mul (RExpr.lit 1)).add ((RExpr.lit 1).mul (RExpr.lit 1))).add ((RExpr.lit 1).mul (RExpr.lit 1)))).add (((RExpr.lit 1).mul (RExpr.lit 1)).mul (((RExpr.lit 1).mul (RExpr.lit 1)).add ((RExpr.lit 1).mul (RExpr.lit 1))))).add (((RExpr.lit 1).mul (RExpr.lit 1)).mul ((RExpr.lit 1).mul (RExpr.lit 1)))))).add (((RExpr.var 1).mul ((((((RExpr.lit 2).mul (RExpr.lit 2)).mul ((RExpr.lit 2).mul (RExpr.lit 2))).add (((RExpr.lit 0).mul (RExpr.lit 0)).mul ((RExpr.lit 0).mul (RExpr.lit 0)))).add (((RExpr.lit 0).mul (RExpr.lit 0)).mul ((RExpr.lit 0).mul (RExpr.lit 0)))).add (((RExpr.lit 0).mul (RExpr.lit 0)).mul ((RExpr.lit 0).mul (RExpr.lit 0))))).add ((RExpr.var 0).mul (((((RExpr.lit 2).mul (RExpr.lit 2)).mul ((((RExpr.lit 0).mul (RExpr.lit 0)).add ((RExpr.lit 0).mul (RExpr.lit 0))).add ((RExpr.lit 0).mul (RExpr.lit 0)))).add (((RExpr.lit 0).mul (RExpr.lit 0)).mul (((RExpr.lit 0).mul (RExpr.lit 0)).add ((RExpr.lit 0).mul (RExpr.lit 0))))).add (((RExpr.lit 0).mul (RExpr.lit 0)).mul ((RExpr.lit 0).mul (RExpr.lit 0)))))).neg) (w5Env [b, a]) rfl
  refine ⟨hb, ?_⟩
  intro x y z w
  rw [hb, w5_pow2]
  unfold radQuart p2 p4 e2sq
  exact cert_sound (((RExpr.var 0).mul ((((((RExpr.var 1).mul (RExpr.var 1)).mul ((RExpr.var 1).mul (RExpr.var 1))).add (((RExpr.var 2).mul (RExpr.var 2)).mul ((RExpr.var 2).mul (RExpr.var 2)))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 3).mul (RExpr.var 3)))).add (((RExpr.var 4).mul (RExpr.var 4)).mul ((RExpr.var 4).mul (RExpr.var 4))))).add (((RExpr.lit 2).mul (RExpr.var 0)).mul (((((RExpr.var 1).mul (RExpr.var 1)).mul ((((RExpr.var 2).mul (RExpr.var 2)).add ((RExpr.var 3).mul (RExpr.var 3))).add ((RExpr.var 4).mul (RExpr.var 4)))).add (((RExpr.var 2).mul (RExpr.var 2)).mul (((RExpr.var 3).mul (RExpr.var 3)).add ((RExpr.var 4).mul (RExpr.var 4))))).add (((RExpr.var 3).mul (RExpr.var 3)).mul ((RExpr.var 4).mul (RExpr.var 4)))))) ((RExpr.var 0).mul ((((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).add ((RExpr.var 4).mul (RExpr.var 4))).mul (((((RExpr.var 1).mul (RExpr.var 1)).add ((RExpr.var 2).mul (RExpr.var 2))).add ((RExpr.var 3).mul (RExpr.var 3))).add ((RExpr.var 4).mul (RExpr.var 4))))) (w5Env [a, x, y, z, w]) rfl

def det3 (a b : Int) : Int := -a*b*(a+b)
def tr2 (a b : Int) : Int := a*a+b*b+(a+b)*(a+b)

theorem s3_j3o0_det3_invariant_odd_separates :
    S3Invariant det3 ∧
    (∀ a b, det3 (-a) (-b) = -det3 a b) ∧
    det3 2 (-1) = 2 ∧ det3 (-2) 1 = -2 ∧ tr2 2 (-1) = 6 ∧ tr2 (-2) 1 = 6 := by
  constructor
  · constructor
    · intro a b
      unfold det3
      exact cert_sound (((RExpr.var 0).neg.mul (RExpr.var 1)).mul ((RExpr.var 0).add (RExpr.var 1))) (((RExpr.var 1).neg.mul (RExpr.var 0)).mul ((RExpr.var 1).add (RExpr.var 0))) (w5Env [b, a]) rfl
    · intro a b
      unfold det3
      exact cert_sound (((RExpr.var 0).neg.mul ((RExpr.var 0).add (RExpr.var 1)).neg).mul ((RExpr.var 0).add ((RExpr.var 0).add (RExpr.var 1)).neg)) (((RExpr.var 0).neg.mul (RExpr.var 1)).mul ((RExpr.var 0).add (RExpr.var 1))) (w5Env [a, b]) rfl
  constructor
  · intro a b
    unfold det3
    exact cert_sound (((RExpr.var 0).neg.neg.mul (RExpr.var 1).neg).mul ((RExpr.var 0).neg.add (RExpr.var 1).neg)) ((((RExpr.var 0).neg.mul (RExpr.var 1)).mul ((RExpr.var 0).add (RExpr.var 1))).neg) (w5Env [a, b]) rfl
  exact ⟨rfl, rfl, rfl, rfl⟩


/-- The single short-root reflection test suffices even when the quartic
    is supplied in its unrestricted 35-coefficient form. -/
theorem f4_general_quartic_isotropic (q : Quartic4Coeffs)
    (sg : SignInvariant (quartic4 q)) (sw : SwapInvariant (quartic4 q))
    (h : quartic4 q 2 0 0 0 = quartic4 q 1 1 1 1) (x y z w : Int) :
    quartic4 q x y z w = q.c4000 * (p2 x y z w)^2 := by
  have red := b4_quartic_reduction q sg sw
  rw [red, red] at h
  exact (red x y z w).trans ((f4_quartic_isotropic _ _ h).2 x y z w)
