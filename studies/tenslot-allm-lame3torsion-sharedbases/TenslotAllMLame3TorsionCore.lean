import Init

/-!
Exact algebraic identities and finite examples. The all-m claims are DP-defined
count identities under their stated m hypotheses and the collision-entry zero
statement at pairA; neither establishes an all-m rank law. m=7 is formula
arithmetic only, not a rank computation. Historical names in identifiers
are labels, not verified source attribution or novelty claims.
-/

namespace TenslotAllMLame3TorsionCore

/-! =========================================================================
    0. Commutative Ring `CR R`, Multivariate Normalizer, & Exact Arithmetic
    ========================================================================= -/

class CR (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_neg : ∀ a : R, add a (neg a) = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CR
variable {R : Type} [CR R]

def sub (a b : R) : R := add a (neg b)
def sq (a : R) : R := mul a a
def cube (a : R) : R := mul (mul a a) a

def pow (a : R) : Nat → R
  | 0 => one
  | n + 1 => mul a (pow a n)

def ofNat : Nat → R
  | 0 => zero
  | 1 => one
  | n + 1 => add (ofNat n) one

def ofInt : Int → R
  | .ofNat n => ofNat n
  | .negSucc n => neg (ofNat (n + 1))

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : R) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem cancel_left (a b c : R) (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  apply cancel_left (mul a zero)
  rw [← left_distrib, zero_add, add_zero]

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  apply cancel_left (mul a b)
  rw [← left_distrib, add_neg, mul_zero, add_neg]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_zero : neg (zero : R) = zero := by
  apply cancel_left (zero : R)
  rw [add_neg, add_zero]

theorem neg_neg (a : R) : neg (neg a) = a := by
  apply cancel_left (neg a)
  rw [add_neg, neg_add]

theorem neg_add_distrib (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply cancel_left (add a b)
  rw [add_neg]
  symm
  calc add (add a b) (add (neg a) (neg b))
      = add a (add b (add (neg a) (neg b))) := add_assoc _ _ _
    _ = add a (add (neg a) (add b (neg b))) := by rw [← add_assoc b, add_comm b (neg a), add_assoc]
    _ = add (add a (neg a)) (add b (neg b)) := (add_assoc _ _ _).symm
    _ = zero := by rw [add_neg, add_neg, zero_add]

theorem ofNat_succ (n : Nat) : ofNat (R := R) (n + 1) = add (ofNat n) one := by
  cases n with
  | zero => simp [ofNat, zero_add]
  | succ k => rfl

theorem ofNat_add (m n : Nat) : ofNat (R := R) (m + n) = add (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih => rw [Nat.add_succ, ofNat_succ, ofNat_succ, ih, add_assoc]

theorem ofNat_mul (m n : Nat) : ofNat (R := R) (m * n) = mul (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNat_add, ofNat_succ, ih, left_distrib, mul_one]

theorem ofInt_zero : ofInt (R := R) 0 = zero := rfl
theorem ofInt_one : ofInt (R := R) 1 = one := rfl

theorem ofInt_neg (a : Int) : ofInt (R := R) (-a) = neg (ofInt a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ k => rfl
  | negSucc k =>
    change ofNat (k + 1) = neg (neg (ofNat (k + 1)))
    exact (neg_neg _).symm

theorem ofInt_sub_nat (m n : Nat) :
    ofInt (R := R) ((m : Int) - (n : Int)) = sub (ofNat m) (ofNat n) := by
  by_cases h : n ≤ m
  · have hm : m = (m - n) + n := (Nat.sub_add_cancel h).symm
    have h1 : (m : Int) - (n : Int) = ((m - n : Nat) : Int) := by omega
    rw [h1]
    change ofNat (m - n) = add (ofNat m) (neg (ofNat n))
    conv => rhs; rw [hm, ofNat_add, add_assoc, add_neg, add_zero]
  · have hlt : m < n := Nat.lt_of_not_ge h
    have hn : n = m + ((n - m - 1) + 1) := by omega
    have h1 : (m : Int) - (n : Int) = Int.negSucc (n - m - 1) := by omega
    rw [h1]
    change neg (ofNat (n - m - 1 + 1)) = add (ofNat m) (neg (ofNat n))
    conv => rhs; rw [hn, ofNat_add, neg_add_distrib, ← add_assoc, add_neg, zero_add]

theorem ofInt_add (a b : Int) : ofInt (R := R) (a + b) = add (ofInt a) (ofInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_add m n
    | negSucc n =>
      have h : (Int.ofNat m + Int.negSucc n) = (m : Int) - ((n + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h]; exact ofInt_sub_nat m (n + 1)
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : (Int.negSucc m + Int.ofNat n) = (n : Int) - ((m + 1 : Nat) : Int) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [h, add_comm]; exact ofInt_sub_nat n (m + 1)
    | negSucc n =>
      have h : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        simp only [Int.negSucc_eq]; omega
      rw [h]
      change neg (ofNat (m + n + 2)) = add (neg (ofNat (m + 1))) (neg (ofNat (n + 1)))
      have h2 : m + n + 2 = (m + 1) + (n + 1) := by omega
      rw [h2, ofNat_add, neg_add_distrib]

theorem ofInt_mul (a b : Int) : ofInt (R := R) (a * b) = mul (ofInt a) (ofInt b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNat_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -Int.ofNat (m * (n + 1)) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h, ofInt_neg]; change neg (ofNat (m * (n + 1))) = mul (ofNat m) (neg (ofNat (n + 1)))
      rw [ofNat_mul, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -Int.ofNat ((m + 1) * n) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h, ofInt_neg]; change neg (ofNat ((m + 1) * n)) = mul (neg (ofNat (m + 1))) (ofNat n)
      rw [ofNat_mul, neg_mul]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        simp only [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.neg_mul_neg, Int.natCast_mul, Int.natCast_add, Int.natCast_one]
      rw [h]; change ofNat ((m + 1) * (n + 1)) = mul (neg (ofNat (m + 1))) (neg (ofNat (n + 1)))
      rw [ofNat_mul, neg_mul, mul_neg, neg_neg]

theorem pow_add (a : R) (m n : Nat) : pow a (m + n) = mul (pow a m) (pow a n) := by
  induction m with
  | zero => simp [pow, one_mul]
  | succ k ih => rw [Nat.succ_add, pow, pow, ih, mul_assoc]

end CR

instance : CR Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := fun a => Int.add_right_neg a
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

private theorem cr_ofNat_int (n : Nat) : CR.ofNat (R := Int) n = (n : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [CR.ofNat_succ, ih]
    change (k : Int) + 1 = ((k + 1 : Nat) : Int)
    omega

private theorem cr_ofInt_int (c : Int) : CR.ofInt (R := Int) c = c := by
  cases c with
  | ofNat n => exact cr_ofNat_int n
  | negSucc n =>
    change -(CR.ofNat (R := Int) (n + 1)) = Int.negSucc n
    rw [cr_ofNat_int, Int.negSucc_eq]
    omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hlt : x < 0 := by omega
    exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hlt hlt)

private theorem int_sq_pos (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have hlt : x < 0 := by omega
    exact Int.mul_pos_of_neg_of_neg hlt hlt

-- Sparse multivariate polynomial normalizer over any `CR R` (pure `Bool` comparisons -> fast kernel whnf!)
abbrev Mon := List Nat

def intIsZero : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

private theorem intIsZero_eq_true (c : Int) (h : intIsZero c = true) : c = 0 := by
  cases c with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

private theorem nat_eq_of_ble_succ_false : ∀ v w : Nat,
    Nat.ble (v + 1) w = false → Nat.ble (w + 1) v = false → v = w
  | 0, 0, _, _ => rfl
  | 0, _ + 1, h, _ => by cases h
  | _ + 1, 0, _, h => by cases h
  | v + 1, w + 1, h1, h2 =>
    congrArg Nat.succ (nat_eq_of_ble_succ_false v w h1 h2)

def insertVar (v : Nat) : Mon → Mon
  | [] => [v]
  | w :: ws => match Nat.ble v w with | true => v :: w :: ws | false => w :: insertVar v ws

def mulMon : Mon → Mon → Mon
  | [], m2 => m2
  | v :: vs, m2 => insertVar v (mulMon vs m2)

def monCmp : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | v :: vs, w :: ws =>
    match Nat.ble (v + 1) w with
    | true => .lt
    | false => match Nat.ble (w + 1) v with | true => .gt | false => monCmp vs ws

abbrev SPoly := List (Mon × Int)

def addTerm (m : Mon) (c : Int) : SPoly → SPoly
  | [] => match intIsZero c with | true => [] | false => [(m, c)]
  | (m', c') :: rest =>
    match monCmp m m' with
    | .lt => match intIsZero c with | true => (m', c') :: rest | false => (m, c) :: (m', c') :: rest
    | .eq =>
      let s := c + c'
      match intIsZero s with | true => rest | false => (m', s) :: rest
    | .gt => (m', c') :: addTerm m c rest

def addSPoly : SPoly → SPoly → SPoly
  | [], q => q
  | (m, c) :: rest, q => addTerm m c (addSPoly rest q)

def negSPoly (p : SPoly) : SPoly := p.map fun (m, c) => (m, -c)

def mulTermSPoly (m : Mon) (c : Int) : SPoly → SPoly
  | [] => []
  | (m', c') :: rest => addTerm (mulMon m m') (c * c') (mulTermSPoly m c rest)

def mulSPoly : SPoly → SPoly → SPoly
  | [], _ => []
  | (m, c) :: rest, q => addSPoly (mulTermSPoly m c q) (mulSPoly rest q)

inductive RExpr where
  | const (c : Int)
  | var (i : Nat)
  | add (a b : RExpr)
  | neg (a : RExpr)
  | sub (a b : RExpr)
  | mul (a b : RExpr)

def toSPoly : RExpr → SPoly
  | .const c => match intIsZero c with | true => [] | false => [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addSPoly (toSPoly a) (toSPoly b)
  | .neg a => negSPoly (toSPoly a)
  | .sub a b => addSPoly (toSPoly a) (negSPoly (toSPoly b))
  | .mul a b => mulSPoly (toSPoly a) (toSPoly b)

section PolyEval
variable {R : Type} [CR R]

def evalMon (env : Nat → R) : Mon → R
  | [] => CR.one
  | v :: vs => CR.mul (env v) (evalMon env vs)

def evalSPoly (env : Nat → R) : SPoly → R
  | [] => CR.zero
  | (m, c) :: rest => CR.add (CR.mul (CR.ofInt c) (evalMon env m)) (evalSPoly env rest)

def evalRExpr (env : Nat → R) : RExpr → R
  | .const c => CR.ofInt c
  | .var i => env i
  | .add a b => CR.add (evalRExpr env a) (evalRExpr env b)
  | .neg a => CR.neg (evalRExpr env a)
  | .sub a b => CR.sub (evalRExpr env a) (evalRExpr env b)
  | .mul a b => CR.mul (evalRExpr env a) (evalRExpr env b)

private theorem evalMon_insert (env : Nat → R) (v : Nat) (m : Mon) :
    evalMon env (insertVar v m) = CR.mul (env v) (evalMon env m) := by
  induction m with
  | nil => rfl
  | cons w ws ih =>
    simp only [insertVar]
    cases Nat.ble v w with
    | true => rfl
    | false =>
      simp only [evalMon, ih]
      rw [← CR.mul_assoc, CR.mul_comm (env w) (env v), CR.mul_assoc]

private theorem evalMon_mul (env : Nat → R) (m1 m2 : Mon) :
    evalMon env (mulMon m1 m2) = CR.mul (evalMon env m1) (evalMon env m2) := by
  induction m1 with
  | nil => simp [mulMon, evalMon, CR.one_mul]
  | cons v vs ih => simp only [mulMon, evalMon, evalMon_insert, ih, CR.mul_assoc]

private theorem monCmp_eq (m1 m2 : Mon) (h : monCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => simp [monCmp] at h
  | cons v vs ih =>
    cases m2 with
    | nil => simp [monCmp] at h
    | cons w ws =>
      simp only [monCmp] at h
      cases h1 : Nat.ble (v + 1) w with
      | true => rw [h1] at h; cases h
      | false =>
        rw [h1] at h
        cases h2 : Nat.ble (w + 1) v with
        | true => rw [h2] at h; cases h
        | false =>
          rw [h2] at h
          have hv : v = w := nat_eq_of_ble_succ_false v w h1 h2
          subst hv
          exact congrArg (v :: ·) (ih ws h)

private theorem evalSPoly_addTerm (env : Nat → R) (m : Mon) (c : Int) (p : SPoly) :
    evalSPoly env (addTerm m c p) = CR.add (CR.mul (CR.ofInt c) (evalMon env m)) (evalSPoly env p) := by
  induction p with
  | nil =>
    simp only [addTerm]
    cases hc : intIsZero c with
    | true =>
      have hc0 : c = 0 := intIsZero_eq_true c hc
      subst hc0; simp only [evalSPoly, CR.ofInt_zero, CR.zero_mul, CR.zero_add]
    | false =>
      simp only [evalSPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [addTerm]
    cases hcmp : monCmp m m' with
    | lt =>
      cases hc : intIsZero c with
      | true =>
        have hc0 : c = 0 := intIsZero_eq_true c hc
        subst hc0; simp only [CR.ofInt_zero, CR.zero_mul, CR.zero_add]
      | false =>
        simp only [evalSPoly]
    | eq =>
      have hm : m = m' := monCmp_eq m m' hcmp
      subst hm
      cases hs : intIsZero (c + c') with
      | true =>
        have hs0 : c + c' = 0 := intIsZero_eq_true (c + c') hs
        simp only [evalSPoly]
        rw [← CR.add_assoc, ← CR.right_distrib, ← CR.ofInt_add, hs0, CR.ofInt_zero, CR.zero_mul, CR.zero_add]
      | false =>
        simp only [evalSPoly]
        rw [← CR.add_assoc, ← CR.right_distrib, ← CR.ofInt_add]
    | gt =>
      simp only [evalSPoly, ih]
      rw [← CR.add_assoc, CR.add_comm (CR.mul (CR.ofInt c') (evalMon env m')), CR.add_assoc]

private theorem evalSPoly_add (env : Nat → R) (p q : SPoly) :
    evalSPoly env (addSPoly p q) = CR.add (evalSPoly env p) (evalSPoly env q) := by
  induction p with
  | nil => simp [addSPoly, evalSPoly, CR.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [addSPoly, evalSPoly, evalSPoly_addTerm, ih, CR.add_assoc]

private theorem evalSPoly_neg (env : Nat → R) (p : SPoly) :
    evalSPoly env (negSPoly p) = CR.neg (evalSPoly env p) := by
  induction p with
  | nil => simp [negSPoly, evalSPoly, CR.neg_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    change evalSPoly env ((m, -c) :: negSPoly tl) = CR.neg (evalSPoly env ((m, c) :: tl))
    simp only [evalSPoly, ih, CR.ofInt_neg, CR.neg_mul, CR.neg_add_distrib]

private theorem evalSPoly_mulTerm (env : Nat → R) (m : Mon) (c : Int) (q : SPoly) :
    evalSPoly env (mulTermSPoly m c q) = CR.mul (CR.mul (CR.ofInt c) (evalMon env m)) (evalSPoly env q) := by
  induction q with
  | nil => simp [mulTermSPoly, evalSPoly, CR.mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [mulTermSPoly, evalSPoly, evalSPoly_addTerm, ih, CR.left_distrib, evalMon_mul, CR.ofInt_mul]
    have hterm : CR.mul (CR.mul (CR.ofInt c) (CR.ofInt c')) (CR.mul (evalMon env m) (evalMon env m'))
        = CR.mul (CR.mul (CR.ofInt c) (evalMon env m)) (CR.mul (CR.ofInt c') (evalMon env m')) := by
      rw [CR.mul_assoc (CR.ofInt c), ← CR.mul_assoc (CR.ofInt c'), CR.mul_comm (CR.ofInt c') (evalMon env m),
          CR.mul_assoc (evalMon env m), ← CR.mul_assoc (CR.ofInt c)]
    rw [hterm]

private theorem evalSPoly_mul (env : Nat → R) (p q : SPoly) :
    evalSPoly env (mulSPoly p q) = CR.mul (evalSPoly env p) (evalSPoly env q) := by
  induction p with
  | nil => simp [mulSPoly, evalSPoly, CR.zero_mul]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [mulSPoly, evalSPoly, evalSPoly_add, evalSPoly_mulTerm, ih, CR.right_distrib]

private theorem evalSPoly_toSPoly (env : Nat → R) (e : RExpr) :
    evalSPoly env (toSPoly e) = evalRExpr env e := by
  induction e with
  | const c =>
    simp only [toSPoly, evalRExpr]
    cases hc : intIsZero c with
    | true =>
      have hc0 : c = 0 := intIsZero_eq_true c hc
      subst hc0; rfl
    | false =>
      change CR.add (CR.mul (CR.ofInt c) CR.one) CR.zero = CR.ofInt c
      rw [CR.mul_one, CR.add_zero]
  | var i =>
    simp only [toSPoly, evalSPoly, evalMon, evalRExpr, CR.ofInt_one, CR.one_mul, CR.mul_one, CR.add_zero]
  | add a b iha ihb => simp only [toSPoly, evalRExpr, evalSPoly_add, iha, ihb]
  | neg a iha => simp only [toSPoly, evalRExpr, evalSPoly_neg, iha]
  | sub a b iha ihb => simp only [toSPoly, evalRExpr, evalSPoly_add, evalSPoly_neg, iha, ihb]; rfl
  | mul a b iha ihb => simp only [toSPoly, evalRExpr, evalSPoly_mul, iha, ihb]

theorem rexpr_eq_of_norm (env : Nat → R) (e1 e2 : RExpr)
    (h : toSPoly e1 = toSPoly e2) : evalRExpr env e1 = evalRExpr env e2 := by
  rw [← evalSPoly_toSPoly, ← evalSPoly_toSPoly, h]

end PolyEval

-- Univariate integer polynomials (low-to-high coefficients) + universal CR evaluation
def upolyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: upolyAdd p q

def upolyScale (c : Int) (p : List Int) : List Int := p.map (c * ·)

def upolyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => upolyAdd (upolyScale a q) (0 :: upolyMul p q)

def upolyEval {R : Type} [CR R] (x : R) : List Int → R
  | [] => CR.zero
  | a :: rest => CR.add (CR.ofInt a) (CR.mul x (upolyEval x rest))

private theorem upolyEval_add {R : Type} [CR R] (x : R) (p q : List Int) :
    upolyEval x (upolyAdd p q) = CR.add (upolyEval x p) (upolyEval x q) := by
  induction p generalizing q with
  | nil => simp [upolyAdd, upolyEval, CR.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [upolyAdd, upolyEval, CR.add_zero]
    | cons b q =>
      simp only [upolyAdd, upolyEval, ih, CR.ofInt_add, CR.left_distrib]
      rw [CR.add_assoc (CR.ofInt a), ← CR.add_assoc (CR.ofInt b),
          CR.add_comm (CR.ofInt b) (CR.mul x (upolyEval x p)), CR.add_assoc, ← CR.add_assoc]

private theorem upolyEval_scale {R : Type} [CR R] (x : R) (c : Int) (p : List Int) :
    upolyEval x (upolyScale c p) = CR.mul (CR.ofInt c) (upolyEval x p) := by
  induction p with
  | nil => simp [upolyScale, upolyEval, CR.mul_zero]
  | cons a p ih =>
    change upolyEval x ((c * a) :: upolyScale c p) = CR.mul (CR.ofInt c) (upolyEval x (a :: p))
    simp only [upolyEval, ih, CR.ofInt_mul, CR.left_distrib]
    rw [← CR.mul_assoc x (CR.ofInt c), CR.mul_comm x (CR.ofInt c), CR.mul_assoc]

theorem upolyEval_mul {R : Type} [CR R] (x : R) (p q : List Int) :
    upolyEval x (upolyMul p q) = CR.mul (upolyEval x p) (upolyEval x q) := by
  induction p with
  | nil => simp [upolyMul, upolyEval, CR.zero_mul]
  | cons a p ih =>
    simp only [upolyMul, upolyEval_add, upolyEval_scale, upolyEval, ih, CR.ofInt_zero, CR.zero_add]
    rw [CR.right_distrib, CR.mul_assoc]

-- Exact reduced rational numbers Q (for Levi-Civita curvature & Sylvester Bareiss)
structure Q where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

def qNorm (n : Int) (d : Nat) : Q :=
  if d == 0 then ⟨0, 1⟩
  else if n == 0 then ⟨0, 1⟩
  else
    let g := Nat.gcd n.natAbs d
    ⟨n / (g : Int), d / g⟩

def qInt (n : Int) : Q := ⟨n, 1⟩
def qAdd (a b : Q) : Q := qNorm (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den)
def qNeg (a : Q) : Q := ⟨-a.num, a.den⟩
def qSub (a b : Q) : Q := qAdd a (qNeg b)
def qMul (a b : Q) : Q := qNorm (a.num * b.num) (a.den * b.den)
def qDiv (a b : Q) : Q :=
  if b.num ≥ 0 then qNorm (a.num * (b.den : Int)) (a.den * b.num.natAbs)
  else qNorm (-a.num * (b.den : Int)) (a.den * b.num.natAbs)

/-! =========================================================================
    Exact polynomial and rational certificates
    ========================================================================= -/

/-- Integer polynomial coefficients, low degree first. -/
abbrev IntPoly := List Int

def deltaPoly : IntPoly := [2275, -5380, 4508, -1568, 192]
def lamePNpoly : IntPoly := [-2690, 4508, -2352, 384]

def upolyDeriv : IntPoly → IntPoly
  | [] => []
  | _ :: p => upolyDerivAux 1 p
where
  upolyDerivAux (i : Nat) : IntPoly → IntPoly
    | [] => []
    | a :: p => (i * a) :: upolyDerivAux (i + 1) p

def upolyHalfDeriv (p : IntPoly) : IntPoly :=
  (upolyDeriv p).map (fun c => c / 2)

theorem deltaPoly_factors : deltaPoly =
    upolyMul (upolyMul [-5, 2] [-13, 4]) (upolyMul [-5, 4] [-7, 6]) := by
  rfl

theorem lame_delta_p_eq_half_derivative : lamePNpoly = upolyHalfDeriv deltaPoly := by
  rfl

/-- The factorized and expanded quartic agree for every integer input. -/
theorem delta_factor_identity (y : Int) :
    (2 * y - 5) * (4 * y - 13) * (4 * y - 5) * (6 * y - 7) =
      192 * (y * y * y * y) - 1568 * (y * y * y) + 4508 * (y * y) - 5380 * y + 2275 := by
  let env : Nat → Int := fun _ => y
  let Y : RExpr := .var 0
  let lhs : RExpr := .mul
    (.mul (.mul (.sub (.mul (.const 2) Y) (.const 5))
      (.sub (.mul (.const 4) Y) (.const 13)))
      (.sub (.mul (.const 4) Y) (.const 5)))
    (.sub (.mul (.const 6) Y) (.const 7))
  let rhs : RExpr := .add
    (.sub
      (.add
        (.sub (.mul (.const 192) (.mul Y (.mul Y (.mul Y Y))))
          (.mul (.const 1568) (.mul Y (.mul Y Y))))
        (.mul (.const 4508) (.mul Y Y)))
      (.mul (.const 5380) Y))
    (.const 2275)
  have h := rexpr_eq_of_norm (R := Int) env lhs rhs rfl
  have hsub : ∀ x z : Int, x + z.neg = x - z := fun _ _ => rfl
  simpa [env, Y, lhs, rhs, evalRExpr, cr_ofInt_int, CR.add, CR.sub, CR.mul, CR.neg, hsub,
    Int.add_assoc, Int.mul_assoc] using h

/-- The cubic torsion witness is a universal polynomial identity. -/
theorem torsion_cubic_identity (y : Int) :
    (6 * y - 7) * (12 * y - 35) * (12 * y - 35) - 200 =
      27 * (2 * y - 5) * (4 * y - 13) * (4 * y - 5) := by
  let env : Nat → Int := fun _ => y
  let Y : RExpr := .var 0
  let lhs : RExpr := .sub
    (.mul (.mul (.sub (.mul (.const 6) Y) (.const 7))
      (.sub (.mul (.const 12) Y) (.const 35)))
      (.sub (.mul (.const 12) Y) (.const 35)))
    (.const 200)
  let rhs : RExpr := .mul (.mul (.mul (.const 27)
    (.sub (.mul (.const 2) Y) (.const 5)))
    (.sub (.mul (.const 4) Y) (.const 13)))
    (.sub (.mul (.const 4) Y) (.const 5))
  have h := rexpr_eq_of_norm (R := Int) env lhs rhs rfl
  have hsub : ∀ x z : Int, x + z.neg = x - z := fun _ _ => rfl
  simpa [env, Y, lhs, rhs, evalRExpr, cr_ofInt_int, CR.add, CR.sub, CR.mul, CR.neg, hsub,
    Int.add_assoc, Int.mul_assoc] using h

/-- The scaled indicial polynomial factors over the integers. -/
theorem indicial_factor_identity (r : Int) :
    r * r + 4 * r + 3 = (r + 1) * (r + 3) := by
  let env : Nat → Int := fun _ => r
  let R : RExpr := .var 0
  let lhs : RExpr := .add (.add (.mul R R) (.mul (.const 4) R)) (.const 3)
  let rhs : RExpr := .mul (.add R (.const 1)) (.add R (.const 3))
  have h := rexpr_eq_of_norm (R := Int) env lhs rhs rfl
  have hsub : ∀ x z : Int, x + z.neg = x - z := fun _ _ => rfl
  simpa [env, R, lhs, rhs, evalRExpr, cr_ofInt_int, CR.add, CR.sub, CR.mul, CR.neg, hsub] using h

/-! =========================================================================
    Exact reduced rationals and the elliptic group-law witness
    ========================================================================= -/

def qPow (a : Q) : Nat → Q
  | 0 => qInt 1
  | n + 1 => qMul a (qPow a n)

def qOfRat (n : Int) (d : Nat) : Q := qNorm n d

def crossRatio (r1 r2 r3 r4 : Q) : Q :=
  qDiv (qMul (qSub r3 r1) (qSub r4 r2)) (qMul (qSub r3 r2) (qSub r4 r1))

def lambdaWitness : Q := crossRatio (qOfRat 7 6) (qOfRat 5 4) (qOfRat 5 2) (qOfRat 13 4)

def jFromLambda (l : Q) : Q :=
  qDiv (qMul (qInt 256) (qPow (qAdd (qSub (qPow l 2) l) (qInt 1)) 3))
    (qMul (qPow l 2) (qPow (qSub l (qInt 1)) 2))

theorem lambda_eq_128_125 : lambdaWitness = qOfRat 128 125 := by
  decide

theorem j_invariant_exact : jFromLambda lambdaWitness = qOfRat ((7 * 2287) ^ 3) (2 ^ 6 * 3 ^ 2 * 5 ^ 6) := by
  decide

inductive EP where
  | infinity
  | affine (x y : Q)
  deriving DecidableEq, Repr

def eO : EP := .infinity
def eNeg : EP → EP
  | .infinity => .infinity
  | .affine x y => .affine x (qNeg y)

def eA2 : Q := qInt 3969
def eA4 : Q := qInt 1360800
def eA6 : Q := qInt 116640000

def eOnCurve : EP → Bool
  | .infinity => true
  | .affine x y =>
      qMul y y == qAdd (qAdd (qAdd (qPow x 3) (qMul eA2 (qPow x 2))) (qMul eA4 x)) eA6

def eSlope (p1 p2 : EP) : Q :=
  match p1, p2 with
  | .affine x1 y1, .affine x2 y2 =>
      if x1 == x2 && y1 == y2 then
        qDiv (qAdd (qAdd (qMul (qInt 3) (qPow x1 2)) (qMul (qInt 2) (qMul eA2 x1))) eA4)
          (qMul (qInt 2) y1)
      else qDiv (qSub y2 y1) (qSub x2 x1)
  | _, _ => qInt 0

def eAdd (p1 p2 : EP) : EP :=
  match p1, p2 with
  | .infinity, p => p
  | p, .infinity => p
  | .affine x1 y1, .affine x2 y2 =>
      if x1 == x2 && y1 == qNeg y2 then .infinity
      else
        let l := eSlope p1 p2
        let x3 := qSub (qSub (qSub (qPow l 2) eA2) x1) x2
        let y3 := qSub (qMul l (qSub x1 x3)) y1
        .affine x3 y3

def eDouble (p : EP) : EP := eAdd p p
def eThree (p : EP) : EP := eAdd p (eDouble p)

def pPlus : EP := .affine (qInt 0) (qInt 10800)

theorem pPlus_on_curve : eOnCurve pPlus = true := by decide
theorem pPlus_double_eq_neg : eDouble pPlus = eNeg pPlus := by decide
theorem pPlus_three_eq_O : eThree pPlus = eO := by decide
theorem pPlus_ne_O : pPlus ≠ eO := by decide
theorem pPlus_two_ne_O : eDouble pPlus ≠ eO := by decide

/-- Exact order in the computed prime-order group law: neither P nor 2P is O, while 3P is O. -/
theorem pPlus_exact_order_three : pPlus ≠ eO ∧ eDouble pPlus ≠ eO ∧ eThree pPlus = eO := by
  exact ⟨pPlus_ne_O, pPlus_two_ne_O, pPlus_three_eq_O⟩

/-! =========================================================================
    Gaussian/Isserlis moment computation
    ========================================================================= -/

def qSum : List Q → Q
  | [] => qInt 0
  | a :: as => qAdd a (qSum as)

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

def qFactorial (n : Nat) : Q := qInt (factorial n)

def chi2Product (d : Nat) : Nat → Int
  | 0 => 1
  | r + 1 => (d + 2 * r) * chi2Product d r

def gaussianTerm (a b c n q12 q13 q23 : Nat) : Q :=
  if q12 + q13 > a || q12 + q23 > b || q13 + q23 > c then qInt 0
  else
    let rem1 := a - q12 - q13
    let rem2 := b - q12 - q23
    let rem3 := c - q13 - q23
    if rem1 % 2 != 0 || rem2 % 2 != 0 || rem3 % 2 != 0 then qInt 0
    else
      let p1 := rem1 / 2
      let p2 := rem2 / 2
      let p3 := rem3 / 2
      let v := qDiv (qInt (n - 1)) (qInt n)
      let cov := qDiv (qInt (-1)) (qInt n)
      let numerator := qMul (qPow (qDiv v (qInt 2)) (p1 + p2 + p3))
        (qPow cov (q12 + q13 + q23))
      let denominator := qInt (factorial p1 * factorial p2 * factorial p3 *
        factorial q12 * factorial q13 * factorial q23)
      qDiv numerator denominator

def gaussianMoment3 (a b c n : Nat) : Q :=
  let terms := (List.range (a + 1)).flatMap fun q12 =>
    (List.range (a + 1)).flatMap fun q13 =>
      (List.range (b + 1)).map fun q23 => gaussianTerm a b c n q12 q13 q23
  qMul (qInt (factorial a * factorial b * factorial c)) (qSum terms)

def qSumRangeAux (f : Nat → Q) (lo hi fuel : Nat) : Q :=
  match fuel with
  | 0 => qInt 0
  | fuel + 1 =>
    if hi ≤ lo then qInt 0
    else if hi = lo + 1 then f lo
    else
      let mid := lo + (hi - lo) / 2
      qAdd (qSumRangeAux f lo mid fuel) (qSumRangeAux f mid hi fuel)

def qSumRange (f : Nat → Q) (hi : Nat) : Q :=
  qSumRangeAux f 0 hi (hi + 1)

def gaussianMoment3Chunked (a b c n : Nat) : Q :=
  qMul (qInt (factorial a * factorial b * factorial c))
    (qSumRange (fun q12 =>
      qSumRange (fun q13 =>
        qSumRange (fun q23 => gaussianTerm a b c n q12 q13 q23) (b + 1)) (a + 1)) (a + 1))

def kurtosisMoment1 : Q :=
  qDiv (qMul (qInt 5) (qMul (qInt 5) (gaussianMoment3 4 0 0 5))) (qInt (chi2Product 4 2))

def kurtosisMoment2 : Q :=
  let s2 := qAdd (qMul (qInt 5) (gaussianMoment3Chunked 8 0 0 5))
    (qMul (qInt 20) (gaussianMoment3Chunked 4 4 0 5))
  qDiv (qMul (qInt 25) s2) (qInt (chi2Product 4 4))

def kurtosisMoment3 : Q :=
  let s3 := qAdd
    (qAdd (qMul (qInt 5) (gaussianMoment3Chunked 12 0 0 5))
      (qMul (qInt 60) (gaussianMoment3Chunked 8 4 0 5)))
    (qMul (qInt 60) (gaussianMoment3Chunked 4 4 4 5))
  qDiv (qMul (qInt 125) s3) (qInt (chi2Product 4 6))

theorem kurtosisMoment1_eq : kurtosisMoment1 = qOfRat 2 1 := by
  decide

theorem kurtosisMoment2_eq : kurtosisMoment2 = qOfRat 17 4 := by
  have h8 : gaussianMoment3Chunked 8 0 0 5 = qOfRat 5376 125 := by
    decide
  have h44 : gaussianMoment3Chunked 4 4 0 5 = qOfRat 696 125 := by
    decide
  change qDiv (qMul (qInt 25) (qAdd (qMul (qInt 5) (gaussianMoment3Chunked 8 0 0 5))
    (qMul (qInt 20) (gaussianMoment3Chunked 4 4 0 5)))) (qInt (chi2Product 4 4)) = qOfRat 17 4
  rw [h8, h44]
  decide

theorem kurtosisMoment3_eq : kurtosisMoment3 = qOfRat 267 28 := by
  have h12 : gaussianMoment3Chunked 12 0 0 5 = qOfRat 8515584 3125 := by
    decide
  have h84 : gaussianMoment3Chunked 8 4 0 5 = qOfRat 532224 3125 := by
    decide
  have h444 : gaussianMoment3Chunked 4 4 4 5 = qOfRat 39744 3125 := by
    decide
  change qDiv (qMul (qInt 125) (qAdd (qAdd (qMul (qInt 5) (gaussianMoment3Chunked 12 0 0 5))
    (qMul (qInt 60) (gaussianMoment3Chunked 8 4 0 5))) (qMul (qInt 60) (gaussianMoment3Chunked 4 4 4 5))))
    (qInt (chi2Product 4 6)) = qOfRat 267 28
  rw [h12, h84, h444]
  decide

theorem kurtosis_moments_n5 :
    kurtosisMoment1 = qOfRat 2 1 ∧ kurtosisMoment2 = qOfRat 17 4 ∧ kurtosisMoment3 = qOfRat 267 28 :=
  ⟨kurtosisMoment1_eq, kurtosisMoment2_eq, kurtosisMoment3_eq⟩

def indicialPoly (rho : Q) : Q :=
  qAdd (qAdd (qMul (qInt 192) (qMul rho (qSub rho (qInt 1))))
    (qMul (qInt 384) rho)) (qInt 36)

def l2InfinityExponents : List Q := [qOfRat (-1) 4, qOfRat (-3) 4]
def l5InfinityExponents : List Q := [qOfRat (-1) 2, qInt (-1), qOfRat (-3) 2]

theorem l2_indicial_roots :
    indicialPoly (qOfRat (-1) 4) = qInt 0 ∧ indicialPoly (qOfRat (-3) 4) = qInt 0 := by
  decide

theorem l5_exponents_are_symmetric_square_sums :
    l5InfinityExponents = [
      qAdd (qOfRat (-1) 4) (qOfRat (-1) 4),
      qAdd (qOfRat (-1) 4) (qOfRat (-3) 4),
      qAdd (qOfRat (-3) 4) (qOfRat (-3) 4)] := by
  decide

/-- Characteristic polynomial of diag(-1,1,-1), as a universal integer identity. -/
theorem symmetric_square_monodromy_char_poly (lam : Int) :
    (lam - 1) * (lam + 1) * (lam + 1) = lam * lam * lam + lam * lam - lam - 1 := by
  let env : Nat → Int := fun _ => lam
  let L : RExpr := .var 0
  let lhs : RExpr := .mul (.mul (.sub L (.const 1)) (.add L (.const 1))) (.add L (.const 1))
  let rhs : RExpr := .sub (.sub (.add (.mul (.mul L L) L) (.mul L L)) L) (.const 1)
  have h := rexpr_eq_of_norm (R := Int) env lhs rhs rfl
  have hsub : ∀ x z : Int, x + z.neg = x - z := fun _ _ => rfl
  simpa [env, L, lhs, rhs, evalRExpr, cr_ofInt_int, CR.add, CR.sub, CR.mul, CR.neg, hsub,
    Int.add_assoc, Int.mul_assoc] using h

/-! =========================================================================
    Even-subset and binomial filtration counters
    ========================================================================= -/

/-- `(E,O)` counts even and odd subsets. Adding one element gives `(E+O,E+O)`. -/
def evenOddCounts : Nat → Nat × Nat
  | 0 => (1, 0)
  | m + 1 =>
      let p := evenOddCounts m
      (p.1 + p.2, p.1 + p.2)

theorem two_pow_succ (m : Nat) : 2 ^ (m + 1) = 2 ^ m * 2 := rfl

theorem evenOddCounts_sum (m : Nat) :
    (evenOddCounts m).1 + (evenOddCounts m).2 = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [evenOddCounts]
      rw [two_pow_succ]
      omega

theorem evenOddCounts_succ (m : Nat) : evenOddCounts (m + 1) = (2 ^ m, 2 ^ m) := by
  dsimp only [evenOddCounts]
  rw [evenOddCounts_sum m]

def nonemptyEvenCount (m : Nat) : Nat := (evenOddCounts m).1 - 1

theorem nonemptyEvenCount_eq (m : Nat) (hm : 1 ≤ m) : nonemptyEvenCount m = 2 ^ (m - 1) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [nonemptyEvenCount, evenOddCounts_succ]
  rfl

def cumulativeBinomial (m k : Nat) : Nat :=
  (List.range k).foldr (fun j s => natChoose m (2 * (j + 1)) + s) 0

def filtrationTable : List (Nat × List Nat) :=
  (List.range 11).filter (fun m => 3 ≤ m) |>.map fun m =>
    (m, 0 :: (List.range (m / 2)).map (fun i => cumulativeBinomial m (i + 1)))

theorem filtration_table_m3_through_m10 : filtrationTable = [
    (3, [0, 3]),
    (4, [0, 6, 7]),
    (5, [0, 10, 15]),
    (6, [0, 15, 30, 31]),
    (7, [0, 21, 56, 63]),
    (8, [0, 28, 98, 126, 127]),
    (9, [0, 36, 162, 246, 255]),
    (10, [0, 45, 255, 465, 510, 511])] := by
  decide

/-! =========================================================================
    DP-defined path-count identities and m=7 predicted-rank arithmetic
    ========================================================================= -/

def dyckDpStep (h : Nat) (dp : List Nat) : List Nat :=
  match h with
  | 0 => [0]
  | 1 => [dp.getD 1 0, dp.getD 0 0]
  | 2 => [dp.getD 1 0, dp.getD 0 0 + dp.getD 2 0, dp.getD 1 0]
  | h =>
      (List.range (h + 1)).map fun y =>
        (if y > 0 then dp.getD (y - 1) 0 else 0) +
        (if y < h then dp.getD (y + 1) 0 else 0)

def dyckState (steps h : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [1] (fun _ state => dyckDpStep h state) steps

def dyckHeightLE (m h : Nat) : Nat :=
  (dyckState (2 * m) h).getD 0 0

theorem dyckState_add_two (steps h : Nat) :
    dyckState (steps + 2) h = dyckDpStep h (dyckDpStep h (dyckState steps h)) := by
  rw [show steps + 2 = (steps + 1) + 1 by omega]
  rfl

theorem dyckDpStep_one_two_getD_zero (dp : List Nat) :
    (dyckDpStep 1 (dyckDpStep 1 dp)).getD 0 0 = dp.getD 0 0 := by
  cases dp with
  | nil => rfl
  | cons a dp =>
      cases dp with
      | nil => simp [dyckDpStep, List.getD]
      | cons b dp => simp [dyckDpStep, List.getD]

theorem dyckDpStep_two_two (a : Nat) :
    dyckDpStep 2 (dyckDpStep 2 [a, 0, a]) = [a + a, 0, a + a] := by
  simp only [dyckDpStep, List.getD_cons_zero, List.getD_cons_succ]

theorem dyckState_two_mul_one : ∀ m : Nat, 1 ≤ m → dyckState (2 * m) 1 = [1, 0]
  | 1, _ => by decide
  | m + 2, _ => by
      have ih := dyckState_two_mul_one (m + 1) (by omega)
      rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, dyckState_add_two, ih]
      rfl

theorem dyckHeightLE_one (m : Nat) (hm : 1 ≤ m) : dyckHeightLE m 1 = 1 := by
  rw [dyckHeightLE, dyckState_two_mul_one m hm]
  rfl

theorem dyckState_two_mul_two : ∀ m : Nat, 1 ≤ m →
    dyckState (2 * m) 2 = [2 ^ (m - 1), 0, 2 ^ (m - 1)]
  | 1, _ => by decide
  | m + 2, _ => by
      have ih := dyckState_two_mul_two (m + 1) (by omega)
      rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, dyckState_add_two, ih]
      have hpow : 2 ^ (m + 2 - 1) = 2 ^ (m + 1 - 1) + 2 ^ (m + 1 - 1) := by
        rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
          two_pow_succ]
        omega
      rw [dyckDpStep_two_two, hpow]

theorem dyckHeightLE_two (m : Nat) (hm : 1 ≤ m) : dyckHeightLE m 2 = 2 ^ (m - 1) := by
  rw [dyckHeightLE, dyckState_two_mul_two m hm]
  rfl

def dyckHeightLEInt (m : Nat) (h : Int) : Nat :=
  if h < 0 then 0 else dyckHeightLE m h.toNat

def catalan (m : Nat) : Nat := natChoose (2 * m) m / (m + 1)

def cumulativeRankLaw (m h : Nat) : Nat :=
  catalan m - dyckHeightLEInt m ((m : Int) - (h : Int) - 1)

def dyckJump (m k : Nat) : Nat :=
  dyckHeightLEInt m ((m : Int) - (k : Int)) -
    dyckHeightLEInt m ((m : Int) - (k : Int) - 1)

theorem dyckJump_level2 (m : Nat) (hm : 2 ≤ m) : dyckJump m (m - 2) = 2 ^ (m - 1) - 1 := by
  have h1 := dyckHeightLE_one m (by omega)
  have h2 := dyckHeightLE_two m (by omega)
  have e0 : (m : Int) - ((m - 2 : Nat) : Int) = 2 := by omega
  rw [dyckJump, e0, show (2 : Int) - 1 = 1 by decide]
  change dyckHeightLE m 2 - dyckHeightLE m 1 = _
  rw [h1, h2]

/-- Equality of DP-defined counts; no dimension or vector-space theorem. -/
theorem level2_dimension_eq_nonempty_even_count (m : Nat) (hm : 2 ≤ m) :
    dyckJump m (m - 2) = nonemptyEvenCount m := by
  rw [dyckJump_level2 m hm, nonemptyEvenCount_eq m (by omega)]

def multipartitionTarget (m h : Nat) : Nat :=
  dyckHeightLE m h - dyckHeightLEInt m ((h : Int) - 1)

def codimOneRank (m : Nat) : Nat :=
  (List.range (m - 1)).foldr (fun i s => multipartitionTarget m (i + 2) + s) 0

theorem catalan_m7 : catalan 7 = 429 := by decide

/-- Values of the putative rank formula at m=7, not a computed matrix rank. -/
theorem m7_codim_one_certificate :
    catalan 7 = 429 ∧ codimOneRank 7 = 428 ∧ cumulativeRankLaw 7 5 = 428 ∧
      cumulativeRankLaw 7 6 = 429 ∧ dyckHeightLE 7 7 = 429 ∧ dyckHeightLE 7 1 = 1 := by
  decide

/-! =========================================================================
    Pair-collision products and the universal non-subset zero witness
    ========================================================================= -/

def listProd : List Int → Int
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_eq_zero_of_mem {x : Int} : ∀ (xs : List Int), x ∈ xs → x = 0 → listProd xs = 0
  | [], h, _ => by cases h
  | y :: ys, h, hx0 => by
      rcases List.mem_cons.mp h with hxy | hys
      · subst y
        simp [listProd, hx0]
      · simp [listProd, listProd_eq_zero_of_mem ys hys hx0]

theorem listProd_ne_zero : ∀ (xs : List Int), (∀ x ∈ xs, x ≠ 0) → listProd xs ≠ 0
  | [], _ => by decide
  | y :: ys, h =>
      Int.mul_ne_zero (h y (by simp)) (listProd_ne_zero ys (fun x hx => h x (by simp [hx])))

def diffProd (a : Nat → Int) (us vs : List Nat) : Int :=
  listProd (us.flatMap fun u => vs.map fun v => a u - a v)

theorem diffProd_eq_zero_of_mem {a : Nat → Int} {us vs : List Nat} {u v : Nat}
    (hu : u ∈ us) (hv : v ∈ vs) (huv : a u = a v) : diffProd a us vs = 0 := by
  apply listProd_eq_zero_of_mem (x := a u - a v)
  · simp only [List.mem_flatMap, List.mem_map]
    exact ⟨u, hu, v, hv, rfl⟩
  · rw [huv, Int.sub_self]

theorem diffProd_ne_zero {a : Nat → Int} {us vs : List Nat}
    (h : ∀ u ∈ us, ∀ v ∈ vs, a u - a v ≠ 0) : diffProd a us vs ≠ 0 := by
  apply listProd_ne_zero
  intro x hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨u, hu, v, hv, rfl⟩ := hx
  exact h u hu v hv

def slotI (A : List Nat) : List Nat := A.map (fun r => 2 * r)

def slotS (m : Nat) (B C : List Nat) : List Nat :=
  (C.flatMap fun r => [2 * r, 2 * r + 1]) ++
    ((List.range m).filter (fun r => r ∉ B) |>.map fun r => 2 * r + 1)

def slotComplement (n : Nat) (I : List Nat) : List Nat :=
  (List.range n).filter (fun x => x ∉ I)

def pairA (x : Nat) : Int := ((x / 2 + 1 : Nat) : Int)

theorem pairA_collision (r : Nat) : pairA (2 * r + 1) = pairA (2 * r) := by
  unfold pairA
  congr 2 <;> omega

def psiEntry (a : Nat → Int) (I J S : List Nat) (k : Nat) : Int :=
  if (S.filter (fun x => x ∈ I)).length = k - 1 then
    diffProd a (S.filter (fun x => x ∈ I)) (J.filter (fun x => x ∉ S)) *
      diffProd a (S.filter (fun x => x ∉ I)) (I.filter (fun x => x ∉ S))
  else 0

def collisionEntry (m : Nat) (A B C : List Nat) (a : Nat → Int) (k : Nat) : Int :=
  let I := slotI A
  psiEntry a I (slotComplement (2 * m) I) (slotS m B C) k

theorem collisionEntry_eq_zero_of_not_subset {m : Nat} {A B C : List Nat} {r k : Nat}
    (hC : ∀ s ∈ C, s ∈ B) (hrM : r < m) (hrA : r ∈ A) (hrB : r ∉ B) :
    collisionEntry m A B C pairA k = 0 := by
  let I := slotI A
  let S := slotS m B C
  have hSodd : 2 * r + 1 ∈ S := by
    apply List.mem_append.mpr
    right
    apply List.mem_map.mpr
    refine ⟨r, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hrM, by simp [hrB]⟩
  have hOddNotI : 2 * r + 1 ∉ I := by
    intro h
    simp only [I, slotI, List.mem_map] at h
    obtain ⟨s, _, hs⟩ := h
    omega
  have hIeven : 2 * r ∈ I := by
    apply List.mem_map.mpr
    exact ⟨r, hrA, rfl⟩
  have hEvenNotS : 2 * r ∉ S := by
    intro h
    rcases List.mem_append.mp h with h | h
    · rw [List.mem_flatMap] at h
      obtain ⟨s, hsC, hpair⟩ := h
      have hsB := hC s hsC
      have hcases : 2 * r = 2 * s ∨ 2 * r = 2 * s + 1 := by
        simpa using hpair
      rcases hcases with heq | heq
      · have hrs : r = s := by omega
        apply hrB
        rw [hrs]
        exact hsB
      · omega
    · rw [List.mem_map] at h
      obtain ⟨s, hs, heq⟩ := h
      rw [List.mem_filter] at hs
      omega
  unfold collisionEntry psiEntry
  change (if (S.filter (fun x => x ∈ I)).length = k - 1 then
    diffProd pairA (S.filter (fun x => x ∈ I))
        ((slotComplement (2 * m) I).filter (fun x => x ∉ S)) *
      diffProd pairA (S.filter (fun x => x ∉ I)) (I.filter (fun x => x ∉ S))
    else 0) = 0
  by_cases hInd : (S.filter (fun x => x ∈ I)).length = k - 1
  · simp only [hInd, ↓reduceIte]
    have hZero : diffProd pairA (S.filter (fun x => x ∉ I)) (I.filter (fun x => x ∉ S)) = 0 := by
      apply diffProd_eq_zero_of_mem (u := 2 * r + 1) (v := 2 * r)
      · exact List.mem_filter.mpr ⟨hSodd, by simp [hOddNotI]⟩
      · exact List.mem_filter.mpr ⟨hIeven, by simp [hEvenNotS]⟩
      · exact pairA_collision r
    rw [hZero, Int.mul_zero]
  · simp only [hInd, ↓reduceIte]

end TenslotAllMLame3TorsionCore
