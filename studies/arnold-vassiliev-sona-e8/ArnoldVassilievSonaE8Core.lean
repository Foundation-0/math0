import Init

/-!
# Arnold-Vassiliev 4-Way Convergence: Chokwe Sona Vassiliev Laws,
  SDiff(T^2) & Zeitlin su(3) Curvature Sign-Inversion, Arnold Coxeter Foldings
  with Exact W_8/4 E_8 Isometry, and Khayyam-Vassiliev Discriminant Strata

Standalone `import Init` Lean `4.37.1` formalization (zero Mathlib, zero `sorry`,
zero `admit`, zero `native_decide`, zero custom axioms) proving 27 theorems
across four structural pillars:

- **Pillar 1 (Chokwe Sona x Vassiliev `4x` Torus Law, Universal Bare-Grid
  Lagrangian `Arf = 0`, Mod-16 Kirchhoff Congruence, & `2x5` `Theta_{1,5,5}`
  `Arf = 1` Obstruction):** 7 theorems.
- **Pillar 2 (`SDiff(T^2)` Curvature Collapse, Minimal Positive Island `+17/468`,
  Zeitlin `su(3)` `5/6` Positive Sign-Inversion, & Fjortoft `E * Omega` Triad):** 8 theorems.
- **Pillar 3 (Arnold Boundary-Singularity Coxeter Foldings & Exact Integer `W_8/4`
  Isometry `E_8 = D_8^+ <-> Lambda(H_8)`):** 6 theorems.
- **Pillar 4 (Khayyam `{r_4 = 0}` Stratum, Arnold `A_{N-1}` Cusp Discriminant, &
  Vassiliev Legendre-Witt Composite Drop):** 6 theorems.
-/

namespace ArnoldVassilievSonaE8Core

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
    PILLAR 1: Chokwe Sona x Vassiliev 4x Torus Law, Universal Bare-Grid
    Lagrangian Arf = 0, Mod-16 Kirchhoff Theorem, & 2x5 Theta_{1,5,5}
    ========================================================================= -/

def sonaBareV2 (m n : Nat) : Nat := ((m * m - 1) * (n * n - 1)) / 6
def torusV2 (m n : Nat) : Nat := ((m * m - 1) * (n * n - 1)) / 24

private theorem odd_sq_sub_one_mod8 (k : Nat) (hk : k % 2 = 1) : (k * k - 1) % 8 = 0 := by
  have hge : 1 ≤ k * k := by
    have hk1 : 1 ≤ k := by omega
    exact Nat.mul_le_mul hk1 hk1
  have hr : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
  have hmul : (k * k) % 8 = ((k % 8) * (k % 8)) % 8 := by rw [Nat.mul_mod]
  have h1 : (k * k) % 8 = 1 := by rcases hr with h | h | h | h <;> rw [hmul, h]
  omega

private theorem not_div3_sq_sub_one_mod3 (k : Nat) (hk : k % 3 ≠ 0) : (k * k - 1) % 3 = 0 := by
  have hge : 1 ≤ k * k := by
    have hk1 : 1 ≤ k := by omega
    exact Nat.mul_le_mul hk1 hk1
  have hr : k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hmul : (k * k) % 3 = ((k % 3) * (k % 3)) % 3 := by rw [Nat.mul_mod]
  have h1 : (k * k) % 3 = 1 := by rcases hr with h | h <;> rw [hmul, h]
  omega

/-- **Theorem 1.1 (Universal Bare-Grid Sona `4x` Torus-Knot Divisibility & Odd-Odd `32 | v_2`):** -/
theorem coprime_grid_v2_div_four_and_thirtytwo (m n : Nat) (hg : Nat.gcd m n = 1) :
    24 ∣ (m * m - 1) * (n * n - 1) ∧
    6 * sonaBareV2 m n = (m * m - 1) * (n * n - 1) ∧
    sonaBareV2 m n = 4 * torusV2 m n ∧
    (m % 2 = 1 → n % 2 = 1 → 32 ∣ sonaBareV2 m n) := by
  have hnotBothEven : m % 2 = 1 ∨ n % 2 = 1 := by
    by_cases hm : m % 2 = 1
    · exact Or.inl hm
    · by_cases hn : n % 2 = 1
      · exact Or.inr hn
      · have h2 : 2 ∣ Nat.gcd m n := Nat.dvd_gcd (by omega) (by omega)
        rw [hg] at h2
        exact absurd (Nat.le_of_dvd (by decide) h2) (by decide)
  have hnotBothDiv3 : m % 3 ≠ 0 ∨ n % 3 ≠ 0 := by
    by_cases hm : m % 3 ≠ 0
    · exact Or.inl hm
    · by_cases hn : n % 3 ≠ 0
      · exact Or.inr hn
      · have h3 : 3 ∣ Nat.gcd m n := Nat.dvd_gcd (by omega) (by omega)
        rw [hg] at h3
        exact absurd (Nat.le_of_dvd (by decide) h3) (by decide)
  have h8 : 8 ∣ (m * m - 1) * (n * n - 1) := by
    rcases hnotBothEven with hm | hn
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero (odd_sq_sub_one_mod8 m hm)) _
    · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero (odd_sq_sub_one_mod8 n hn)) _
  have h3 : 3 ∣ (m * m - 1) * (n * n - 1) := by
    rcases hnotBothDiv3 with hm | hn
    · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero (not_div3_sq_sub_one_mod3 m hm)) _
    · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero (not_div3_sq_sub_one_mod3 n hn)) _
  have h24 : 24 ∣ (m * m - 1) * (n * n - 1) := by
    rcases h8 with ⟨q1, hq1⟩; rcases h3 with ⟨q2, hq2⟩
    refine ⟨((m * m - 1) * (n * n - 1)) / 24, ?_⟩; omega
  refine ⟨h24, ?_, ?_, ?_⟩
  · rcases h24 with ⟨k, hk⟩; simp only [sonaBareV2, hk]; omega
  · rcases h24 with ⟨k, hk⟩; simp only [sonaBareV2, torusV2, hk]; omega
  · intro hm hn
    have h8m : 8 ∣ (m * m - 1) := Nat.dvd_of_mod_eq_zero (odd_sq_sub_one_mod8 m hm)
    have h8n : 8 ∣ (n * n - 1) := Nat.dvd_of_mod_eq_zero (odd_sq_sub_one_mod8 n hn)
    have h64 : 64 ∣ (m * m - 1) * (n * n - 1) := by
      rcases h8m with ⟨a, ha⟩; rcases h8n with ⟨b, hb⟩
      refine ⟨a * b, ?_⟩; rw [ha, hb]
      rw [Nat.mul_assoc, ← Nat.mul_assoc a 8 b, Nat.mul_comm a 8, Nat.mul_assoc, ← Nat.mul_assoc]
    rcases h64 with ⟨q1, hq1⟩; rcases h3 with ⟨q2, hq2⟩
    refine ⟨sonaBareV2 m n / 32, ?_⟩; simp only [sonaBareV2]; omega

def conwayAt2i : List Int → Int
  | [] => 0
  | a :: rest => a + (-4) * conwayAt2i rest

/-- **Theorem 1.2 (Universal Levine-Conway `Arf = v_2 mod 2 = (det^2 - 1)/8 mod 2`
    & Mod-16 Kirchhoff Spanning-Tree Congruence):** -/
theorem conway_arf_and_mod16_kirchhoff_universal (a2 : Int) (rest : List Int) (g : Nat) :
    let D := conwayAt2i (1 :: a2 :: rest)
    let tau := if g % 2 = 0 then D else -D
    D = 1 - 4 * a2 + 16 * conwayAt2i rest ∧
    (D * D - 1) % 8 = 0 ∧
    ((D * D - 1) / 8) % 2 = a2 % 2 ∧
    (a2 % 4 = 0 → D % 16 = 1 ∧ tau % 16 = (if g % 2 = 0 then 1 else 15)) := by
  intro D tau
  have hD : D = 1 - 4 * a2 + 16 * conwayAt2i rest := by simp only [D, conwayAt2i]; omega
  let R := conwayAt2i rest
  have hsq : D * D - 1 = 8 * (4 * R - a2 + 2 * (a2 * a2) - 16 * (a2 * R) + 32 * (R * R)) := by
    rw [hD]
    have := rexpr_eq_of_norm (R := Int) (fun i => if i == 0 then a2 else R)
      (.sub (.mul (.add (.sub (.const 1) (.mul (.const 4) (.var 0))) (.mul (.const 16) (.var 1)))
                  (.add (.sub (.const 1) (.mul (.const 4) (.var 0))) (.mul (.const 16) (.var 1)))) (.const 1))
      (.mul (.const 8)
        (.add (.sub (.add (.sub (.mul (.const 4) (.var 1)) (.var 0))
                          (.mul (.const 2) (.mul (.var 0) (.var 0))))
                    (.mul (.const 16) (.mul (.var 0) (.var 1))))
              (.mul (.const 32) (.mul (.var 1) (.var 1)))))
      rfl
    have hsub : ∀ x y : Int, x + y.neg = x - y := fun _ _ => rfl
    simpa [evalRExpr, cr_ofInt_int, CR.add, CR.sub, CR.mul, CR.neg, hsub] using this
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [hsq]; omega
  · rw [hsq]
    have hdiv : (8 * (4 * R - a2 + 2 * (a2 * a2) - 16 * (a2 * R) + 32 * (R * R))) / 8
        = 4 * R - a2 + 2 * (a2 * a2) - 16 * (a2 * R) + 32 * (R * R) := by omega
    rw [hdiv]; omega
  · intro ha4
    have hD16 : D % 16 = 1 := by rw [hD]; omega
    refine ⟨hD16, ?_⟩
    simp only [tau]; split <;> omega

-- Universal F_2 Bipartite-Lagrangian Arf = 0 Zero-Count Theorem (for ALL g >= 1, ZERO Classical!)
def finCons {k : Nat} (b : Bool) (v : Fin k → Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val = 0 then b else v ⟨i.val - 1, by omega⟩

private theorem finCons_zero {k : Nat} (b : Bool) (v : Fin k → Bool) :
    finCons b v 0 = b := rfl

private theorem finCons_succ {k : Nat} (b : Bool) (v : Fin k → Bool) (j : Fin k) :
    finCons b v j.succ = v j := by
  simp only [finCons, Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel, Fin.eta]

def boolDot : (g : Nat) → (Fin g → Bool) → (Fin g → Bool) → Bool
  | 0, _, _ => false
  | g + 1, u, v => xor (u 0 && v 0) (boolDot g (fun i => u i.succ) (fun i => v i.succ))

def matVecF2 (g : Nat) (M : Fin g → Fin g → Bool) (u : Fin g → Bool) : Fin g → Bool :=
  fun j => boolDot g u (fun i => M i j)

def isZeroVec : (g : Nat) → (Fin g → Bool) → Bool
  | 0, _ => true
  | g + 1, u => !(u 0) && isZeroVec g (fun i => u i.succ)

private theorem isZeroVec_true_iff (g : Nat) (u : Fin g → Bool) :
    isZeroVec g u = true ↔ ∀ i, u i = false := by
  induction g with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ k ih =>
    simp only [isZeroVec, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨h0, htl⟩ i
      by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext hi
        rw [this]; exact h0
      · have hsucc : i = Fin.succ ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [hsucc]; exact (ih (fun j => u j.succ)).mp htl _
    · intro h
      exact ⟨h 0, (ih (fun j => u j.succ)).mpr (fun j => h j.succ)⟩

private theorem isZeroVec_false_exists_true (g : Nat) (u : Fin g → Bool)
    (h : isZeroVec g u = false) : ∃ i, u i = true := by
  induction g with
  | zero => simp [isZeroVec] at h
  | succ k ih =>
    simp only [isZeroVec] at h
    cases hu0 : u 0 with
    | true => exact ⟨0, hu0⟩
    | false =>
      simp only [hu0, Bool.not_false, Bool.true_and] at h
      rcases ih (fun i => u i.succ) h with ⟨j, hj⟩
      exact ⟨j.succ, hj⟩

def countBoolPred : (g : Nat) → ((Fin g → Bool) → Bool) → Nat
  | 0, P => if P Fin.elim0 then 1 else 0
  | g + 1, P =>
    countBoolPred g (fun v => P (finCons false v)) +
    countBoolPred g (fun v => P (finCons true v))

def sumBoolCount : (g : Nat) → ((Fin g → Bool) → Nat) → Nat
  | 0, f => f Fin.elim0
  | g + 1, f => sumBoolCount g (fun u => f (finCons false u)) + sumBoolCount g (fun u => f (finCons true u))

private theorem boolDot_zero_left (g : Nat) (u v : Fin g → Bool) (hu : ∀ i, u i = false) :
    boolDot g u v = false := by
  induction g with
  | zero => rfl
  | succ k ih =>
    simp only [boolDot, hu 0, Bool.false_and, Bool.false_xor]
    exact ih (fun i => u i.succ) (fun i => v i.succ) (fun i => hu i.succ)

private theorem countBoolPred_const_true (g : Nat) :
    countBoolPred g (fun _ => true) = 2 ^ g := by
  induction g with
  | zero => rfl
  | succ k ih => simp only [countBoolPred, ih, Nat.pow_succ]; omega

private theorem countBoolPred_ext (g : Nat) (P Q : (Fin g → Bool) → Bool)
    (h : ∀ v, P v = Q v) : countBoolPred g P = countBoolPred g Q := by
  induction g with
  | zero => simp only [countBoolPred, h Fin.elim0]
  | succ k ih =>
    simp only [countBoolPred]
    rw [ih _ _ (fun v => h _), ih _ _ (fun v => h _)]

private theorem countBoolPred_add_not (g : Nat) (P : (Fin g → Bool) → Bool) :
    countBoolPred g P + countBoolPred g (fun v => !(P v)) = 2 ^ g := by
  induction g with
  | zero =>
    let b := P Fin.elim0
    change (if b = true then 1 else 0) + (if (!b) = true then 1 else 0) = 1
    cases b <;> rfl
  | succ k ih =>
    simp only [countBoolPred, Nat.pow_succ]
    have h1 := ih (fun v => P (finCons false v))
    have h2 := ih (fun v => P (finCons true v))
    omega

private theorem countBoolPred_boolDot_eq (g : Nat) (w : Fin g → Bool) (b : Bool)
    (hne : ∃ i, w i = true) :
    2 * countBoolPred g (fun v => boolDot g w v == b) = 2 ^ g := by
  induction g generalizing b with
  | zero => rcases hne with ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    simp only [countBoolPred, boolDot, finCons_zero, finCons_succ]
    cases hw0 : w 0 with
    | true =>
      simp only [Bool.true_and, Bool.false_xor, Bool.true_xor]
      have hnot : (fun v : Fin k → Bool => (!(boolDot k (fun i => w i.succ) (fun i => v i))) == b)
          = (fun v : Fin k → Bool => !(boolDot k (fun i => w i.succ) v == b)) := by
        funext v; cases boolDot k (fun i => w i.succ) v <;> cases b <;> rfl
      have hpos : (fun v : Fin k → Bool => (boolDot k (fun i => w i.succ) (fun i => v i)) == b)
          = (fun v : Fin k → Bool => boolDot k (fun i => w i.succ) v == b) := rfl
      rw [hnot, hpos]
      have hsum := countBoolPred_add_not k (fun v => boolDot k (fun i => w i.succ) v == b)
      rw [Nat.pow_succ]; omega
    | false =>
      simp only [Bool.false_and, Bool.false_xor]
      have hpos : (fun v : Fin k → Bool => (boolDot k (fun i => w i.succ) (fun i => v i)) == b)
          = (fun v : Fin k → Bool => boolDot k (fun i => w i.succ) v == b) := rfl
      rw [hpos]
      have hne' : ∃ j : Fin k, w j.succ = true := by
        rcases hne with ⟨i, hi⟩
        by_cases hi0 : i.val = 0
        · have : i = 0 := Fin.ext hi0
          rw [this, hw0] at hi; cases hi
        · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
          have hsucc : Fin.succ ⟨i.val - 1, by omega⟩ = i := Fin.ext (by simp; omega)
          rw [hsucc]; exact hi
      have h1 := ih (fun i => w i.succ) b hne'
      rw [Nat.pow_succ]; omega

private theorem sumBoolCount_ext (g : Nat) (f1 f2 : (Fin g → Bool) → Nat)
    (h : ∀ u, f1 u = f2 u) : sumBoolCount g f1 = sumBoolCount g f2 := by
  induction g with
  | zero => exact h Fin.elim0
  | succ k ih =>
    simp only [sumBoolCount]
    rw [ih _ _ (fun u => h _), ih _ _ (fun u => h _)]

private theorem sumBoolCount_const (g : Nat) (c : Nat) :
    sumBoolCount g (fun _ => c) = 2 ^ g * c := by
  induction g with
  | zero => simp [sumBoolCount]
  | succ k ih =>
    simp only [sumBoolCount, ih, Nat.pow_succ]
    have : 2 ^ k * 2 * c = 2 ^ k * c + 2 ^ k * c := by
      rw [Nat.mul_assoc, Nat.mul_comm 2 c, ← Nat.mul_assoc, Nat.mul_succ, Nat.mul_one]
    omega

private theorem sumBoolCount_ite_zero (g : Nat) (c0 c1 : Nat) :
    sumBoolCount g (fun u => if isZeroVec g u then c0 else c1) = c0 + (2 ^ g - 1) * c1 := by
  induction g with
  | zero =>
    simp only [sumBoolCount, isZeroVec, ↓reduceIte, Nat.pow_zero, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  | succ k ih =>
    simp only [sumBoolCount, isZeroVec, finCons_zero, finCons_succ, Bool.not_false, Bool.true_and,
      Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [ih, sumBoolCount_const, Nat.pow_succ]
    have hge1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hmul : (2 ^ k * 2 - 1) * c1 = (2 ^ k - 1) * c1 + 2 ^ k * c1 := by
      rw [← Nat.add_mul]; congr 1; omega
    omega

/-- **Theorem 1.3 (Universal Bipartite-Lagrangian `Arf = 0` Majority Zero-Count Theorem):** -/
theorem bipartite_lagrangian_arf_zero_universal (g : Nat) (hg : 1 ≤ g)
    (M : Fin g → Fin g → Bool)
    (hker : ∀ u : Fin g → Bool, (∃ i, u i = true) → (∃ j, matVecF2 g M u j = true)) :
    sumBoolCount g (fun u => countBoolPred g (fun v => !(boolDot g (matVecF2 g M u) v)))
      = 2 ^ (2 * g - 1) + 2 ^ (g - 1) ∧
    2 ^ (2 * g - 1) < sumBoolCount g (fun u => countBoolPred g (fun v => !(boolDot g (matVecF2 g M u) v))) := by
  have hpoint : ∀ u : Fin g → Bool,
      countBoolPred g (fun v => !(boolDot g (matVecF2 g M u) v))
        = if isZeroVec g u then 2 ^ g else 2 ^ (g - 1) := by
    intro u
    cases hz : isZeroVec g u with
    | true =>
      simp only [↓reduceIte]
      have hu : ∀ i, u i = false := (isZeroVec_true_iff g u).mp hz
      have hmv0 : ∀ j, matVecF2 g M u j = false := fun j => boolDot_zero_left g u (fun i => M i j) hu
      rw [countBoolPred_ext g _ (fun _ => true) (fun v => by
        rw [boolDot_zero_left g (matVecF2 g M u) v hmv0]; rfl)]
      exact countBoolPred_const_true g
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hex := isZeroVec_false_exists_true g u hz
      have h2 := countBoolPred_boolDot_eq g (matVecF2 g M u) false (hker u hex)
      have heq : countBoolPred g (fun v => !(boolDot g (matVecF2 g M u) v))
          = countBoolPred g (fun v => boolDot g (matVecF2 g M u) v == false) :=
        countBoolPred_ext g _ _ (fun v => by cases boolDot g (matVecF2 g M u) v <;> rfl)
      rw [heq]
      have hpow : 2 ^ g = 2 * 2 ^ (g - 1) := by
        have hgs : g = (g - 1) + 1 := by omega
        conv => lhs; rw [hgs, Nat.pow_succ, Nat.mul_comm]
      omega
  have hsum : sumBoolCount g (fun u => countBoolPred g (fun v => !(boolDot g (matVecF2 g M u) v)))
      = 2 ^ g + (2 ^ g - 1) * 2 ^ (g - 1) := by
    rw [sumBoolCount_ext g _ _ hpoint, sumBoolCount_ite_zero]
  have h2g : 2 ^ g + (2 ^ g - 1) * 2 ^ (g - 1) = 2 ^ (2 * g - 1) + 2 ^ (g - 1) := by
    have hpow1 : 2 ^ g = 2 * 2 ^ (g - 1) := by
      have hgs : g = (g - 1) + 1 := by omega
      conv => lhs; rw [hgs, Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ g * 2 ^ (g - 1) = 2 ^ (2 * g - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hge1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have hsub : (2 ^ g - 1) * 2 ^ (g - 1) + 2 ^ (g - 1) = 2 ^ g * 2 ^ (g - 1) := by
      have : (2 ^ g - 1) * 2 ^ (g - 1) + 1 * 2 ^ (g - 1) = (2 ^ g - 1 + 1) * 2 ^ (g - 1) :=
        (Nat.add_mul _ _ _).symm
      rw [Nat.one_mul] at this
      rw [this, Nat.sub_add_cancel hge1]
    omega
  rw [hsum, h2g]
  exact ⟨rfl, by have : 1 ≤ 2 ^ (g - 1) := Nat.one_le_two_pow; omega⟩

-- O(1)-indexed Executable Chokwe Sona Checkerboard Walker + Polyak-Viro v_2 + CRT Checker
def edgeBit (mask idx : Nat) : Bool := (mask >>> idx) % 2 == 1

def hEdgeIdx (n r c : Nat) : Nat := r * (n - 1) + c
def vEdgeIdx (m n r c : Nat) : Nat := m * (n - 1) + r * n + c

def sidePos (r c s : Nat) : Int × Int :=
  match s with
  | 0 => (2 * (r : Int), 2 * (c : Int) + 1)
  | 1 => (2 * (r : Int) + 1, 2 * (c : Int) + 2)
  | 2 => (2 * (r : Int) + 2, 2 * (c : Int) + 1)
  | _ => (2 * (r : Int) + 1, 2 * (c : Int))

def intIsPos : Int → Bool
  | Int.ofNat (_ + 1) => true
  | _ => false

def sonaStep (m n : Nat) (active : Nat → Bool) (r c s : Nat) : (Nat × Nat × Nat) × Option Nat × (Int × Int) :=
  let sout := if (r + c) % 2 == 0 then (s + 1) % 4 else (s + 3) % 4
  let (x0, y0) := sidePos r c s
  let (x1, y1) := sidePos r c sout
  let vel := (x1 - x0, y1 - y0)
  match sout with
  | 0 =>
    if Nat.ble 1 r then
      let eid := vEdgeIdx m n (r - 1) c
      if active eid then ((r - 1, c, 2), some eid, vel) else ((r, c, 0), none, vel)
    else ((r, c, 0), none, vel)
  | 1 =>
    if Nat.ble (c + 2) n then
      let eid := hEdgeIdx n r c
      if active eid then ((r, c + 1, 3), some eid, vel) else ((r, c, 1), none, vel)
    else ((r, c, 1), none, vel)
  | 2 =>
    if Nat.ble (r + 2) m then
      let eid := vEdgeIdx m n r c
      if active eid then ((r + 1, c, 0), some eid, vel) else ((r, c, 2), none, vel)
    else ((r, c, 2), none, vel)
  | _ =>
    if Nat.ble 1 c then
      let eid := hEdgeIdx n r (c - 1)
      if active eid then ((r, c - 1, 1), some eid, vel) else ((r, c, 3), none, vel)
    else ((r, c, 3), none, vel)

structure SonaSummary where
  isMonolinear : Bool
  crossings : Nat
  writhe : Int
  v2 : Int
  crtAllOk : Bool
  deriving DecidableEq

def findTwoHits (eid : Nat) (visits : List (Nat × (Int × Int) × Nat)) :
    Option ((Int × Int) × Nat × Nat × (Int × Int) × Nat × Nat) :=
  let rec go (idx : Nat) (first : Option ((Int × Int) × Nat × Nat)) :
      List (Nat × (Int × Int) × Nat) → Option ((Int × Int) × Nat × Nat × (Int × Int) × Nat × Nat)
    | [] => none
    | (e, vel, st) :: rest =>
      if e == eid then
        match first with
        | none => go (idx + 1) (some (vel, st, idx)) rest
        | some (v0, t0, i0) => some (v0, t0, i0, vel, st, idx)
      else go (idx + 1) first rest
  go 0 none visits

def countV2For (oa ua : Nat) (ea : Int) : List (Nat × Nat × Int × Bool × Nat × Nat) → Int
  | [] => 0
  | (ob, ub, eb, _, _, _) :: rest =>
    let t : Int :=
      if Nat.ble (oa + 1) ub && Nat.ble (ub + 1) ua && Nat.ble (ua + 1) ob then ea * eb else 0
    t + countV2For oa ua ea rest

def countV2All (allArrows : List (Nat × Nat × Int × Bool × Nat × Nat)) :
    List (Nat × Nat × Int × Bool × Nat × Nat) → Int
  | [] => 0
  | (oa, ua, ea, _, _, _) :: rest =>
    countV2For oa ua ea allArrows + countV2All allArrows rest

def sumWrithe : List (Nat × Nat × Int × Bool × Nat × Nat) → Int
  | [] => 0
  | (_, _, eps, _, _, _) :: rest => eps + sumWrithe rest

def sonaAnalyze (m n : Nat) (active : Nat → Bool) : SonaSummary :=
  let numH := m * (n - 1)
  let numE := numH + (m - 1) * n
  let totalStates := 4 * m * n
  let rec walk : Nat → (Nat × Nat × Nat) → Nat → List (Nat × (Int × Int) × Nat) → Bool →
      Nat × List (Nat × (Int × Int) × Nat)
    | 0, _, stepT, visits, _ => (stepT, visits.reverse)
    | fuel' + 1, cur, stepT, visits, hitStart =>
      if hitStart && cur == (0, 0, 0) then (stepT, visits.reverse)
      else
        let (r, c, s) := cur
        let (nxt, oeid, vel) := sonaStep m n active r c s
        let visits' := match oeid with
          | some eid => (eid, vel, stepT) :: visits
          | none => visits
        walk fuel' nxt (stepT + 1) visits' true
  let (steps, visits) := walk totalStates (0, 0, 0) 0 [] false
  if steps != totalStates then ⟨false, 0, 0, 0, false⟩
  else
    let rec buildArrows : Nat → List (Nat × Nat × Int × Bool × Nat × Nat) →
        List (Nat × Nat × Int × Bool × Nat × Nat)
      | 0, acc => acc
      | k + 1, acc =>
        if active k then
          match findTwoHits k visits with
          | some (v0, t0, i0, v1, t1, i1) =>
            let (oi, vo, ui, vu) := if i0 % 2 == 0 then (i0, v0, i1, v1) else (i1, v1, i0, v0)
            let cr := vo.1 * vu.2 - vo.2 * vu.1
            let eps : Int := if intIsPos cr then 1 else -1
            buildArrows k ((oi, ui, eps, Nat.ble (k + 1) numH, t0, t1) :: acc)
          | none => buildArrows k acc
        else buildArrows k acc
    let arrows := buildArrows numE []
    let writhe : Int := sumWrithe arrows
    let v2 : Int := countV2All arrows arrows
    let crtOk := arrows.all fun (_, _, _, isH, t0, t1) =>
      if isH then
        (t0 % (4 * m) == t1 % (4 * m)) &&
        ((t0 + t1) % (4 * n) == (4 * n - 4) % (4 * n))
      else
        ((t0 + t1) % (4 * m) == (4 * m - 2) % (4 * m)) &&
        (t0 % (4 * n) == t1 % (4 * n))
    ⟨true, arrows.length, writhe, v2, crtOk⟩

-- Structurally-recursive exact Gaussian elimination determinant over Q (reduces cleanly in `decide`!)
def matRowGet (M : List (List Q)) (r c : Nat) : Q :=
  match M[r]? with
  | some row => match row[c]? with | some v => v | none => qInt 0
  | none => qInt 0

def detQAux : Nat → Nat → Nat → List (List Q) → Int → Q → Q
  | 0, _, _, _, sign, prod => qMul (qInt sign) prod
  | rem + 1, k, n, A, sign, prod =>
    let pivOpt := (List.range (n - k)).find? fun d => (matRowGet A (k + d) k).num != 0
    match pivOpt with
    | none => qInt 0
    | some d =>
      let p := k + d
      let (A', sign') :=
        if d == 0 then (A, sign)
        else
          let rk := A[k]?.getD []
          let rp := A[p]?.getD []
          let swapped := (A.zip (List.range n)).map fun (row, idx) =>
            if idx == k then rp else if idx == p then rk else row
          (swapped, -sign)
      let piv := matRowGet A' k k
      let rowK := A'[k]?.getD []
      let A'' := (A'.zip (List.range n)).map fun (row, i) =>
        if i ≤ k then row
        else
          let factor := qDiv (matRowGet A' i k) piv
          if factor.num == 0 then row
          else (row.zip rowK).map fun (a, b) => qSub a (qMul factor b)
      detQAux rem (k + 1) n A'' sign' (qMul prod piv)

def detQ (M : List (List Q)) : Q :=
  detQAux M.length 0 M.length M 1 (qInt 1)

def detIntQ (M : List (List Int)) : Int :=
  let d := detQ (M.map fun row => row.map qInt)
  if d.den == 1 then d.num else 0

def jones74Coeffs : List (Int × Int) :=
  [(1, 1), (2, -2), (3, 3), (4, -2), (5, 3), (6, -2), (7, 1), (8, -1)]

/-- **Theorem 1.4 (Exact `K(G_{2x3}) = LH(7_4)` Refuting Torus-Knot `T(2,3)` Folklore):** -/
theorem sona_2x3_is_lh_7_4_refutes_trefoil_folklore :
    let res := sonaAnalyze 2 3 (fun _ => true)
    let L23 : List (List Int) := [
      [2, -1,  0, -1,  0],
      [-1, 3, -1,  0, -1],
      [0, -1,  2,  0,  0],
      [-1, 0,  0,  2, -1],
      [0, -1,  0, -1,  3]
    ]
    res = ⟨true, 7, -7, 4, true⟩ ∧
    detIntQ L23 = 15 ∧
    (sonaBareV2 2 3 : Int) = res.v2 ∧
    torusV2 2 3 = 1 ∧
    (jones74Coeffs.foldl (fun s (_, c) => s + c) 0 = 1) ∧
    (jones74Coeffs.foldl (fun s (k, c) => s + c * k) 0 = 0) ∧
    (-(jones74Coeffs.foldl (fun s (k, c) => s + c * k * k) 0) / 6 = res.v2) ∧
    (-(jones74Coeffs.foldl (fun s (k, c) => s + c * k * k * k) 0) / 6 = 48) := by
  decide

/-- **Theorem 1.5 (Certified Coprime Bare-Grid `v_2 = (m^2-1)(n^2-1)/6` + CRT Law
    + Exact Conway Mod-16 & `4^k | a_{2k}` Refutation at `3x4` & `3x5`):** -/
theorem sona_bare_grid_pv_and_crt_certified_family :
    sonaAnalyze 1 2 (fun _ => true) = ⟨true, 1, -1, (sonaBareV2 1 2 : Int), true⟩ ∧
    sonaAnalyze 1 3 (fun _ => true) = ⟨true, 2, -2, (sonaBareV2 1 3 : Int), true⟩ ∧
    sonaAnalyze 2 3 (fun _ => true) = ⟨true, 7, -7, (sonaBareV2 2 3 : Int), true⟩ ∧
    sonaAnalyze 2 5 (fun _ => true) = ⟨true, 13, -13, (sonaBareV2 2 5 : Int), true⟩ ∧
    sonaAnalyze 2 7 (fun _ => true) = ⟨true, 19, -19, (sonaBareV2 2 7 : Int), true⟩ ∧
    sonaAnalyze 3 4 (fun _ => true) = ⟨true, 17, -17, (sonaBareV2 3 4 : Int), true⟩ ∧
    sonaAnalyze 3 5 (fun _ => true) = ⟨true, 22, -22, (sonaBareV2 3 5 : Int), true⟩ ∧
    conwayAt2i [1, 4] = -15 ∧
    conwayAt2i [1, 12, 16] = 209 ∧
    conwayAt2i [1, 24, 80, 64] = -2911 ∧
    conwayAt2i [1, 20, 78, 56] = -2415 ∧
    conwayAt2i [1, 32, 222, 416, 209] = 30305 ∧
    (78 % 16 ≠ 0) ∧ (209 % 2 ≠ 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Theorem 1.6 (Small-Grid Exhaustive `Arf = 0` Trap on `2x2` & `2x3`):** -/
theorem sona_small_grid_exhaustive_arf_zero_trap :
    let knots22 := (List.range 16).filterMap fun mask =>
      let r := sonaAnalyze 2 2 (edgeBit mask)
      if r.isMonolinear then some r else none
    let knots23 := (List.range 128).filterMap fun mask =>
      let r := sonaAnalyze 2 3 (edgeBit mask)
      if r.isMonolinear then some r else none
    knots22.length = 4 ∧
    (knots22.all fun r => r.v2 % 2 == 0 && r.writhe == -(r.crossings : Int)) = true ∧
    knots23.length = 16 ∧
    (knots23.all fun r => r.v2 % 2 == 0 && r.writhe == -(r.crossings : Int)) = true := by
  decide

/-- **Theorem 1.7 (Minimal 2-Mirror `Arf = 1` Obstructions: `2x5` `Theta_{1,5,5}`
    and `3x4` Column-1 Cut):** -/
theorem sona_2x5_theta_155_minimal_arf1_obstruction :
    let res25 := sonaAnalyze 2 5 (fun i => i != 9 && i != 11)
    let res34 := sonaAnalyze 3 4 (fun i => i != 10 && i != 14)
    let thetaZeros := (List.range 4).filter fun m =>
      let x1 := m % 2 == 1
      let x2 := (m / 2) % 2 == 1
      xor (xor x1 x2) (x1 && x2) == false
    res25 = ⟨true, 11, -11, 9, false⟩ ∧
    res25.v2 % 2 = 1 ∧
    (1 * 5 + 1 * 5 + 5 * 5 = 35) ∧
    ((35 * 35 - 1) / 8) % 2 = 1 ∧
    thetaZeros.length = 1 ∧
    res34 = ⟨true, 15, -15, 17, false⟩ ∧
    res34.v2 % 2 = 1 ∧
    ((429 * 429 - 1) / 8) % 2 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! =========================================================================
    PILLAR 2: Arnold SDiff(T^2) Curvature Collapse, Minimal Positive Island
    +17/468, Zeitlin su(3) 5/6 Positive Sign-Inversion, & Fjortoft Triad
    ========================================================================= -/

/-- **Theorem 2.1 (Universal `CR R` Arnold `SDiff(T^2)` Curvature Algebraic Collapse):** -/
theorem arnold_sdiff_algebraic_collapse_ring {R : Type} [CR R] (k1 k2 l1 l2 : R) :
    let a := CR.add (CR.sq k1) (CR.sq k2)
    let b := CR.add (CR.sq l1) (CR.sq l2)
    let d := CR.sub (CR.mul k1 l2) (CR.mul k2 l1)
    let A := CR.add (CR.sq (CR.add k1 l1)) (CR.sq (CR.add k2 l2))
    let B := CR.add (CR.sq (CR.sub k1 l1)) (CR.sq (CR.sub k2 l2))
    CR.add A B = CR.mul (CR.ofInt 2) (CR.add a b) ∧
    CR.mul A B = CR.add (CR.sq (CR.sub a b)) (CR.mul (CR.ofInt 4) (CR.sq d)) ∧
    CR.mul (CR.sq d)
      (CR.add (CR.mul (CR.sq (CR.sub a b)) (CR.add A B))
        (CR.mul (CR.sub (CR.mul (CR.ofInt 4) (CR.add a b)) (CR.mul (CR.ofInt 3) (CR.add A B)))
                (CR.mul A B)))
      = CR.mul (CR.ofInt (-4)) (CR.mul (CR.sq (CR.sq d)) (CR.add A B)) := by
  intro a b d A B
  let env : Nat → R := fun i => match i with | 0 => k1 | 1 => k2 | 2 => l1 | _ => l2
  let ek1 := RExpr.var 0; let ek2 := RExpr.var 1; let el1 := RExpr.var 2; let el2 := RExpr.var 3
  let ea := RExpr.add (.mul ek1 ek1) (.mul ek2 ek2)
  let eb := RExpr.add (.mul el1 el1) (.mul el2 el2)
  let ed := RExpr.sub (.mul ek1 el2) (.mul ek2 el1)
  let eA := RExpr.add (.mul (.add ek1 el1) (.add ek1 el1)) (.mul (.add ek2 el2) (.add ek2 el2))
  let eB := RExpr.add (.mul (.sub ek1 el1) (.sub ek1 el1)) (.mul (.sub ek2 el2) (.sub ek2 el2))
  have h1 : CR.add A B = CR.mul (CR.ofInt 2) (CR.add a b) :=
    rexpr_eq_of_norm env (.add eA eB) (.mul (.const 2) (.add ea eb)) (by decide)
  -- Factor A = a + b + 2p, B = a + b - 2p (p = k1*l1 + k2*l2), then Brahmagupta a*b - p^2 = d^2!
  have h2 : CR.mul A B = CR.add (CR.sq (CR.sub a b)) (CR.mul (CR.ofInt 4) (CR.sq d)) := by
    let p := CR.add (CR.mul k1 l1) (CR.mul k2 l2)
    let ep := RExpr.add (.mul ek1 el1) (.mul ek2 el2)
    have hA : A = CR.add (CR.add a b) (CR.mul (CR.ofInt 2) p) :=
      rexpr_eq_of_norm env eA (.add (.add ea eb) (.mul (.const 2) ep)) (by decide)
    have hB : B = CR.sub (CR.add a b) (CR.mul (CR.ofInt 2) p) :=
      rexpr_eq_of_norm env eB (.sub (.add ea eb) (.mul (.const 2) ep)) (by decide)
    have hBrah : CR.sub (CR.mul a b) (CR.sq p) = CR.sq d :=
      rexpr_eq_of_norm env (.sub (.mul ea eb) (.mul ep ep)) (.mul ed ed) (by decide)
    rw [hA, hB]
    have hdiff : CR.mul (CR.add (CR.add a b) (CR.mul (CR.ofInt 2) p))
                        (CR.sub (CR.add a b) (CR.mul (CR.ofInt 2) p))
        = CR.add (CR.sq (CR.sub a b)) (CR.mul (CR.ofInt 4) (CR.sub (CR.mul a b) (CR.sq p))) := by
      let envP : Nat → R := fun i => match i with | 0 => a | 1 => b | _ => p
      exact rexpr_eq_of_norm envP
        (.mul (.add (.add (.var 0) (.var 1)) (.mul (.const 2) (.var 2)))
              (.sub (.add (.var 0) (.var 1)) (.mul (.const 2) (.var 2))))
        (.add (.mul (.sub (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
              (.mul (.const 4) (.sub (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 2))))) (by decide)
    rw [hdiff, hBrah]
  have h3 : CR.mul (CR.sq d)
      (CR.add (CR.mul (CR.sq (CR.sub a b)) (CR.add A B))
        (CR.mul (CR.sub (CR.mul (CR.ofInt 4) (CR.add a b)) (CR.mul (CR.ofInt 3) (CR.add A B)))
                (CR.mul A B)))
      = CR.mul (CR.ofInt (-4)) (CR.mul (CR.sq (CR.sq d)) (CR.add A B)) := by
    rw [h1, h2]
    -- Pure 3-variable (s := a+b, m := a-b, q := d^2) degree-2 collapse!
    let env3 : Nat → R := fun i =>
      match i with | 0 => CR.add a b | 1 => CR.sub a b | _ => CR.sq d
    let xs := RExpr.var 0; let xm := RExpr.var 1; let xq := RExpr.var 2
    let xS := RExpr.mul (.const 2) xs
    let xP := RExpr.add (.mul xm xm) (.mul (.const 4) xq)
    exact rexpr_eq_of_norm env3
      (.mul xq (.add (.mul (.mul xm xm) xS)
                     (.mul (.sub (.mul (.const 4) xs) (.mul (.const 3) xS)) xP)))
      (.mul (.const (-4)) (.mul (.mul xq xq) xS)) (by decide)
  exact ⟨h1, h2, h3⟩

/-- **Theorem 2.2 (Universal Non-Positivity of All Single-Mode `SDiff(T^2)` Curvatures):** -/
theorem arnold_sdiff_two_mode_nonpositive_int (k1 k2 l1 l2 : Int)
    (hk : k1 ≠ 0 ∨ k2 ≠ 0) (hl : l1 ≠ 0 ∨ l2 ≠ 0)
    (hplus : k1 + l1 ≠ 0 ∨ k2 + l2 ≠ 0) (hminus : k1 - l1 ≠ 0 ∨ k2 - l2 ≠ 0) :
    let a := k1 * k1 + k2 * k2
    let b := l1 * l1 + l2 * l2
    let d := k1 * l2 - k2 * l1
    let A := (k1 + l1) * (k1 + l1) + (k2 + l2) * (k2 + l2)
    let B := (k1 - l1) * (k1 - l1) + (k2 - l2) * (k2 - l2)
    0 < 16 * a * b * A * B ∧
    -4 * (d * d * (d * d)) * (A + B) ≤ 0 ∧
    (d ≠ 0 ↔ -4 * (d * d * (d * d)) * (A + B) < 0) := by
  intro a b d A B
  have hsumPos : ∀ x y : Int, (x ≠ 0 ∨ y ≠ 0) → 0 < x * x + y * y := by
    intro x y hxy
    have hx0 := int_sq_nonneg x
    have hy0 := int_sq_nonneg y
    rcases hxy with hx | hy
    · have := int_sq_pos x hx; omega
    · have := int_sq_pos y hy; omega
  have ha : 0 < a := hsumPos k1 k2 hk
  have hb : 0 < b := hsumPos l1 l2 hl
  have hA : 0 < A := hsumPos (k1 + l1) (k2 + l2) hplus
  have hB : 0 < B := hsumPos (k1 - l1) (k2 - l2) hminus
  have hAB : 0 < A + B := by omega
  have hden : 0 < 16 * a * b * A * B := by
    have h1 : 0 < 16 * a := Int.mul_pos (by decide) ha
    have h2 : 0 < 16 * a * b := Int.mul_pos h1 hb
    have h3 : 0 < 16 * a * b * A := Int.mul_pos h2 hA
    exact Int.mul_pos h3 hB
  have hd4_nn : 0 ≤ d * d * (d * d) := int_sq_nonneg (d * d)
  have hnum_le : -4 * (d * d * (d * d)) * (A + B) ≤ 0 := by
    have h1 : 0 ≤ (d * d * (d * d)) * (A + B) := Int.mul_nonneg hd4_nn (Int.le_of_lt hAB)
    rw [Int.mul_assoc]; omega
  refine ⟨hden, hnum_le, ?_⟩
  constructor
  · intro hd
    have hd2 : 0 < d * d := int_sq_pos d hd
    have hd4 : 0 < d * d * (d * d) := Int.mul_pos hd2 hd2
    have h1 : 0 < (d * d * (d * d)) * (A + B) := Int.mul_pos hd4 hAB
    rw [Int.mul_assoc]; omega
  · intro hlt hd0
    rw [hd0] at hlt
    simp at hlt

-- Exact Untruncated Sparse Rational Levi-Civita Engine on SDiff(T^2) Cosine Subalgebra
abbrev Mode := Int × Int
abbrev SVec := List (Mode × Q)

def sdiffCanon (m : Mode) : Mode :=
  if m == (0, 0) then (0, 0)
  else if m.1 > 0 || (m.1 == 0 && m.2 > 0) then m
  else (-m.1, -m.2)

def modeCross (a b : Mode) : Int := a.1 * b.2 - a.2 * b.1
def modeNorm2 (a : Mode) : Int := a.1 * a.1 + a.2 * a.2

def modeLt (a b : Mode) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

def svecInsert (m : Mode) (c : Q) : SVec → SVec
  | [] => if c.num == 0 || m == (0, 0) then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let s := qAdd c c'
      if s.num == 0 then rest else (m', s) :: rest
    else if modeLt m m' then
      if c.num == 0 || m == (0, 0) then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else (m', c') :: svecInsert m c rest

def svecAdd (u v : SVec) : SVec :=
  v.foldl (fun acc (m, c) => svecInsert m c acc) u

def svecScale (sc : Q) (u : SVec) : SVec :=
  if sc.num == 0 then []
  else u.filterMap fun (m, c) =>
    let p := qMul sc c
    if p.num == 0 then none else some (m, p)

def svecSub (u v : SVec) : SVec := svecAdd u (svecScale (qInt (-1)) v)

def svecCoeff (u : SVec) (m : Mode) : Q :=
  match u.find? (fun (m', _) => m' == m) with
  | some (_, c) => c
  | none => qInt 0

def svecInner (u v : SVec) : Q :=
  u.foldl (fun acc (m, cm) =>
    let cv := svecCoeff v m
    if cv.num == 0 then acc
    else qAdd acc (qMul (qMul cm cv) (qInt (modeNorm2 m)))) (qInt 0)

def sdiffBr (u v : SVec) : SVec :=
  u.foldl (fun acc (m, cm) =>
    v.foldl (fun acc2 (n, cn) =>
      let cr := modeCross m n
      if cr == 0 then acc2
      else
        let coeff := qMul (qMul cm cn) (qNorm cr 2)
        let pm := sdiffCanon (m.1 - n.1, m.2 - n.2)
        let pp := sdiffCanon (m.1 + n.1, m.2 + n.2)
        let acc3 := if pm == (0, 0) then acc2 else svecInsert pm coeff acc2
        if pp == (0, 0) then acc3 else svecInsert pp (qNeg coeff) acc3) acc) []

def sdiffB (u v : SVec) : SVec :=
  -- Candidate modes p = canon(m +- n)
  let cands := u.foldl (fun acc (m, _) =>
    v.foldl (fun acc2 (n, _) =>
      let p1 := sdiffCanon (m.1 + n.1, m.2 + n.2)
      let p2 := sdiffCanon (m.1 - n.1, m.2 - n.2)
      let a1 := if p1 == (0, 0) || acc2.contains p1 then acc2 else p1 :: acc2
      if p2 == (0, 0) || a1.contains p2 then a1 else p2 :: a1) acc) ([] : List Mode)
  cands.foldl (fun acc p =>
    let val := svecInner u (sdiffBr v [(p, qInt 1)])
    if val.num == 0 then acc
    else svecInsert p (qDiv val (qInt (modeNorm2 p))) acc) []

def sdiffNabla (u v : SVec) : SVec :=
  svecScale (qNorm 1 2) (svecSub (svecSub (sdiffBr u v) (sdiffB u v)) (sdiffB v u))

def sdiffK (u v : SVec) : Q :=
  let t1 := sdiffNabla u (sdiffNabla v v)
  let t2 := sdiffNabla v (sdiffNabla u v)
  let t3 := sdiffNabla (sdiffBr u v) v
  let ruvv := svecSub (svecSub t1 t2) t3
  let num := svecInner ruvv u
  let den := qSub (qMul (svecInner u u) (svecInner v v)) (qMul (svecInner u v) (svecInner u v))
  qDiv num den

/-- **Theorem 2.3 (Exact Untruncated `SDiff(T^2)` Levi-Civita Curvatures & Minimal
    Multi-Mode Positive-Curvature Island `K = +17/468 > 0`):** -/
theorem arnold_sdiff_positive_curvature_island_17_468 :
    let uPos : SVec := [((1, 0), qInt 1), ((1, 1), qInt 1)]
    let vPos : SVec := [((2, 0), qInt 1), ((2, 1), qInt 1)]
    let wTest : SVec := [((1, 2), qInt 1)]
    -- Adjointness of B and metric compatibility / torsion-freeness on (uPos, vPos, wTest):
    svecInner (sdiffB uPos vPos) wTest = svecInner uPos (sdiffBr vPos wTest) ∧
    svecSub (sdiffNabla uPos vPos) (sdiffNabla vPos uPos) = sdiffBr uPos vPos ∧
    qAdd (svecInner (sdiffNabla uPos vPos) wTest) (svecInner vPos (sdiffNabla uPos wTest)) = qInt 0 ∧
    -- Single-mode negative curvatures match collapsed formula:
    sdiffK [((1, 0), qInt 1)] [((0, 1), qInt 1)] = qNorm (-1) 4 ∧
    sdiffK [((1, 0), qInt 1)] [((1, 1), qInt 1)] = qNorm (-3) 20 ∧
    sdiffK [((1, 1), qInt 1)] [((1, -1), qInt 1)] = qNorm (-1) 2 ∧
    sdiffK [((3, 1), qInt 1)] [((1, 2), qInt 1)] = qNorm (-3) 4 ∧
    -- Minimal multi-mode positive-curvature island:
    sdiffK uPos vPos = qNorm 17 468 ∧
    (sdiffK uPos vPos).num > 0 := by
  decide

-- Exact Integer Zeitlin su(3) (8 nonzero modes of (Z/3Z)^2)
def modes3 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

def s3Val (r : Int) : Int :=
  match r % 3 with
  | 0 => 0
  | 1 => 1
  | _ => -1

def z3ModeAdd (a b : Nat × Nat) : Nat × Nat := ((a.1 + b.1) % 3, (a.2 + b.2) % 3)

def z3ModeCross (a b : Nat × Nat) : Int := (a.1 : Int) * (b.2 : Int) - (a.2 : Int) * (b.1 : Int)

def z3JacobiTriple (a b c : Nat × Nat) : Bool :=
  let terms := [(a, b, c), (b, c, a), (c, a, b)]
  modes3.all fun target =>
    let coeff := terms.foldl (fun acc (x, y, z) =>
      let c1 := s3Val (z3ModeCross x y)
      let xy := z3ModeAdd x y
      if c1 == 0 || xy == (0, 0) then acc
      else
        let c2 := s3Val (z3ModeCross xy z)
        let xyz := z3ModeAdd xy z
        if c2 != 0 && xyz == target then acc + c1 * c2 else acc) 0
    coeff == 0

/-- **Theorem 2.4 (Exact Integer Zeitlin `su(3)` Antisymmetry & Full `512`-Triple Jacobi):** -/
theorem zeitlin_su3_jacobi_512_triples :
    (modes3.all fun a => modes3.all fun b =>
      s3Val (z3ModeCross a b) == -s3Val (z3ModeCross b a)) = true ∧
    (modes3.all fun a => modes3.all fun b => modes3.all fun c =>
      z3JacobiTriple a b c) = true := by
  decide

-- Universal CR R 4-dim Cosine Subalgebra of Zeitlin su(3) (isomorphic to so(3) + R!)
structure Vec4 (R : Type) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  deriving DecidableEq

def vec4Add {R : Type} [CR R] (u v : Vec4 R) : Vec4 R :=
  ⟨CR.add u.x0 v.x0, CR.add u.x1 v.x1, CR.add u.x2 v.x2, CR.add u.x3 v.x3⟩

def vec4Neg {R : Type} [CR R] (u : Vec4 R) : Vec4 R :=
  ⟨CR.neg u.x0, CR.neg u.x1, CR.neg u.x2, CR.neg u.x3⟩

def vec4Scale {R : Type} [CR R] (c : R) (u : Vec4 R) : Vec4 R :=
  ⟨CR.mul c u.x0, CR.mul c u.x1, CR.mul c u.x2, CR.mul c u.x3⟩

def vec4Zero {R : Type} [CR R] : Vec4 R := ⟨CR.zero, CR.zero, CR.zero, CR.zero⟩

/-- Exact bracket on the 4-dim cosine subalgebra `{C_{(1,0)}, C_{(0,1)}, C_{(1,1)}, C_{(1,2)}}`
    of Zeitlin `su(3)`, valid over ANY commutative ring `CR R`. -/
def cos3Br {R : Type} [CR R] (u v : Vec4 R) : Vec4 R :=
  let d01 := CR.sub (CR.mul u.x0 v.x1) (CR.mul u.x1 v.x0)
  let d02 := CR.sub (CR.mul u.x0 v.x2) (CR.mul u.x2 v.x0)
  let d03 := CR.sub (CR.mul u.x0 v.x3) (CR.mul u.x3 v.x0)
  let d12 := CR.sub (CR.mul u.x1 v.x2) (CR.mul u.x2 v.x1)
  let d13 := CR.sub (CR.mul u.x1 v.x3) (CR.mul u.x3 v.x1)
  let d23 := CR.sub (CR.mul u.x2 v.x3) (CR.mul u.x3 v.x2)
  ⟨CR.add (CR.sub d12 d13) d23,
   CR.sub (CR.sub d03 d02) d23,
   CR.add (CR.sub d01 d03) d13,
   CR.sub (CR.sub d02 d01) d12⟩

/-- **Theorem 2.5 (Universal `CR R` Zeitlin `su(3)` 4-Dim Cosine Collapse to `so(3) + R`):**
    Over ANY commutative ring `CR R`:
    1. `cos3Br` is antisymmetric and satisfies the universal Jacobi identity for ALL `u, v, w : Vec4 R`;
    2. `Z = (1, 1, 1, 1)` is strictly central (`cos3Br Z u = 0` for ALL `u`);
    3. `e1 = (1, -1, 0, 0)`, `e2 = (0, 0, 1, -1)`, `e3 = (1, 1, -1, -1)` satisfy the exact
       `so(3)` relations `[e1, e2] = -2 e3`, `[e2, e3] = -4 e1`, `[e3, e1] = -4 e2`;
    4. The change-of-basis matrix `[Z, e1, e2, e3]` has determinant `8 != 0`. -/
theorem zeitlin_su3_cos4_iso_so3_plus_R {R : Type} [CR R] (u v w : Vec4 R) :
    let Z : Vec4 R := ⟨CR.one, CR.one, CR.one, CR.one⟩
    let e1 : Vec4 R := ⟨CR.one, CR.neg CR.one, CR.zero, CR.zero⟩
    let e2 : Vec4 R := ⟨CR.zero, CR.zero, CR.one, CR.neg CR.one⟩
    let e3 : Vec4 R := ⟨CR.one, CR.one, CR.neg CR.one, CR.neg CR.one⟩
    cos3Br u v = vec4Neg (cos3Br v u) ∧
    vec4Add (vec4Add (cos3Br (cos3Br u v) w) (cos3Br (cos3Br v w) u)) (cos3Br (cos3Br w u) v) = vec4Zero ∧
    cos3Br Z u = vec4Zero ∧
    cos3Br e1 e2 = vec4Scale (CR.ofInt (-2)) e3 ∧
    cos3Br e2 e3 = vec4Scale (CR.ofInt (-4)) e1 ∧
    cos3Br e3 e1 = vec4Scale (CR.ofInt (-4)) e2 ∧
    detIntQ [[1, 1, 1, 1], [1, -1, 0, 0], [0, 0, 1, -1], [1, 1, -1, -1]] = 8 := by
  intro Z e1 e2 e3
  let env : Nat → R := fun i =>
    match i with
    | 0 => u.x0 | 1 => u.x1 | 2 => u.x2 | 3 => u.x3
    | 4 => v.x0 | 5 => v.x1 | 6 => v.x2 | 7 => v.x3
    | 8 => w.x0 | 9 => w.x1 | 10 => w.x2 | _ => w.x3
  let ebr (a b : Vec4 RExpr) : Vec4 RExpr :=
    let d01 := RExpr.sub (.mul a.x0 b.x1) (.mul a.x1 b.x0)
    let d02 := RExpr.sub (.mul a.x0 b.x2) (.mul a.x2 b.x0)
    let d03 := RExpr.sub (.mul a.x0 b.x3) (.mul a.x3 b.x0)
    let d12 := RExpr.sub (.mul a.x1 b.x2) (.mul a.x2 b.x1)
    let d13 := RExpr.sub (.mul a.x1 b.x3) (.mul a.x3 b.x1)
    let d23 := RExpr.sub (.mul a.x2 b.x3) (.mul a.x3 b.x2)
    ⟨.add (.sub d12 d13) d23, .sub (.sub d03 d02) d23,
     .add (.sub d01 d03) d13, .sub (.sub d02 d01) d12⟩
  let eu : Vec4 RExpr := ⟨.var 0, .var 1, .var 2, .var 3⟩
  let ev : Vec4 RExpr := ⟨.var 4, .var 5, .var 6, .var 7⟩
  let ew : Vec4 RExpr := ⟨.var 8, .var 9, .var 10, .var 11⟩
  let eZ : Vec4 RExpr := ⟨.const 1, .const 1, .const 1, .const 1⟩
  let ee1 : Vec4 RExpr := ⟨.const 1, .const (-1), .const 0, .const 0⟩
  let ee2 : Vec4 RExpr := ⟨.const 0, .const 0, .const 1, .const (-1)⟩
  let ee3 : Vec4 RExpr := ⟨.const 1, .const 1, .const (-1), .const (-1)⟩
  have mk4 : ∀ {a0 b0 a1 b1 a2 b2 a3 b3 : R},
      a0 = b0 → a1 = b1 → a2 = b2 → a3 = b3 → Vec4.mk a0 a1 a2 a3 = Vec4.mk b0 b1 b2 b3 := by
    intro _ _ _ _ _ _ _ _ h0 h1 h2 h3; rw [h0, h1, h2, h3]
  have hanti : cos3Br u v = vec4Neg (cos3Br v u) := by
    let l := ebr eu ev; let r := ebr ev eu
    have c0 := rexpr_eq_of_norm env l.x0 (.neg r.x0) (by decide)
    have c1 := rexpr_eq_of_norm env l.x1 (.neg r.x1) (by decide)
    have c2 := rexpr_eq_of_norm env l.x2 (.neg r.x2) (by decide)
    have c3 := rexpr_eq_of_norm env l.x3 (.neg r.x3) (by decide)
    exact mk4 c0 c1 c2 c3
  have hjac : vec4Add (vec4Add (cos3Br (cos3Br u v) w) (cos3Br (cos3Br v w) u))
      (cos3Br (cos3Br w u) v) = vec4Zero := by
    -- Quotient out central Z = (1,1,1,1): for a3 = b3 = 0, cos3Br(a, b) = (a x b, -sum(a x b))!
    have hshift : ∀ a b : Vec4 R,
        cos3Br a b = cos3Br ⟨CR.sub a.x0 a.x3, CR.sub a.x1 a.x3, CR.sub a.x2 a.x3, CR.zero⟩
                            ⟨CR.sub b.x0 b.x3, CR.sub b.x1 b.x3, CR.sub b.x2 b.x3, CR.zero⟩ := by
      intro a b
      let envS : Nat → R := fun i =>
        match i with
        | 0 => a.x0 | 1 => a.x1 | 2 => a.x2 | 3 => a.x3
        | 4 => b.x0 | 5 => b.x1 | 6 => b.x2 | _ => b.x3
      let ea : Vec4 RExpr := ⟨.var 0, .var 1, .var 2, .var 3⟩
      let eb : Vec4 RExpr := ⟨.var 4, .var 5, .var 6, .var 7⟩
      let ea' : Vec4 RExpr := ⟨.sub (.var 0) (.var 3), .sub (.var 1) (.var 3), .sub (.var 2) (.var 3), .const 0⟩
      let eb' : Vec4 RExpr := ⟨.sub (.var 4) (.var 7), .sub (.var 5) (.var 7), .sub (.var 6) (.var 7), .const 0⟩
      let l := ebr ea eb; let r := ebr ea' eb'
      exact mk4 (rexpr_eq_of_norm envS l.x0 r.x0 (by decide)) (rexpr_eq_of_norm envS l.x1 r.x1 (by decide))
                (rexpr_eq_of_norm envS l.x2 r.x2 (by decide)) (rexpr_eq_of_norm envS l.x3 r.x3 (by decide))
    let u' : Vec4 R := ⟨CR.sub u.x0 u.x3, CR.sub u.x1 u.x3, CR.sub u.x2 u.x3, CR.zero⟩
    let v' : Vec4 R := ⟨CR.sub v.x0 v.x3, CR.sub v.x1 v.x3, CR.sub v.x2 v.x3, CR.zero⟩
    let w' : Vec4 R := ⟨CR.sub w.x0 w.x3, CR.sub w.x1 w.x3, CR.sub w.x2 w.x3, CR.zero⟩
    have hsub0 : ∀ x : R, CR.sub x CR.zero = x := fun x => by
      simp only [CR.sub, CR.neg_zero, CR.add_zero]
    have h1 : cos3Br (cos3Br u v) w = cos3Br (cos3Br u' v') w' := by
      rw [hshift u v, hshift (cos3Br u' v') w, hshift (cos3Br u' v') w']
      simp only [w', hsub0]
    have h2 : cos3Br (cos3Br v w) u = cos3Br (cos3Br v' w') u' := by
      rw [hshift v w, hshift (cos3Br v' w') u, hshift (cos3Br v' w') u']
      simp only [u', hsub0]
    have h3 : cos3Br (cos3Br w u) v = cos3Br (cos3Br w' u') v' := by
      rw [hshift w u, hshift (cos3Br w' u') v, hshift (cos3Br w' u') v']
      simp only [v', hsub0]
    rw [h1, h2, h3]
    -- Express cos3Br(a, b) with a3 = b3 = 0 via 3D cross product p = a x b and s = p0 + p1 + p2!
    let cross3 (a0 a1 a2 b0 b1 b2 : R) : R × R × R :=
      (CR.sub (CR.mul a1 b2) (CR.mul a2 b1),
       CR.sub (CR.mul a2 b0) (CR.mul a0 b2),
       CR.sub (CR.mul a0 b1) (CR.mul a1 b0))
    let dot3 (a0 a1 a2 b0 b1 b2 : R) : R :=
      CR.add (CR.add (CR.mul a0 b0) (CR.mul a1 b1)) (CR.mul a2 b2)
    -- Step A: For a3 = b3 = c3 = 0, cos3Br (cos3Br a b) c = ((p + s*1) x c, -sum)!
    -- Decompose each component into BAC-CAB ((a.c)b_i - (b.c)a_i) + s * (c_{i+2} - c_{i+1})!
    have hstep : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 : R,
        let (p0, p1, p2) := cross3 a0 a1 a2 b0 b1 b2
        let s := CR.add (CR.add p0 p1) p2
        let ac := dot3 a0 a1 a2 c0 c1 c2
        let bc := dot3 b0 b1 b2 c0 c1 c2
        let q0 := CR.add (CR.sub (CR.mul ac b0) (CR.mul bc a0)) (CR.mul s (CR.sub c2 c1))
        let q1 := CR.add (CR.sub (CR.mul ac b1) (CR.mul bc a1)) (CR.mul s (CR.sub c0 c2))
        let q2 := CR.add (CR.sub (CR.mul ac b2) (CR.mul bc a2)) (CR.mul s (CR.sub c1 c0))
        cos3Br (cos3Br ⟨a0, a1, a2, CR.zero⟩ ⟨b0, b1, b2, CR.zero⟩) ⟨c0, c1, c2, CR.zero⟩
          = ⟨q0, q1, q2, CR.neg (CR.add (CR.add q0 q1) q2)⟩ := by
      intro a0 a1 a2 b0 b1 b2 c0 c1 c2
      -- First prove cos3Br (a, b) = (p0, p1, p2, -s) (6 vars, deg 2 -> instant!)
      have hbr1 : cos3Br ⟨a0, a1, a2, CR.zero⟩ ⟨b0, b1, b2, CR.zero⟩
          = ⟨(cross3 a0 a1 a2 b0 b1 b2).1, (cross3 a0 a1 a2 b0 b1 b2).2.1,
             (cross3 a0 a1 a2 b0 b1 b2).2.2,
             CR.neg (CR.add (CR.add (cross3 a0 a1 a2 b0 b1 b2).1 (cross3 a0 a1 a2 b0 b1 b2).2.1)
                            (cross3 a0 a1 a2 b0 b1 b2).2.2)⟩ := by
        let e6 : Nat → R := fun i =>
          match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | _ => b2
        let l := ebr ⟨.var 0, .var 1, .var 2, .const 0⟩ ⟨.var 3, .var 4, .var 5, .const 0⟩
        let xp0 := RExpr.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))
        let xp1 := RExpr.sub (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 5))
        let xp2 := RExpr.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))
        exact mk4 (rexpr_eq_of_norm e6 l.x0 xp0 (by decide)) (rexpr_eq_of_norm e6 l.x1 xp1 (by decide))
                  (rexpr_eq_of_norm e6 l.x2 xp2 (by decide))
                  (rexpr_eq_of_norm e6 l.x3 (.neg (.add (.add xp0 xp1) xp2)) (by decide))
      rw [hbr1]
      -- Next prove cos3Br (p0, p1, p2, -s) (c0, c1, c2, 0) = ((p x c) + s*(1 x c), -sum) (6 vars, deg 2!)
      let p0 := (cross3 a0 a1 a2 b0 b1 b2).1
      let p1 := (cross3 a0 a1 a2 b0 b1 b2).2.1
      let p2 := (cross3 a0 a1 a2 b0 b1 b2).2.2
      let s := CR.add (CR.add p0 p1) p2
      have hbr2 : cos3Br ⟨p0, p1, p2, CR.neg s⟩ ⟨c0, c1, c2, CR.zero⟩
          = ⟨CR.add (CR.sub (CR.mul p1 c2) (CR.mul p2 c1)) (CR.mul s (CR.sub c2 c1)),
             CR.add (CR.sub (CR.mul p2 c0) (CR.mul p0 c2)) (CR.mul s (CR.sub c0 c2)),
             CR.add (CR.sub (CR.mul p0 c1) (CR.mul p1 c0)) (CR.mul s (CR.sub c1 c0)),
             CR.neg (CR.add (CR.add
               (CR.add (CR.sub (CR.mul p1 c2) (CR.mul p2 c1)) (CR.mul s (CR.sub c2 c1)))
               (CR.add (CR.sub (CR.mul p2 c0) (CR.mul p0 c2)) (CR.mul s (CR.sub c0 c2))))
               (CR.add (CR.sub (CR.mul p0 c1) (CR.mul p1 c0)) (CR.mul s (CR.sub c1 c0))))⟩ := by
        let e6 : Nat → R := fun i =>
          match i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => c0 | 4 => c1 | _ => c2
        let xs := RExpr.add (.add (.var 0) (.var 1)) (.var 2)
        let l := ebr ⟨.var 0, .var 1, .var 2, .neg xs⟩ ⟨.var 3, .var 4, .var 5, .const 0⟩
        let r0 := RExpr.add (.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))) (.mul xs (.sub (.var 5) (.var 4)))
        let r1 := RExpr.add (.sub (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 5))) (.mul xs (.sub (.var 3) (.var 5)))
        let r2 := RExpr.add (.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))) (.mul xs (.sub (.var 4) (.var 3)))
        exact mk4 (rexpr_eq_of_norm e6 l.x0 r0 (by decide)) (rexpr_eq_of_norm e6 l.x1 r1 (by decide))
                  (rexpr_eq_of_norm e6 l.x2 r2 (by decide))
                  (rexpr_eq_of_norm e6 l.x3 (.neg (.add (.add r0 r1) r2)) (by decide))
      -- Finally prove 3D BAC-CAB componentwise (ONLY 6 vars per component!):
      have hbac0 : CR.sub (CR.mul p1 c2) (CR.mul p2 c1)
          = CR.sub (CR.mul (dot3 a0 a1 a2 c0 c1 c2) b0) (CR.mul (dot3 b0 b1 b2 c0 c1 c2) a0) := by
        let e8 : Nat → R := fun i =>
          match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2
        let xp1 := RExpr.sub (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 5))
        let xp2 := RExpr.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))
        let eac := RExpr.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8))
        let ebc := RExpr.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 8))
        exact rexpr_eq_of_norm e8 (.sub (.mul xp1 (.var 8)) (.mul xp2 (.var 7)))
          (.sub (.mul eac (.var 3)) (.mul ebc (.var 0))) (by decide)
      have hbac1 : CR.sub (CR.mul p2 c0) (CR.mul p0 c2)
          = CR.sub (CR.mul (dot3 a0 a1 a2 c0 c1 c2) b1) (CR.mul (dot3 b0 b1 b2 c0 c1 c2) a1) := by
        let e8 : Nat → R := fun i =>
          match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2
        let xp2 := RExpr.sub (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 3))
        let xp0 := RExpr.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))
        let eac := RExpr.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8))
        let ebc := RExpr.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 8))
        exact rexpr_eq_of_norm e8 (.sub (.mul xp2 (.var 6)) (.mul xp0 (.var 8)))
          (.sub (.mul eac (.var 4)) (.mul ebc (.var 1))) (by decide)
      have hbac2 : CR.sub (CR.mul p0 c1) (CR.mul p1 c0)
          = CR.sub (CR.mul (dot3 a0 a1 a2 c0 c1 c2) b2) (CR.mul (dot3 b0 b1 b2 c0 c1 c2) a2) := by
        let e8 : Nat → R := fun i =>
          match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2
        let xp0 := RExpr.sub (.mul (.var 1) (.var 5)) (.mul (.var 2) (.var 4))
        let xp1 := RExpr.sub (.mul (.var 2) (.var 3)) (.mul (.var 0) (.var 5))
        let eac := RExpr.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8))
        let ebc := RExpr.add (.add (.mul (.var 3) (.var 6)) (.mul (.var 4) (.var 7))) (.mul (.var 5) (.var 8))
        exact rexpr_eq_of_norm e8 (.sub (.mul xp0 (.var 7)) (.mul xp1 (.var 6)))
          (.sub (.mul eac (.var 5)) (.mul ebc (.var 2))) (by decide)
      rw [hbr2, hbac0, hbac1, hbac2]
    -- Step B: Cramer's 3D cyclic identity: s_ab*(c_j - c_i) + s_bc*(a_j - a_i) + s_ca*(b_j - b_i) = 0!
    -- Since s_ab = det(a,b,1), s_ab*c_k + s_bc*a_k + s_ca*b_k = det(a,b,c) (independent of k!),
    -- its difference between any two coordinates j and i is identically 0!
    have hcramer : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 : R,
        let sab := CR.add (CR.add (cross3 a0 a1 a2 b0 b1 b2).1 (cross3 a0 a1 a2 b0 b1 b2).2.1) (cross3 a0 a1 a2 b0 b1 b2).2.2
        let sbc := CR.add (CR.add (cross3 b0 b1 b2 c0 c1 c2).1 (cross3 b0 b1 b2 c0 c1 c2).2.1) (cross3 b0 b1 b2 c0 c1 c2).2.2
        let sca := CR.add (CR.add (cross3 c0 c1 c2 a0 a1 a2).1 (cross3 c0 c1 c2 a0 a1 a2).2.1) (cross3 c0 c1 c2 a0 a1 a2).2.2
        let det3 := dot3 a0 a1 a2 (cross3 b0 b1 b2 c0 c1 c2).1 (cross3 b0 b1 b2 c0 c1 c2).2.1 (cross3 b0 b1 b2 c0 c1 c2).2.2
        CR.add (CR.add (CR.mul sab c0) (CR.mul sbc a0)) (CR.mul sca b0) = det3 ∧
        CR.add (CR.add (CR.mul sab c1) (CR.mul sbc a1)) (CR.mul sca b1) = det3 ∧
        CR.add (CR.add (CR.mul sab c2) (CR.mul sbc a2)) (CR.mul sca b2) = det3 := by
      intro a0 a1 a2 b0 b1 b2 c0 c1 c2
      let e9 : Nat → R := fun i =>
        match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2
      let ec3 (x0 x1 x2 y0 y1 y2 : RExpr) : RExpr × RExpr × RExpr :=
        (.sub (.mul x1 y2) (.mul x2 y1), .sub (.mul x2 y0) (.mul x0 y2), .sub (.mul x0 y1) (.mul x1 y0))
      let esum (t : RExpr × RExpr × RExpr) : RExpr := .add (.add t.1 t.2.1) t.2.2
      let esab := esum (ec3 (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
      let pbc := ec3 (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
      let esbc := esum pbc
      let esca := esum (ec3 (.var 6) (.var 7) (.var 8) (.var 0) (.var 1) (.var 2))
      let edet := RExpr.add (.add (.mul (.var 0) pbc.1) (.mul (.var 1) pbc.2.1)) (.mul (.var 2) pbc.2.2)
      exact ⟨rexpr_eq_of_norm e9 (.add (.add (.mul esab (.var 6)) (.mul esbc (.var 0))) (.mul esca (.var 3))) edet (by decide),
             rexpr_eq_of_norm e9 (.add (.add (.mul esab (.var 7)) (.mul esbc (.var 1))) (.mul esca (.var 4))) edet (by decide),
             rexpr_eq_of_norm e9 (.add (.add (.mul esab (.var 8)) (.mul esbc (.var 2))) (.mul esca (.var 5))) edet (by decide)⟩
    -- Combine Step A + Step B: BAC-CAB cancels trivially by dot3 symmetry, Cramer cancels by hcramer!
    rw [hstep u'.x0 u'.x1 u'.x2 v'.x0 v'.x1 v'.x2 w'.x0 w'.x1 w'.x2,
        hstep v'.x0 v'.x1 v'.x2 w'.x0 w'.x1 w'.x2 u'.x0 u'.x1 u'.x2,
        hstep w'.x0 w'.x1 w'.x2 u'.x0 u'.x1 u'.x2 v'.x0 v'.x1 v'.x2]
    have hdotSym : ∀ x0 x1 x2 y0 y1 y2 : R, dot3 x0 x1 x2 y0 y1 y2 = dot3 y0 y1 y2 x0 x1 x2 := by
      intro x0 x1 x2 y0 y1 y2
      simp only [dot3, CR.mul_comm]
    have hcr := hcramer u'.x0 u'.x1 u'.x2 v'.x0 v'.x1 v'.x2 w'.x0 w'.x1 w'.x2
    -- Helper: if (d_ab*c_j + d_bc*a_j + d_ca*b_j) = D = (d_ab*c_i + d_bc*a_i + d_ca*b_i), then the sum = 0!
    have hzeroComp : ∀ (A B C x y z s1 s2 s3 p1 p2 p3 q1 q2 q3 D : R),
        CR.add (CR.add (CR.mul s1 p1) (CR.mul s2 p2)) (CR.mul s3 p3) = D →
        CR.add (CR.add (CR.mul s1 q1) (CR.mul s2 q2)) (CR.mul s3 q3) = D →
        CR.add (CR.add (CR.add (CR.sub (CR.mul B y) (CR.mul C x)) (CR.mul s1 (CR.sub p1 q1)))
                       (CR.add (CR.sub (CR.mul A z) (CR.mul B y)) (CR.mul s2 (CR.sub p2 q2))))
               (CR.add (CR.sub (CR.mul C x) (CR.mul A z)) (CR.mul s3 (CR.sub p3 q3))) = CR.zero := by
      intro A B C x y z s1 s2 s3 p1 p2 p3 q1 q2 q3 D hP hQ
      have hsplit : ∀ u1 u2 u3 v1 v2 v3 : R,
          CR.add (CR.add (CR.add u1 v1) (CR.add u2 v2)) (CR.add u3 v3)
            = CR.add (CR.add (CR.add u1 u2) u3) (CR.add (CR.add v1 v2) v3) := by
        intro u1 u2 u3 v1 v2 v3
        let ev6 : Nat → R := fun i => match i with | 0 => u1 | 1 => u2 | 2 => u3 | 3 => v1 | 4 => v2 | _ => v3
        exact rexpr_eq_of_norm ev6
          (.add (.add (.add (.var 0) (.var 3)) (.add (.var 1) (.var 4))) (.add (.var 2) (.var 5)))
          (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.add (.var 3) (.var 4)) (.var 5))) (by decide)
      have hbc0 : CR.add (CR.add (CR.sub (CR.mul B y) (CR.mul C x)) (CR.sub (CR.mul A z) (CR.mul B y)))
                         (CR.sub (CR.mul C x) (CR.mul A z)) = CR.zero := by
        let ev3 : Nat → R := fun i => match i with | 0 => CR.mul B y | 1 => CR.mul C x | _ => CR.mul A z
        exact rexpr_eq_of_norm ev3
          (.add (.add (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 0))) (.sub (.var 1) (.var 2)))
          (.const 0) (by decide)
      have hcrSplit : CR.add (CR.add (CR.mul s1 (CR.sub p1 q1)) (CR.mul s2 (CR.sub p2 q2)))
                             (CR.mul s3 (CR.sub p3 q3))
          = CR.sub (CR.add (CR.add (CR.mul s1 p1) (CR.mul s2 p2)) (CR.mul s3 p3))
                   (CR.add (CR.add (CR.mul s1 q1) (CR.mul s2 q2)) (CR.mul s3 q3)) := by
        let ev9 : Nat → R := fun i =>
          match i with | 0 => s1 | 1 => s2 | 2 => s3 | 3 => p1 | 4 => p2 | 5 => p3 | 6 => q1 | 7 => q2 | _ => q3
        exact rexpr_eq_of_norm ev9
          (.add (.add (.mul (.var 0) (.sub (.var 3) (.var 6))) (.mul (.var 1) (.sub (.var 4) (.var 7))))
                (.mul (.var 2) (.sub (.var 5) (.var 8))))
          (.sub (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 4))) (.mul (.var 2) (.var 5)))
                (.add (.add (.mul (.var 0) (.var 6)) (.mul (.var 1) (.var 7))) (.mul (.var 2) (.var 8)))) (by decide)
      rw [hsplit, hbc0, CR.zero_add, hcrSplit, hP, hQ]
      exact CR.add_neg D
    have hnegSum : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 : R,
        CR.add (CR.add a0 b0) c0 = CR.zero →
        CR.add (CR.add a1 b1) c1 = CR.zero →
        CR.add (CR.add a2 b2) c2 = CR.zero →
        CR.add (CR.add (CR.neg (CR.add (CR.add a0 a1) a2)) (CR.neg (CR.add (CR.add b0 b1) b2)))
               (CR.neg (CR.add (CR.add c0 c1) c2)) = CR.zero := by
      intro a0 a1 a2 b0 b1 b2 c0 c1 c2 h0 h1 h2
      have hre : CR.add (CR.add (CR.neg (CR.add (CR.add a0 a1) a2)) (CR.neg (CR.add (CR.add b0 b1) b2)))
                        (CR.neg (CR.add (CR.add c0 c1) c2))
          = CR.neg (CR.add (CR.add (CR.add (CR.add a0 b0) c0) (CR.add (CR.add a1 b1) c1))
                           (CR.add (CR.add a2 b2) c2)) := by
        let ev9 : Nat → R := fun i =>
          match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => b0 | 4 => b1 | 5 => b2 | 6 => c0 | 7 => c1 | _ => c2
        exact rexpr_eq_of_norm ev9
          (.add (.add (.neg (.add (.add (.var 0) (.var 1)) (.var 2)))
                      (.neg (.add (.add (.var 3) (.var 4)) (.var 5))))
                (.neg (.add (.add (.var 6) (.var 7)) (.var 8))))
          (.neg (.add (.add (.add (.add (.var 0) (.var 3)) (.var 6))
                            (.add (.add (.var 1) (.var 4)) (.var 7)))
                      (.add (.add (.var 2) (.var 5)) (.var 8)))) (by decide)
      rw [hre, h0, h1, h2, CR.zero_add, CR.zero_add, CR.neg_zero]
    simp only [vec4Add, vec4Zero]
    have hvu : dot3 v'.x0 v'.x1 v'.x2 u'.x0 u'.x1 u'.x2 = dot3 u'.x0 u'.x1 u'.x2 v'.x0 v'.x1 v'.x2 :=
      hdotSym _ _ _ _ _ _
    have hwu : dot3 w'.x0 w'.x1 w'.x2 u'.x0 u'.x1 u'.x2 = dot3 u'.x0 u'.x1 u'.x2 w'.x0 w'.x1 w'.x2 :=
      hdotSym _ _ _ _ _ _
    have hwv : dot3 w'.x0 w'.x1 w'.x2 v'.x0 v'.x1 v'.x2 = dot3 v'.x0 v'.x1 v'.x2 w'.x0 w'.x1 w'.x2 :=
      hdotSym _ _ _ _ _ _
    rw [hvu, hwu, hwv]
    have hc0 := hzeroComp (dot3 u'.x0 u'.x1 u'.x2 v'.x0 v'.x1 v'.x2)
                          (dot3 u'.x0 u'.x1 u'.x2 w'.x0 w'.x1 w'.x2)
                          (dot3 v'.x0 v'.x1 v'.x2 w'.x0 w'.x1 w'.x2)
                          u'.x0 v'.x0 w'.x0 _ _ _ w'.x2 u'.x2 v'.x2 w'.x1 u'.x1 v'.x1 _ hcr.2.2 hcr.2.1
    have hc1 := hzeroComp (dot3 u'.x0 u'.x1 u'.x2 v'.x0 v'.x1 v'.x2)
                          (dot3 u'.x0 u'.x1 u'.x2 w'.x0 w'.x1 w'.x2)
                          (dot3 v'.x0 v'.x1 v'.x2 w'.x0 w'.x1 w'.x2)
                          u'.x1 v'.x1 w'.x1 _ _ _ w'.x0 u'.x0 v'.x0 w'.x2 u'.x2 v'.x2 _ hcr.1 hcr.2.2
    have hc2 := hzeroComp (dot3 u'.x0 u'.x1 u'.x2 v'.x0 v'.x1 v'.x2)
                          (dot3 u'.x0 u'.x1 u'.x2 w'.x0 w'.x1 w'.x2)
                          (dot3 v'.x0 v'.x1 v'.x2 w'.x0 w'.x1 w'.x2)
                          u'.x2 v'.x2 w'.x2 _ _ _ w'.x1 u'.x1 v'.x1 w'.x0 u'.x0 v'.x0 _ hcr.2.1 hcr.1
    have hc3 := hnegSum _ _ _ _ _ _ _ _ _ hc0 hc1 hc2
    exact mk4 hc0 hc1 hc2 hc3
  have hZ : cos3Br Z u = vec4Zero := by
    let l := ebr eZ eu
    have c0 := rexpr_eq_of_norm env l.x0 (.const 0) (by decide)
    have c1 := rexpr_eq_of_norm env l.x1 (.const 0) (by decide)
    have c2 := rexpr_eq_of_norm env l.x2 (.const 0) (by decide)
    have c3 := rexpr_eq_of_norm env l.x3 (.const 0) (by decide)
    exact mk4 c0 c1 c2 c3
  have h12 : cos3Br e1 e2 = vec4Scale (CR.ofInt (-2)) e3 := by
    let l := ebr ee1 ee2
    have c0 := rexpr_eq_of_norm env l.x0 (.mul (.const (-2)) ee3.x0) (by decide)
    have c1 := rexpr_eq_of_norm env l.x1 (.mul (.const (-2)) ee3.x1) (by decide)
    have c2 := rexpr_eq_of_norm env l.x2 (.mul (.const (-2)) ee3.x2) (by decide)
    have c3 := rexpr_eq_of_norm env l.x3 (.mul (.const (-2)) ee3.x3) (by decide)
    exact mk4 c0 c1 c2 c3
  have h23 : cos3Br e2 e3 = vec4Scale (CR.ofInt (-4)) e1 := by
    let l := ebr ee2 ee3
    have c0 := rexpr_eq_of_norm env l.x0 (.mul (.const (-4)) ee1.x0) (by decide)
    have c1 := rexpr_eq_of_norm env l.x1 (.mul (.const (-4)) ee1.x1) (by decide)
    have c2 := rexpr_eq_of_norm env l.x2 (.mul (.const (-4)) ee1.x2) (by decide)
    have c3 := rexpr_eq_of_norm env l.x3 (.mul (.const (-4)) ee1.x3) (by decide)
    exact mk4 c0 c1 c2 c3
  have h31 : cos3Br e3 e1 = vec4Scale (CR.ofInt (-4)) e2 := by
    let l := ebr ee3 ee1
    have c0 := rexpr_eq_of_norm env l.x0 (.mul (.const (-4)) ee2.x0) (by decide)
    have c1 := rexpr_eq_of_norm env l.x1 (.mul (.const (-4)) ee2.x1) (by decide)
    have c2 := rexpr_eq_of_norm env l.x2 (.mul (.const (-4)) ee2.x2) (by decide)
    have c3 := rexpr_eq_of_norm env l.x3 (.mul (.const (-4)) ee2.x3) (by decide)
    exact mk4 c0 c1 c2 c3
  exact ⟨hanti, hjac, hZ, h12, h23, h31, by decide⟩

-- Exact Rational Levi-Civita Connection on Zeitlin su(3) 4-dim Cosine Subalgebra (lap3 = 3,3,6,6)
def z3Basis (i : Fin 4) : Vec4 Q :=
  match i.val with
  | 0 => ⟨qInt 1, qInt 0, qInt 0, qInt 0⟩
  | 1 => ⟨qInt 0, qInt 1, qInt 0, qInt 0⟩
  | 2 => ⟨qInt 0, qInt 0, qInt 1, qInt 0⟩
  | _ => ⟨qInt 0, qInt 0, qInt 0, qInt 1⟩

def z3AddQ (u v : Vec4 Q) : Vec4 Q :=
  ⟨qAdd u.x0 v.x0, qAdd u.x1 v.x1, qAdd u.x2 v.x2, qAdd u.x3 v.x3⟩

def z3SubQ (u v : Vec4 Q) : Vec4 Q :=
  ⟨qSub u.x0 v.x0, qSub u.x1 v.x1, qSub u.x2 v.x2, qSub u.x3 v.x3⟩

def z3ScaleQ (c : Q) (u : Vec4 Q) : Vec4 Q :=
  ⟨qMul c u.x0, qMul c u.x1, qMul c u.x2, qMul c u.x3⟩

def z3InnerQ (u v : Vec4 Q) : Q :=
  qAdd (qAdd (qMul (qInt 3) (qMul u.x0 v.x0)) (qMul (qInt 3) (qMul u.x1 v.x1)))
       (qAdd (qMul (qInt 6) (qMul u.x2 v.x2)) (qMul (qInt 6) (qMul u.x3 v.x3)))

def z3BrQ (u v : Vec4 Q) : Vec4 Q :=
  let d01 := qSub (qMul u.x0 v.x1) (qMul u.x1 v.x0)
  let d02 := qSub (qMul u.x0 v.x2) (qMul u.x2 v.x0)
  let d03 := qSub (qMul u.x0 v.x3) (qMul u.x3 v.x0)
  let d12 := qSub (qMul u.x1 v.x2) (qMul u.x2 v.x1)
  let d13 := qSub (qMul u.x1 v.x3) (qMul u.x3 v.x1)
  let d23 := qSub (qMul u.x2 v.x3) (qMul u.x3 v.x2)
  ⟨qAdd (qSub d12 d13) d23,
   qSub (qSub d03 d02) d23,
   qAdd (qSub d01 d03) d13,
   qSub (qSub d02 d01) d12⟩

def z3BQ (u v : Vec4 Q) : Vec4 Q :=
  ⟨qDiv (z3InnerQ u (z3BrQ v (z3Basis ⟨0, by decide⟩))) (qInt 3),
   qDiv (z3InnerQ u (z3BrQ v (z3Basis ⟨1, by decide⟩))) (qInt 3),
   qDiv (z3InnerQ u (z3BrQ v (z3Basis ⟨2, by decide⟩))) (qInt 6),
   qDiv (z3InnerQ u (z3BrQ v (z3Basis ⟨3, by decide⟩))) (qInt 6)⟩

def z3NablaQ (u v : Vec4 Q) : Vec4 Q :=
  z3ScaleQ (qNorm 1 2) (z3SubQ (z3SubQ (z3BrQ u v) (z3BQ u v)) (z3BQ v u))

def z3KQ (u v : Vec4 Q) : Q :=
  let t1 := z3NablaQ u (z3NablaQ v v)
  let t2 := z3NablaQ v (z3NablaQ u v)
  let t3 := z3NablaQ (z3BrQ u v) v
  let ruvv := z3SubQ (z3SubQ t1 t2) t3
  let num := z3InnerQ ruvv u
  let den := qSub (qMul (z3InnerQ u u) (z3InnerQ v v)) (qMul (z3InnerQ u v) (z3InnerQ u v))
  qDiv num den

/-- **Theorem 2.6 (Zeitlin `su(3)` Levi-Civita Curvature `5/6` Positive Sign-Inversion):**
    On the discrete `T_3^2` Laplacian metric `(3, 3, 6, 6)`:
    1. `z3NablaQ` is torsion-free and metric-compatible on ALL `64` basis triples;
    2. Exact coordinate 2-plane curvatures are `-1/3` on `(1,0)-(0,1)`, `+3/16` on all
       four `{3,6}` planes, and `+5/24` on `(1,1)-(1,2)` — flipping `5/6` planes strictly
       positive in contrast to `SDiff(T^2)`'s universal `K <= 0`! -/
theorem zeitlin_su3_five_of_six_positive_curvature_flips :
    let b0 := z3Basis ⟨0, by decide⟩
    let b1 := z3Basis ⟨1, by decide⟩
    let b2 := z3Basis ⟨2, by decide⟩
    let b3 := z3Basis ⟨3, by decide⟩
    let bs := [b0, b1, b2, b3]
    (bs.all fun u => bs.all fun v => z3SubQ (z3NablaQ u v) (z3NablaQ v u) == z3BrQ u v) = true ∧
    (bs.all fun u => bs.all fun v => bs.all fun w =>
      qAdd (z3InnerQ (z3NablaQ u v) w) (z3InnerQ v (z3NablaQ u w)) == qInt 0) = true ∧
    z3KQ b0 b1 = qNorm (-1) 3 ∧
    z3KQ b0 b2 = qNorm 3 16 ∧
    z3KQ b1 b2 = qNorm 3 16 ∧
    z3KQ b0 b3 = qNorm 3 16 ∧
    z3KQ b1 b3 = qNorm 3 16 ∧
    z3KQ b2 b3 = qNorm 5 24 ∧
    ([z3KQ b0 b1, z3KQ b0 b2, z3KQ b1 b2, z3KQ b0 b3, z3KQ b1 b3, z3KQ b2 b3].filter
      fun k => k.num > 0).length = 5 := by
  decide

/-- **Theorem 2.7 (Universal Fjortoft / Arnold 3-Mode Triad Inertia Law):**
    For ALL squared wavenumbers `0 < a < b < g`, the Energy-Casimir fiber Hessian is
    strictly positive definite at the lowest mode `a`, strictly negative definite at the
    highest mode `g`, and strictly indefinite (Fjortoft dual cascade / Euler tennis-racket
    instability) at the intermediate mode `b`. -/
theorem triad_fjortoft_arnold_inertia_universal (a b g : Int)
    (ha : 0 < a) (hab : a < b) (hbg : b < g) :
    (0 < b * (b - a) ∧ 0 < g * (g - a)) ∧
    (a * (a - b) < 0 ∧ 0 < g * (g - b)) ∧
    (a * (a - g) < 0 ∧ b * (b - g) < 0) := by
  have hb : 0 < b := by omega
  have hg : 0 < g := by omega
  refine ⟨⟨Int.mul_pos hb (by omega), Int.mul_pos hg (by omega)⟩,
          ⟨Int.mul_neg_of_pos_of_neg ha (by omega), Int.mul_pos hg (by omega)⟩,
          ⟨Int.mul_neg_of_pos_of_neg ha (by omega), Int.mul_neg_of_pos_of_neg hb (by omega)⟩⟩

/-- **Theorem 2.8 (Universal `CR R` & `Int` Triad `E * Omega` Cauchy-Schwarz Floor):** -/
theorem triad_energy_enstrophy_cauchy_schwarz_ring {R : Type} [CR R]
    (w1 w2 w3 k1 k2 k3 : R) :
    let E := CR.add (CR.add (CR.mul w1 k1) (CR.mul w2 k2)) (CR.mul w3 k3)
    let Om1 := CR.add (CR.add (CR.mul w1 (CR.sq k1)) (CR.mul w2 (CR.sq k2))) (CR.mul w3 (CR.sq k3))
    let Om2 := CR.add (CR.add (CR.mul w1 (CR.cube k1)) (CR.mul w2 (CR.cube k2))) (CR.mul w3 (CR.cube k3))
    CR.sub (CR.mul E Om2) (CR.sq Om1) =
      CR.add
        (CR.add
          (CR.mul (CR.mul (CR.mul w1 w2) (CR.mul k1 k2)) (CR.sq (CR.sub k1 k2)))
          (CR.mul (CR.mul (CR.mul w1 w3) (CR.mul k1 k3)) (CR.sq (CR.sub k1 k3))))
        (CR.mul (CR.mul (CR.mul w2 w3) (CR.mul k2 k3)) (CR.sq (CR.sub k2 k3))) := by
  -- Factor x_i = w_i * k_i so the identity is degree 4 instead of degree 6 (instant)!
  have hdeg4 : ∀ x1 x2 x3 a1 a2 a3 : R,
      CR.sub (CR.mul (CR.add (CR.add x1 x2) x3)
                     (CR.add (CR.add (CR.mul x1 (CR.sq a1)) (CR.mul x2 (CR.sq a2))) (CR.mul x3 (CR.sq a3))))
             (CR.sq (CR.add (CR.add (CR.mul x1 a1) (CR.mul x2 a2)) (CR.mul x3 a3)))
      = CR.add (CR.add (CR.mul (CR.mul x1 x2) (CR.sq (CR.sub a1 a2)))
                       (CR.mul (CR.mul x1 x3) (CR.sq (CR.sub a1 a3))))
               (CR.mul (CR.mul x2 x3) (CR.sq (CR.sub a2 a3))) := by
    intro x1 x2 x3 a1 a2 a3
    let env : Nat → R := fun i =>
      match i with | 0 => x1 | 1 => x2 | 2 => x3 | 3 => a1 | 4 => a2 | _ => a3
    let ex1 := RExpr.var 0; let ex2 := RExpr.var 1; let ex3 := RExpr.var 2
    let ea1 := RExpr.var 3; let ea2 := RExpr.var 4; let ea3 := RExpr.var 5
    let eL := RExpr.sub
      (.mul (.add (.add ex1 ex2) ex3)
            (.add (.add (.mul ex1 (.mul ea1 ea1)) (.mul ex2 (.mul ea2 ea2))) (.mul ex3 (.mul ea3 ea3))))
      (.mul (.add (.add (.mul ex1 ea1) (.mul ex2 ea2)) (.mul ex3 ea3))
            (.add (.add (.mul ex1 ea1) (.mul ex2 ea2)) (.mul ex3 ea3)))
    let eR := RExpr.add
      (.add (.mul (.mul ex1 ex2) (.mul (.sub ea1 ea2) (.sub ea1 ea2)))
            (.mul (.mul ex1 ex3) (.mul (.sub ea1 ea3) (.sub ea1 ea3))))
      (.mul (.mul ex2 ex3) (.mul (.sub ea2 ea3) (.sub ea2 ea3)))
    exact rexpr_eq_of_norm env eL eR (by decide)
  have h0 := hdeg4 (CR.mul w1 k1) (CR.mul w2 k2) (CR.mul w3 k3) k1 k2 k3
  have ha : ∀ w k : R, CR.mul (CR.mul w k) k = CR.mul w (CR.sq k) := fun w k => CR.mul_assoc w k k
  have hb : ∀ w k : R, CR.mul (CR.mul w k) (CR.sq k) = CR.mul w (CR.cube k) := fun w k => by
    simp only [CR.sq, CR.cube, CR.mul_assoc]
  have hc : ∀ u1 u2 v1 v2 : R, CR.mul (CR.mul u1 v1) (CR.mul u2 v2) = CR.mul (CR.mul u1 u2) (CR.mul v1 v2) := by
    intro u1 u2 v1 v2
    rw [CR.mul_assoc u1, ← CR.mul_assoc v1, CR.mul_comm v1 u2, CR.mul_assoc u2, ← CR.mul_assoc u1]
  rw [ha, ha, ha, hb, hb, hb, hc w1 w2 k1 k2, hc w1 w3 k1 k3, hc w2 w3 k2 k3] at h0
  exact h0

/-! =========================================================================
    PILLAR 3: Arnold Boundary-Singularity Coxeter Foldings & Exact Integer
    W_8/4 Isometry E_8 = D_8^+ <-> Lambda(H_8)
    ========================================================================= -/

def geomSum {R : Type} [CR R] (t : R) : Nat → R
  | 0 => CR.zero
  | n + 1 => CR.add (geomSum t n) (CR.pow t n)

private theorem geomSum_mul_one_add_pow {R : Type} [CR R] (t : R) (n : Nat) :
    CR.mul (CR.add CR.one (CR.pow t n)) (geomSum t n) = geomSum t (2 * n) := by
  have hshift : ∀ k : Nat, CR.mul (CR.pow t n) (geomSum t k)
      = CR.sub (geomSum t (n + k)) (geomSum t n) := by
    intro k
    induction k with
    | zero =>
      simp only [geomSum, Nat.add_zero, CR.mul_zero, CR.sub, CR.add_neg]
    | succ m ih =>
      simp only [geomSum, CR.left_distrib, ih, ← CR.pow_add]
      simp only [CR.sub]
      rw [CR.add_assoc (geomSum t (n + m)), CR.add_comm (CR.neg (geomSum t n)) (CR.pow t (n + m)),
          ← CR.add_assoc]
      rfl
  rw [CR.right_distrib, CR.one_mul, hshift n]
  simp only [CR.sub]
  have h2n : n + n = 2 * n := by omega
  rw [h2n, CR.add_comm (geomSum t (2 * n)) (CR.neg (geomSum t n)), ← CR.add_assoc,
      CR.add_neg, CR.zero_add]

/-- **Theorem 3.1 (Exact `Z[t]` & Universal `CR R` Arnold Coxeter Boundary-Singularity Foldings):**
    All 8 Arnold foldings divide identically over `Z[t]` and ANY `CR R`:
    1. `E_6 -> F_4` by `Phi_3 = 1 + t + t^2`;
    2. `D_4 -> G_2` by `Phi_2^2 = (1 + t)^2`;
    3. Universal `D_{n+1} -> B_n` for ALL `n`: `(1 + t)(1 + t^n) = 1 + t + t^n + t^{n+1}`
       (specifically `D_4 -> B_3`, `D_5 -> B_4`, `D_6 -> B_5`);
    4. Universal `A_{2n-1} -> C_n` for ALL `n`: `(1 + t^n) * sum_{j<n} t^j = sum_{j<2n} t^j`
       (specifically `A_3 -> C_2`, `A_5 -> C_3`, `A_7 -> C_4`). -/
theorem arnold_eight_coxeter_boundary_foldings {R : Type} [CR R] (t : R) (n : Nat) :
    -- Exact Z[t] polynomial equalities for all 8 foldings:
    upolyMul [1, 0, -1, 0, 1] [1, 1, 1] = [1, 1, 0, -1, 0, 1, 1] ∧
    upolyMul [1, -1, 1] [1, 2, 1] = [1, 1, 0, 1, 1] ∧
    upolyMul [1, 0, 0, 1] [1, 1] = [1, 1, 0, 1, 1] ∧
    upolyMul [1, 0, 0, 0, 1] [1, 1] = [1, 1, 0, 0, 1, 1] ∧
    upolyMul [1, 0, 0, 0, 0, 1] [1, 1] = [1, 1, 0, 0, 0, 1, 1] ∧
    upolyMul [1, 0, 1] [1, 1] = [1, 1, 1, 1] ∧
    upolyMul [1, 0, 0, 1] [1, 1, 1] = [1, 1, 1, 1, 1, 1] ∧
    upolyMul [1, 0, 0, 0, 1] [1, 1, 1, 1] = [1, 1, 1, 1, 1, 1, 1, 1] ∧
    -- Universal CR R evaluations for E_6->F_4, D_4->G_2, ALL D_{n+1}->B_n, ALL A_{2n-1}->C_n:
    upolyEval t [1, 1, 0, -1, 0, 1, 1] = CR.mul (upolyEval t [1, 0, -1, 0, 1]) (upolyEval t [1, 1, 1]) ∧
    upolyEval t [1, 1, 0, 1, 1] = CR.mul (upolyEval t [1, -1, 1]) (upolyEval t [1, 2, 1]) ∧
    CR.mul (CR.add CR.one t) (CR.add CR.one (CR.pow t n))
      = CR.add (CR.add CR.one t) (CR.add (CR.pow t n) (CR.pow t (n + 1))) ∧
    CR.mul (CR.add CR.one (CR.pow t n)) (geomSum t n) = geomSum t (2 * n) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, geomSum_mul_one_add_pow t n⟩
  · rw [← upolyEval_mul]; rfl
  · rw [← upolyEval_mul]; rfl
  · rw [CR.left_distrib, CR.right_distrib, CR.right_distrib, CR.one_mul, CR.mul_one, CR.pow]
    rw [CR.one_mul]

-- Direct Integer Coxeter Monodromy Matrices M = s_0 ... s_{r-1} from Cartan Matrices
def matEyeInt (r : Nat) : List (List Int) :=
  (List.range r).map fun i => (List.range r).map fun j => if i == j then 1 else 0

def matZeroInt (r : Nat) : List (List Int) :=
  List.replicate r (List.replicate r 0)

def matAddInt (A B : List (List Int)) : List (List Int) :=
  (A.zip B).map fun (ra, rb) => (ra.zip rb).map fun (x, y) => x + y

def matScaleInt (c : Int) (A : List (List Int)) : List (List Int) :=
  A.map fun row => row.map (c * ·)

def listHeadD (xs : List Int) : Int := match xs with | x :: _ => x | [] => 0
def listTailD (xs : List Int) : List Int := match xs with | _ :: rest => rest | [] => []

def transposeAux : Nat → List (List Int) → List (List Int)
  | 0, _ => []
  | k + 1, M => (M.map listHeadD) :: transposeAux k (M.map listTailD)

def transposeInt (M : List (List Int)) : List (List Int) :=
  match M with
  | [] => []
  | r0 :: _ => transposeAux r0.length M

def dotListInt : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotListInt xs ys
  | _, _ => 0

def matMulInt (A B : List (List Int)) : List (List Int) :=
  let BT := transposeInt B
  A.map fun rowA => BT.map fun colB => dotListInt rowA colB

def matPowInt (r : Nat) (M : List (List Int)) : Nat → List (List Int)
  | 0 => matEyeInt r
  | k + 1 => matMulInt (matPowInt r M k) M

private theorem dotListInt_scale_left (c : Int) : ∀ xs ys : List Int,
    dotListInt (xs.map (c * ·)) ys = c * dotListInt xs ys
  | [], _ => by simp [dotListInt]
  | _ :: _, [] => by simp [dotListInt]
  | x :: xs, y :: ys => by
    simp only [List.map_cons, dotListInt, dotListInt_scale_left c xs ys, Int.mul_assoc, Int.mul_add]

private theorem matMulInt_scale_left (c : Int) (A B : List (List Int)) :
    matMulInt (matScaleInt c A) B = matScaleInt c (matMulInt A B) := by
  simp only [matMulInt, matScaleInt, List.map_map]
  congr 1; funext rowA; simp only [Function.comp_def, List.map_map]
  congr 1; funext colB; exact dotListInt_scale_left c rowA colB

private theorem matPowInt_shift_neg_eye (r : Nat) (M : List (List Int)) (h : Nat)
    (hh : matPowInt r M h = matScaleInt (-1) (matEyeInt r)) :
    ∀ k : Nat, matPowInt r M (h + k) = matScaleInt (-1) (matPowInt r M k) := by
  intro k
  induction k with
  | zero => exact hh
  | succ m ih =>
    rw [Nat.add_succ, matPowInt, ih, matMulInt_scale_left, matPowInt]

-- Horner evaluation: sum_{k=0}^d c_k M^k in d linear multiplies!
def matPolyEvalInt (r : Nat) (M : List (List Int)) (coeffs : List Int) : List (List Int) :=
  coeffs.foldr (fun c acc =>
    matAddInt (matScaleInt c (matEyeInt r)) (matMulInt acc M)) (matZeroInt r)

def coxeterFromCartan (C : List (List Int)) : List (List Int) :=
  let r := C.length
  (List.range r).foldl (fun M idx =>
    let S := (List.range r).map fun i => (List.range r).map fun j =>
      let c := (C[idx]?.getD [])[j]?.getD 0
      (if i == j then 1 else 0) - (if i == idx then c else 0)
    matMulInt M S) (matEyeInt r)

def cartanG2 : List (List Int) := [[2, -1], [-3, 2]]
def cartanF4 : List (List Int) := [[2, -1, 0, 0], [-1, 2, -2, 0], [0, -1, 2, -1], [0, 0, -1, 2]]
def cartanD4 : List (List Int) :=
  [[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]]
def cartanB5 : List (List Int) :=
  [[2, -1, 0, 0, 0], [-1, 2, -1, 0, 0], [0, -1, 2, -1, 0], [0, 0, -1, 2, -1], [0, 0, 0, -2, 2]]
def cartanD6 : List (List Int) :=
  [[2, -1, 0, 0, 0, 0], [-1, 2, -1, 0, 0, 0], [0, -1, 2, -1, 0, 0],
   [0, 0, -1, 2, -1, -1], [0, 0, 0, -1, 2, 0], [0, 0, 0, -1, 0, 2]]
def cartanE6 : List (List Int) :=
  [[2, -1, 0, 0, 0, 0], [-1, 2, -1, 0, 0, 0], [0, -1, 2, -1, 0, -1],
   [0, 0, -1, 2, -1, 0], [0, 0, 0, -1, 2, 0], [0, 0, -1, 0, 0, 2]]
def cartanE8 : List (List Int) :=
  [[2, -1, 0, 0, 0, 0, 0, 0], [-1, 2, -1, 0, 0, 0, 0, 0], [0, -1, 2, -1, 0, 0, 0, -1],
   [0, 0, -1, 2, -1, 0, 0, 0], [0, 0, 0, -1, 2, -1, 0, 0], [0, 0, 0, 0, -1, 2, -1, 0],
   [0, 0, 0, 0, 0, -1, 2, 0], [0, 0, -1, 0, 0, 0, 0, 2]]

/-- **Theorem 3.2 (Exact Coxeter Monodromy Orders `h` & Cayley-Hamilton Annihilation):**
    Directly from the Cartan matrices of `G_2, D_4, B_5, D_6, F_4, E_6, E_8`, verifies
    exact Coxeter orders `h = 6, 6, 10, 10, 12, 12, 30` (with proper-divisor non-identity)
    and exact Cayley-Hamilton annihilation `chi_M(M) = 0`. -/
theorem coxeter_monodromy_exact_orders_and_cayley_hamilton :
    let mG2 := coxeterFromCartan cartanG2
    let mD4 := coxeterFromCartan cartanD4
    let mB5 := coxeterFromCartan cartanB5
    let mD6 := coxeterFromCartan cartanD6
    let mF4 := coxeterFromCartan cartanF4
    let mE6 := coxeterFromCartan cartanE6
    let mE8 := coxeterFromCartan cartanE8
    (matPowInt 2 mG2 6 = matEyeInt 2 ∧ matPowInt 2 mG2 3 ≠ matEyeInt 2 ∧ matPowInt 2 mG2 2 ≠ matEyeInt 2) ∧
    (matPowInt 4 mD4 6 = matEyeInt 4 ∧ matPowInt 4 mD4 3 ≠ matEyeInt 4 ∧ matPowInt 4 mD4 2 ≠ matEyeInt 4) ∧
    (matPowInt 5 mB5 10 = matEyeInt 5 ∧ matPowInt 5 mB5 5 ≠ matEyeInt 5 ∧ matPowInt 5 mB5 2 ≠ matEyeInt 5) ∧
    (matPowInt 6 mD6 10 = matEyeInt 6 ∧ matPowInt 6 mD6 5 ≠ matEyeInt 6 ∧ matPowInt 6 mD6 2 ≠ matEyeInt 6) ∧
    (matPowInt 4 mF4 12 = matEyeInt 4 ∧ matPowInt 4 mF4 6 ≠ matEyeInt 4 ∧ matPowInt 4 mF4 4 ≠ matEyeInt 4) ∧
    (matPowInt 6 mE6 12 = matEyeInt 6 ∧ matPowInt 6 mE6 6 ≠ matEyeInt 6 ∧ matPowInt 6 mE6 4 ≠ matEyeInt 6) ∧
    (matPowInt 8 mE8 30 = matEyeInt 8 ∧ matPowInt 8 mE8 15 ≠ matEyeInt 8 ∧
     matPowInt 8 mE8 10 ≠ matEyeInt 8 ∧ matPowInt 8 mE8 6 ≠ matEyeInt 8) ∧
    matPolyEvalInt 2 mG2 [1, -1, 1] = matZeroInt 2 ∧
    matPolyEvalInt 4 mD4 [1, 1, 0, 1, 1] = matZeroInt 4 ∧
    matPolyEvalInt 5 mB5 [1, 0, 0, 0, 0, 1] = matZeroInt 5 ∧
    matPolyEvalInt 6 mD6 [1, 1, 0, 0, 0, 1, 1] = matZeroInt 6 ∧
    matPolyEvalInt 4 mF4 [1, 0, -1, 0, 1] = matZeroInt 4 ∧
    matPolyEvalInt 6 mE6 [1, 1, 0, -1, 0, 1, 1] = matZeroInt 6 ∧
    matPolyEvalInt 8 mE8 [1, 1, 0, -1, -1, -1, 0, 1, 1] = matZeroInt 8 := by
  dsimp only
  -- Pre-bind E6 and E8 monodromy matrices and checkpoint powers so every `decide` does <= 8 multiplies!
  let M_E6 : List (List Int) :=
    [[0, 0, 1, 0, -1, -1], [1, 0, 1, 0, -1, -1], [0, 1, 1, 0, -1, -1],
     [0, 0, 1, 0, -1, 0], [0, 0, 0, 1, -1, 0], [0, 0, 1, 0, 0, -1]]
  let M_E6_6 : List (List Int) :=
    [[0, 0, -1, 1, 0, 0], [0, 0, -1, 0, 1, 0], [0, 0, -1, 0, 0, 0],
     [1, 0, -1, 0, 0, 0], [0, 1, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1]]
  let M_E8 : List (List Int) :=
    [[0, 0, 1, 0, 0, 0, -1, -1], [1, 0, 1, 0, 0, 0, -1, -1], [0, 1, 1, 0, 0, 0, -1, -1],
     [0, 0, 1, 0, 0, 0, -1, 0], [0, 0, 0, 1, 0, 0, -1, 0], [0, 0, 0, 0, 1, 0, -1, 0],
     [0, 0, 0, 0, 0, 1, -1, 0], [0, 0, 1, 0, 0, 0, 0, -1]]
  let M_E8_5 : List (List Int) :=
    [[1, 1, 0, 0, 0, -1, 0, -1], [1, 2, 1, -1, 0, -1, -1, -2], [2, 2, 2, -1, -1, -1, -1, -3],
     [1, 2, 1, 0, -1, -1, -1, -2], [1, 1, 1, 0, 0, -1, -1, -2], [1, 1, 0, 0, 0, 0, -1, -1],
     [0, 1, 0, 0, 0, 0, 0, -1], [1, 1, 1, -1, 0, -1, 0, -1]]
  let M_E8_10 : List (List Int) :=
    [[0, 1, 0, 0, 0, -1, 0, -1], [1, 1, 1, -1, 0, -1, -1, -2], [2, 2, 1, -1, -1, -1, -1, -3],
     [1, 2, 1, -1, -1, -1, -1, -2], [1, 1, 1, 0, -1, -1, -1, -2], [1, 1, 0, 0, 0, -1, -1, -1],
     [0, 1, 0, 0, 0, 0, -1, -1], [1, 1, 1, -1, 0, -1, 0, -2]]
  have hmE6 : coxeterFromCartan cartanE6 = M_E6 := by decide
  have hmE8 : coxeterFromCartan cartanE8 = M_E8 := by decide
  have hE6_6 : matPowInt 6 M_E6 6 = M_E6_6 := by decide
  have hE8_5 : matPowInt 8 M_E8 5 = M_E8_5 := by decide
  have hE8_10 : matPowInt 8 M_E8 10 = M_E8_10 := by
    change matMulInt (matMulInt (matMulInt (matMulInt (matMulInt (matPowInt 8 M_E8 5) M_E8) M_E8) M_E8) M_E8) M_E8 = M_E8_10
    rw [hE8_5]; decide
  have hE8_15 : matPowInt 8 M_E8 15 = matScaleInt (-1) (matEyeInt 8) := by
    change matMulInt (matMulInt (matMulInt (matMulInt (matMulInt (matPowInt 8 M_E8 10) M_E8) M_E8) M_E8) M_E8) M_E8 = _
    rw [hE8_10]; decide
  have hG2_3 : matPowInt 2 (coxeterFromCartan cartanG2) 3 = matScaleInt (-1) (matEyeInt 2) := by decide
  have hD4_3 : matPowInt 4 (coxeterFromCartan cartanD4) 3 = matScaleInt (-1) (matEyeInt 4) := by decide
  have hB5_5 : matPowInt 5 (coxeterFromCartan cartanB5) 5 = matScaleInt (-1) (matEyeInt 5) := by decide
  have hD6_5 : matPowInt 6 (coxeterFromCartan cartanD6) 5 = matScaleInt (-1) (matEyeInt 6) := by decide
  have hF4_6 : matPowInt 4 (coxeterFromCartan cartanF4) 6 = matScaleInt (-1) (matEyeInt 4) := by decide
  refine ⟨⟨?_, by rw [hG2_3]; decide, by decide⟩,
          ⟨?_, by rw [hD4_3]; decide, by decide⟩,
          ⟨?_, by rw [hB5_5]; decide, by decide⟩,
          ⟨?_, by rw [hD6_5]; decide, by decide⟩,
          ⟨?_, by rw [hF4_6]; decide, by decide⟩,
          ⟨?_, by rw [hmE6, hE6_6]; decide, by rw [hmE6]; decide⟩,
          ⟨?_, by rw [hmE8, hE8_15]; decide, by rw [hmE8, hE8_10]; decide, ?_⟩,
          by decide, by decide, by decide, by decide, by decide,
          by rw [hmE6]; decide, by rw [hmE8]; decide⟩
  · rw [show (6 : Nat) = 3 + 3 from rfl, matPowInt_shift_neg_eye 2 _ 3 hG2_3 3, hG2_3]; decide
  · rw [show (6 : Nat) = 3 + 3 from rfl, matPowInt_shift_neg_eye 4 _ 3 hD4_3 3, hD4_3]; decide
  · rw [show (10 : Nat) = 5 + 5 from rfl, matPowInt_shift_neg_eye 5 _ 5 hB5_5 5, hB5_5]; decide
  · rw [show (10 : Nat) = 5 + 5 from rfl, matPowInt_shift_neg_eye 6 _ 5 hD6_5 5, hD6_5]; decide
  · rw [show (12 : Nat) = 6 + 6 from rfl, matPowInt_shift_neg_eye 4 _ 6 hF4_6 6, hF4_6]; decide
  · rw [hmE6]
    change matMulInt (matMulInt (matMulInt (matMulInt (matMulInt (matMulInt (matPowInt 6 M_E6 6) M_E6) M_E6) M_E6) M_E6) M_E6) M_E6 = _
    rw [hE6_6]; decide
  · rw [hmE8, show (30 : Nat) = 15 + 15 from rfl, matPowInt_shift_neg_eye 8 M_E8 15 hE8_15 15, hE8_15]; decide
  · rw [hmE8]; change matMulInt (matPowInt 8 M_E8 5) M_E8 ≠ _; rw [hE8_5]; decide

-- Pure Bool 8-Tuple `Bits8` + Depth-8 Balanced Binary Reductions (ZERO Nat.xor / Nat.shiftRight!)
structure Bits8 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  deriving DecidableEq

def b2n (b : Bool) : Nat := if b then 1 else 0

def bits8Weight (x : Bits8) : Nat :=
  b2n x.b0 + b2n x.b1 + b2n x.b2 + b2n x.b3 + b2n x.b4 + b2n x.b5 + b2n x.b6 + b2n x.b7

def bits8Xor (x y : Bits8) : Bits8 :=
  ⟨xor x.b0 y.b0, xor x.b1 y.b1, xor x.b2 y.b2, xor x.b3 y.b3,
   xor x.b4 y.b4, xor x.b5 y.b5, xor x.b6 y.b6, xor x.b7 y.b7⟩

def bits8Dist (x y : Bits8) : Nat := bits8Weight (bits8Xor x y)

def bits8ToList (x : Bits8) : List Bool :=
  [x.b0, x.b1, x.b2, x.b3, x.b4, x.b5, x.b6, x.b7]

def sumBits8 (f : Bits8 → Nat) : Nat :=
  let s1 (b0 b1 b2 b3 b4 b5 b6 : Bool) := f ⟨b0,b1,b2,b3,b4,b5,b6,false⟩ + f ⟨b0,b1,b2,b3,b4,b5,b6,true⟩
  let s2 (b0 b1 b2 b3 b4 b5 : Bool) := s1 b0 b1 b2 b3 b4 b5 false + s1 b0 b1 b2 b3 b4 b5 true
  let s3 (b0 b1 b2 b3 b4 : Bool) := s2 b0 b1 b2 b3 b4 false + s2 b0 b1 b2 b3 b4 true
  let s4 (b0 b1 b2 b3 : Bool) := s3 b0 b1 b2 b3 false + s3 b0 b1 b2 b3 true
  let s5 (b0 b1 b2 : Bool) := s4 b0 b1 b2 false + s4 b0 b1 b2 true
  let s6 (b0 b1 : Bool) := s5 b0 b1 false + s5 b0 b1 true
  let s7 (b0 : Bool) := s6 b0 false + s6 b0 true
  s7 false + s7 true

def allBits8 (p : Bits8 → Bool) : Bool :=
  let s1 (b0 b1 b2 b3 b4 b5 b6 : Bool) := p ⟨b0,b1,b2,b3,b4,b5,b6,false⟩ && p ⟨b0,b1,b2,b3,b4,b5,b6,true⟩
  let s2 (b0 b1 b2 b3 b4 b5 : Bool) := s1 b0 b1 b2 b3 b4 b5 false && s1 b0 b1 b2 b3 b4 b5 true
  let s3 (b0 b1 b2 b3 b4 : Bool) := s2 b0 b1 b2 b3 b4 false && s2 b0 b1 b2 b3 b4 true
  let s4 (b0 b1 b2 b3 : Bool) := s3 b0 b1 b2 b3 false && s3 b0 b1 b2 b3 true
  let s5 (b0 b1 b2 : Bool) := s4 b0 b1 b2 false && s4 b0 b1 b2 true
  let s6 (b0 b1 : Bool) := s5 b0 b1 false && s5 b0 b1 true
  let s7 (b0 : Bool) := s6 b0 false && s6 b0 true
  s7 false && s7 true

-- Generators of H_8 = RM(1,3): g0=11110000, g1=11001100, g2=10101010, g3=11111111
def h8Word (m0 m1 m2 m3 : Bool) : Bits8 :=
  ⟨xor (xor (xor m0 m1) m2) m3,
   xor (xor m0 m1) m3,
   xor (xor m0 m2) m3,
   xor m0 m3,
   xor (xor m1 m2) m3,
   xor m1 m3,
   xor m2 m3,
   m3⟩

def H8Code : List Bits8 :=
  [false, true].flatMap fun m0 =>
  [false, true].flatMap fun m1 =>
  [false, true].flatMap fun m2 =>
  [false, true].map fun m3 => h8Word m0 m1 m2 m3

def minDistAux (x : Bits8) : List Bits8 → Nat
  | [] => 8
  | c :: rest => Nat.min (bits8Dist x c) (minDistAux x rest)

def distToH8 (x : Bits8) : Nat := minDistAux x H8Code

/-- **Theorem 3.3 (Extended Hamming `[8,4,4]` Code `H_8` Weight Enumerator &
    Exact Covering-Radius Partition `256 = 16 + 112 + 128`):** -/
theorem h8_hamming_code_and_covering_radius_256 :
    let d0 := sumBits8 (fun x => if distToH8 x == 0 then 1 else 0)
    let d1 := sumBits8 (fun x => if distToH8 x == 1 then 1 else 0)
    let d2 := sumBits8 (fun x => if distToH8 x == 2 then 1 else 0)
    H8Code.length = 16 ∧
    (H8Code.all fun u => H8Code.all fun v =>
      let w := bits8Dist u v; w == 0 || w == 4 || w == 8) = true ∧
    (H8Code.filter fun c => bits8Weight c == 0).length = 1 ∧
    (H8Code.filter fun c => bits8Weight c == 4).length = 14 ∧
    (H8Code.filter fun c => bits8Weight c == 8).length = 1 ∧
    d0 = 16 ∧ d1 = 128 ∧ d2 = 112 ∧ d0 + d1 + d2 = 256 ∧ d1 + d2 = 240 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide⟩

def f2QuadE8 (x : Bits8) : Bool :=
  xor (xor (xor (xor x.b0 x.b1) (xor x.b2 x.b3)) (xor (xor x.b4 x.b5) (xor x.b6 x.b7)))
      (xor (xor (xor (x.b0 && x.b1) (x.b1 && x.b2)) (xor (x.b2 && x.b3) (x.b3 && x.b4)))
           (xor (xor (x.b4 && x.b5) (x.b5 && x.b6)) (x.b2 && x.b7)))

def sumBits6 (f : Bool → Bool → Bool → Bool → Bool → Bool → Nat) : Nat :=
  let s1 (b0 b1 b2 b3 b4 : Bool) := f b0 b1 b2 b3 b4 false + f b0 b1 b2 b3 b4 true
  let s2 (b0 b1 b2 b3 : Bool) := s1 b0 b1 b2 b3 false + s1 b0 b1 b2 b3 true
  let s3 (b0 b1 b2 : Bool) := s2 b0 b1 b2 false + s2 b0 b1 b2 true
  let s4 (b0 b1 : Bool) := s3 b0 b1 false + s3 b0 b1 true
  let s5 (b0 : Bool) := s4 b0 false + s4 b0 true
  s5 false + s5 true

def f2QuadD6 (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  xor (xor (xor b0 b1) (xor (xor b2 b3) (xor b4 b5)))
      (xor (xor (b0 && b1) (b1 && b2)) (xor (b2 && b3) (xor (b3 && b4) (b3 && b5))))

def f2QuadZeros8 : Nat := sumBits8 (fun x => if !f2QuadE8 x then 1 else 0)
def f2QuadZeros6 : Nat := sumBits6 (fun b0 b1 b2 b3 b4 b5 => if !f2QuadD6 b0 b1 b2 b3 b4 b5 then 1 else 0)

def cartanOffDiagMatches (C : List (List Int)) (edges : List (Nat × Nat)) : Bool :=
  let r := C.length
  (List.range r).all fun i => (List.range r).all fun j =>
    let odd := (((C[i]?.getD [])[j]?.getD 0) % 2 != 0)
    let inE := edges.contains (i, j) || edges.contains (j, i)
    odd == inE

/-- **Theorem 3.4 (Honest Separation of `q_{E_8}` (`136` Zeros) & `q_{D_6}` (`32` Zeros)
    from the `H_8` Covering-Radius Partition `16 + 112 + 128`):** -/
theorem e8_and_d6_f2_quadratic_forms_distinct_from_h8 :
    cartanOffDiagMatches cartanE8 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)] = true ∧
    cartanOffDiagMatches cartanD6 [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5)] = true ∧
    f2QuadZeros8 = 136 ∧
    (256 - f2QuadZeros8 = 120) ∧
    (f2QuadZeros8 ≠ 16 + 112) ∧
    f2QuadZeros6 = 32 ∧
    detIntQ cartanE8 = 1 ∧
    detIntQ cartanD6 = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- Universal 8x8 Sylvester Walsh-Hadamard Orthogonality via 3-Stage Kronecker Factorization
structure Vec8 (R : Type) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  x4 : R
  x5 : R
  x6 : R
  x7 : R
  deriving DecidableEq

def w2Pair {R : Type} [CR R] (a b : R) : R × R := (CR.add a b, CR.sub a b)

def w4Quad {R : Type} [CR R] (a b c d : R) : R × R × R × R :=
  let (p0, p1) := w2Pair a b
  let (p2, p3) := w2Pair c d
  (CR.add p0 p2, CR.add p1 p3, CR.sub p0 p2, CR.sub p1 p3)

/-- Exact `8x8` Sylvester Walsh-Hadamard transform `W_8 = H_2 ⊗ H_2 ⊗ H_2` over ANY `CR R`. -/
def W8Mul {R : Type} [CR R] (v : Vec8 R) : Vec8 R :=
  let (a0, a1, a2, a3) := w4Quad v.x0 v.x1 v.x2 v.x3
  let (b0, b1, b2, b3) := w4Quad v.x4 v.x5 v.x6 v.x7
  ⟨CR.add a0 b0, CR.add a1 b1, CR.add a2 b2, CR.add a3 b3,
   CR.sub a0 b0, CR.sub a1 b1, CR.sub a2 b2, CR.sub a3 b3⟩

def dot8 {R : Type} [CR R] (u v : Vec8 R) : R :=
  CR.add
    (CR.add (CR.add (CR.mul u.x0 v.x0) (CR.mul u.x1 v.x1))
            (CR.add (CR.mul u.x2 v.x2) (CR.mul u.x3 v.x3)))
    (CR.add (CR.add (CR.mul u.x4 v.x4) (CR.mul u.x5 v.x5))
            (CR.add (CR.mul u.x6 v.x6) (CR.mul u.x7 v.x7)))

def vec8Scale {R : Type} [CR R] (c : R) (v : Vec8 R) : Vec8 R :=
  ⟨CR.mul c v.x0, CR.mul c v.x1, CR.mul c v.x2, CR.mul c v.x3,
   CR.mul c v.x4, CR.mul c v.x5, CR.mul c v.x6, CR.mul c v.x7⟩

private theorem w2_inv {R : Type} [CR R] (a b : R) :
    CR.add (CR.add a b) (CR.sub a b) = CR.mul (CR.ofInt 2) a ∧
    CR.sub (CR.add a b) (CR.sub a b) = CR.mul (CR.ofInt 2) b := by
  let env : Nat → R := fun i => if i == 0 then a else b
  exact ⟨rexpr_eq_of_norm env (.add (.add (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
           (.mul (.const 2) (.var 0)) rfl,
         rexpr_eq_of_norm env (.sub (.add (.var 0) (.var 1)) (.sub (.var 0) (.var 1)))
           (.mul (.const 2) (.var 1)) rfl⟩

private theorem w2_dot {R : Type} [CR R] (a b c d : R) :
    CR.add (CR.mul (CR.add a b) (CR.add c d)) (CR.mul (CR.sub a b) (CR.sub c d))
      = CR.mul (CR.ofInt 2) (CR.add (CR.mul a c) (CR.mul b d)) := by
  let env : Nat → R := fun i => match i with | 0 => a | 1 => b | 2 => c | _ => d
  exact rexpr_eq_of_norm env
    (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
          (.mul (.sub (.var 0) (.var 1)) (.sub (.var 2) (.var 3))))
    (.mul (.const 2) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))) rfl

def ew4Expr (e0 e1 e2 e3 : RExpr) : RExpr × RExpr × RExpr × RExpr :=
  let p0 := RExpr.add e0 e1; let p1 := RExpr.sub e0 e1
  let p2 := RExpr.add e2 e3; let p3 := RExpr.sub e2 e3
  (.add p0 p2, .add p1 p3, .sub p0 p2, .sub p1 p3)

private theorem w4_inv {R : Type} [CR R] (a b c d : R) :
    w4Quad (w4Quad a b c d).1 (w4Quad a b c d).2.1 (w4Quad a b c d).2.2.1 (w4Quad a b c d).2.2.2 =
      (CR.mul (CR.ofInt 4) a, CR.mul (CR.ofInt 4) b, CR.mul (CR.ofInt 4) c, CR.mul (CR.ofInt 4) d) := by
  let env : Nat → R := fun i => match i with | 0 => a | 1 => b | 2 => c | _ => d
  let q := ew4Expr (.var 0) (.var 1) (.var 2) (.var 3)
  let z := ew4Expr q.1 q.2.1 q.2.2.1 q.2.2.2
  have h0 := rexpr_eq_of_norm env z.1 (.mul (.const 4) (.var 0)) (by decide)
  have h1 := rexpr_eq_of_norm env z.2.1 (.mul (.const 4) (.var 1)) (by decide)
  have h2 := rexpr_eq_of_norm env z.2.2.1 (.mul (.const 4) (.var 2)) (by decide)
  have h3 := rexpr_eq_of_norm env z.2.2.2 (.mul (.const 4) (.var 3)) (by decide)
  simp only [z, q, ew4Expr, evalRExpr, env] at h0 h1 h2 h3
  simp only [w4Quad, w2Pair]
  rw [h0, h1, h2, h3]

private theorem w4_dot {R : Type} [CR R] (a0 a1 a2 a3 b0 b1 b2 b3 : R) :
    let (x0, x1, x2, x3) := w4Quad a0 a1 a2 a3
    let (y0, y1, y2, y3) := w4Quad b0 b1 b2 b3
    CR.add (CR.add (CR.mul x0 y0) (CR.mul x1 y1)) (CR.add (CR.mul x2 y2) (CR.mul x3 y3))
      = CR.mul (CR.ofInt 4)
          (CR.add (CR.add (CR.mul a0 b0) (CR.mul a1 b1)) (CR.add (CR.mul a2 b2) (CR.mul a3 b3))) := by
  simp only [w4Quad, w2Pair]
  have h02 := w2_dot (CR.add a0 a1) (CR.add a2 a3) (CR.add b0 b1) (CR.add b2 b3)
  have h13 := w2_dot (CR.sub a0 a1) (CR.sub a2 a3) (CR.sub b0 b1) (CR.sub b2 b3)
  have hp0 := w2_dot a0 a1 b0 b1
  have hp1 := w2_dot a2 a3 b2 b3
  have rearr : ∀ p q r s : R,
      CR.add (CR.add p q) (CR.add r s) = CR.add (CR.add p r) (CR.add q s) := by
    intro p q r s
    rw [CR.add_assoc p q, ← CR.add_assoc q r, CR.add_comm q r, CR.add_assoc r q, ← CR.add_assoc p r]
  rw [rearr, h02, h13, ← CR.left_distrib, rearr, hp0, hp1, ← CR.left_distrib, ← CR.mul_assoc, ← CR.ofInt_mul]
  rfl

/-- **Theorem 3.5 (Universal `CR R` `8x8` Sylvester Walsh-Hadamard Involution `W_8^2 = 8 I`
    & Exact Inner-Product Scaling `dot(W_8 u, W_8 v) = 8 * dot(u, v)`):** -/
theorem walsh_hadamard_W8_orthogonality_universal_ring {R : Type} [CR R] (u v : Vec8 R) :
    W8Mul (W8Mul v) = vec8Scale (CR.ofInt 8) v ∧
    dot8 (W8Mul u) (W8Mul v) = CR.mul (CR.ofInt 8) (dot8 u v) := by
  constructor
  · -- Prove W_8(W_8 v) = 8 v via w4_inv + w2_inv!
    simp only [W8Mul, vec8Scale]
    have h4L := w4_inv v.x0 v.x1 v.x2 v.x3
    have h4R := w4_inv v.x4 v.x5 v.x6 v.x7
    -- Let (a0..a3) = w4Quad v0..v3, (b0..b3) = w4Quad v4..v7.
    -- By linearity of w4Quad: w4Quad (a+b) = w4Quad a + w4Quad b = 4vL + 4vR,
    -- w4Quad (a-b) = w4Quad a - w4Quad b = 4vL - 4vR!
    have hw4_lin : ∀ p0 p1 p2 p3 q0 q1 q2 q3 : R,
        w4Quad (CR.add p0 q0) (CR.add p1 q1) (CR.add p2 q2) (CR.add p3 q3)
          = (CR.add (w4Quad p0 p1 p2 p3).1 (w4Quad q0 q1 q2 q3).1,
             CR.add (w4Quad p0 p1 p2 p3).2.1 (w4Quad q0 q1 q2 q3).2.1,
             CR.add (w4Quad p0 p1 p2 p3).2.2.1 (w4Quad q0 q1 q2 q3).2.2.1,
             CR.add (w4Quad p0 p1 p2 p3).2.2.2 (w4Quad q0 q1 q2 q3).2.2.2) ∧
        w4Quad (CR.sub p0 q0) (CR.sub p1 q1) (CR.sub p2 q2) (CR.sub p3 q3)
          = (CR.sub (w4Quad p0 p1 p2 p3).1 (w4Quad q0 q1 q2 q3).1,
             CR.sub (w4Quad p0 p1 p2 p3).2.1 (w4Quad q0 q1 q2 q3).2.1,
             CR.sub (w4Quad p0 p1 p2 p3).2.2.1 (w4Quad q0 q1 q2 q3).2.2.1,
             CR.sub (w4Quad p0 p1 p2 p3).2.2.2 (w4Quad q0 q1 q2 q3).2.2.2) := by
      intro p0 p1 p2 p3 q0 q1 q2 q3
      let env : Nat → R := fun i =>
        match i with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => q0 | 5 => q1 | 6 => q2 | _ => q3
      let ex := ew4Expr (.var 0) (.var 1) (.var 2) (.var 3)
      let ey := ew4Expr (.var 4) (.var 5) (.var 6) (.var 7)
      let ea := ew4Expr (.add (.var 0) (.var 4)) (.add (.var 1) (.var 5))
                        (.add (.var 2) (.var 6)) (.add (.var 3) (.var 7))
      let es := ew4Expr (.sub (.var 0) (.var 4)) (.sub (.var 1) (.var 5))
                        (.sub (.var 2) (.var 6)) (.sub (.var 3) (.var 7))
      have ha0 := rexpr_eq_of_norm env ea.1 (.add ex.1 ey.1) (by decide)
      have ha1 := rexpr_eq_of_norm env ea.2.1 (.add ex.2.1 ey.2.1) (by decide)
      have ha2 := rexpr_eq_of_norm env ea.2.2.1 (.add ex.2.2.1 ey.2.2.1) (by decide)
      have ha3 := rexpr_eq_of_norm env ea.2.2.2 (.add ex.2.2.2 ey.2.2.2) (by decide)
      have hs0 := rexpr_eq_of_norm env es.1 (.sub ex.1 ey.1) (by decide)
      have hs1 := rexpr_eq_of_norm env es.2.1 (.sub ex.2.1 ey.2.1) (by decide)
      have hs2 := rexpr_eq_of_norm env es.2.2.1 (.sub ex.2.2.1 ey.2.2.1) (by decide)
      have hs3 := rexpr_eq_of_norm env es.2.2.2 (.sub ex.2.2.2 ey.2.2.2) (by decide)
      simp only [ex, ey, ea, es, ew4Expr, evalRExpr, env] at ha0 ha1 ha2 ha3 hs0 hs1 hs2 hs3
      simp only [w4Quad, w2Pair]
      exact ⟨by rw [ha0, ha1, ha2, ha3], by rw [hs0, hs1, hs2, hs3]⟩
    rcases hw4_lin (w4Quad v.x0 v.x1 v.x2 v.x3).1 (w4Quad v.x0 v.x1 v.x2 v.x3).2.1
      (w4Quad v.x0 v.x1 v.x2 v.x3).2.2.1 (w4Quad v.x0 v.x1 v.x2 v.x3).2.2.2
      (w4Quad v.x4 v.x5 v.x6 v.x7).1 (w4Quad v.x4 v.x5 v.x6 v.x7).2.1
      (w4Quad v.x4 v.x5 v.x6 v.x7).2.2.1 (w4Quad v.x4 v.x5 v.x6 v.x7).2.2.2 with ⟨hadd, hsub⟩
    rw [hadd, hsub, h4L, h4R]
    have h24 : ∀ x y : R,
        CR.add (CR.add (CR.mul (CR.ofInt 4) x) (CR.mul (CR.ofInt 4) y))
               (CR.sub (CR.mul (CR.ofInt 4) x) (CR.mul (CR.ofInt 4) y)) = CR.mul (CR.ofInt 8) x ∧
        CR.sub (CR.add (CR.mul (CR.ofInt 4) x) (CR.mul (CR.ofInt 4) y))
               (CR.sub (CR.mul (CR.ofInt 4) x) (CR.mul (CR.ofInt 4) y)) = CR.mul (CR.ofInt 8) y := by
      intro x y
      rcases w2_inv (CR.mul (CR.ofInt 4) x) (CR.mul (CR.ofInt 4) y) with ⟨hl, hr⟩
      rw [← CR.mul_assoc, ← CR.ofInt_mul] at hl hr
      exact ⟨hl, hr⟩
    have c04 := h24 v.x0 v.x4; have c15 := h24 v.x1 v.x5
    have c26 := h24 v.x2 v.x6; have c37 := h24 v.x3 v.x7
    simp only [c04.1, c15.1, c26.1, c37.1, c04.2, c15.2, c26.2, c37.2]
  · -- Prove dot8 (W8Mul u) (W8Mul v) = 8 * dot8 u v via w2_dot + w4_dot!
    simp only [W8Mul, dot8]
    have rearr : ∀ p q r s : R,
        CR.add (CR.add p q) (CR.add r s) = CR.add (CR.add p r) (CR.add q s) := by
      intro p q r s
      rw [CR.add_assoc p q, ← CR.add_assoc q r, CR.add_comm q r, CR.add_assoc r q, ← CR.add_assoc p r]
    let au := w4Quad u.x0 u.x1 u.x2 u.x3
    let bu := w4Quad u.x4 u.x5 u.x6 u.x7
    let av := w4Quad v.x0 v.x1 v.x2 v.x3
    let bv := w4Quad v.x4 v.x5 v.x6 v.x7
    -- Pair each (a_i + b_i)(a'_i + b'_i) + (a_i - b_i)(a'_i - b'_i) = 2(a_i a'_i + b_i b'_i)!
    rw [rearr, rearr (CR.mul (CR.add au.1 bu.1) (CR.add av.1 bv.1)),
        rearr (CR.mul (CR.add au.2.2.1 bu.2.2.1) (CR.add av.2.2.1 bv.2.2.1))]
    rw [w2_dot au.1 bu.1 av.1 bv.1, w2_dot au.2.1 bu.2.1 av.2.1 bv.2.1,
        w2_dot au.2.2.1 bu.2.2.1 av.2.2.1 bv.2.2.1, w2_dot au.2.2.2 bu.2.2.2 av.2.2.2 bv.2.2.2]
    rw [← CR.left_distrib, ← CR.left_distrib, ← CR.left_distrib]
    rw [rearr (CR.mul au.1 av.1), rearr (CR.mul au.2.2.1 av.2.2.1),
        rearr (CR.add (CR.mul au.1 av.1) (CR.mul au.2.1 av.2.1))]
    have hdL := w4_dot u.x0 u.x1 u.x2 u.x3 v.x0 v.x1 v.x2 v.x3
    have hdR := w4_dot u.x4 u.x5 u.x6 u.x7 v.x4 v.x5 v.x6 v.x7
    dsimp only at hdL hdR
    change CR.mul (CR.ofInt 2) (CR.add
      (CR.add (CR.add (CR.mul au.1 av.1) (CR.mul au.2.1 av.2.1))
              (CR.add (CR.mul au.2.2.1 av.2.2.1) (CR.mul au.2.2.2 av.2.2.2)))
      (CR.add (CR.add (CR.mul bu.1 bv.1) (CR.mul bu.2.1 bv.2.1))
              (CR.add (CR.mul bu.2.2.1 bv.2.2.1) (CR.mul bu.2.2.2 bv.2.2.2)))) = _
    rw [hdL, hdR, ← CR.left_distrib, ← CR.mul_assoc, ← CR.ofInt_mul]
    rfl

-- Exact 240-Root Families for E_8 = D_8^+ (scaled by 2, norm^2=8) and Construction-A Lambda(H_8) (norm^2=4)
def vec8FromList (xs : List Int) : Vec8 Int :=
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6, x7] => ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def vec8ToList (v : Vec8 Int) : List Int :=
  [v.x0, v.x1, v.x2, v.x3, v.x4, v.x5, v.x6, v.x7]

def vec8Div (v : Vec8 Int) (d : Int) : Vec8 Int :=
  ⟨v.x0 / d, v.x1 / d, v.x2 / d, v.x3 / d, v.x4 / d, v.x5 / d, v.x6 / d, v.x7 / d⟩

def vec8Divisible (v : Vec8 Int) (d : Int) : Bool :=
  (vec8ToList v).all fun x => x % d == 0

def vec8Mod2Bits8 (v : Vec8 Int) : Bits8 :=
  ⟨v.x0 % 2 != 0, v.x1 % 2 != 0, v.x2 % 2 != 0, v.x3 % 2 != 0,
   v.x4 % 2 != 0, v.x5 % 2 != 0, v.x6 % 2 != 0, v.x7 % 2 != 0⟩

def vec8IsAxis (v : Vec8 Int) : Bool :=
  (vec8ToList v).any fun x => x == 2 || x == -2

def vec8IsWt4 (v : Vec8 Int) : Bool :=
  (vec8ToList v).all fun x => x == -1 || x == 0 || x == 1

def spinVecOfBits8 (x : Bits8) : Vec8 Int :=
  ⟨if x.b0 then -1 else 1, if x.b1 then -1 else 1,
   if x.b2 then -1 else 1, if x.b3 then -1 else 1,
   if x.b4 then -1 else 1, if x.b5 then -1 else 1,
   if x.b6 then -1 else 1, if x.b7 then -1 else 1⟩

def vec8AtPair (i j : Nat) (si sj : Int) : Vec8 Int :=
  ⟨if i == 0 then si else if j == 0 then sj else 0,
   if i == 1 then si else if j == 1 then sj else 0,
   if i == 2 then si else if j == 2 then sj else 0,
   if i == 3 then si else if j == 3 then sj else 0,
   if i == 4 then si else if j == 4 then sj else 0,
   if i == 5 then si else if j == 5 then sj else 0,
   if i == 6 then si else if j == 6 then sj else 0,
   if i == 7 then si else if j == 7 then sj else 0⟩

def vec8AtAxis (i : Nat) (s : Int) : Vec8 Int :=
  ⟨if i == 0 then s else 0, if i == 1 then s else 0,
   if i == 2 then s else 0, if i == 3 then s else 0,
   if i == 4 then s else 0, if i == 5 then s else 0,
   if i == 6 then s else 0, if i == 7 then s else 0⟩

def assignSigns : List Bool → List Bool → List Int
  | [], _ => []
  | false :: bs, ss => 0 :: assignSigns bs ss
  | true :: bs, s :: ss => (if s then -1 else 1) :: assignSigns bs ss
  | true :: bs, [] => 1 :: assignSigns bs []

def wt4Vec (c : Bits8) (s0 s1 s2 s3 : Bool) : Vec8 Int :=
  vec8FromList (assignSigns (bits8ToList c) [s0, s1, s2, s3])

def isD8PlusRoot (v : Vec8 Int) : Bool :=
  let xs := vec8ToList v
  let normOk := dot8 v v == 8
  let isD8 := (xs.all fun x => x == -2 || x == 0 || x == 2) &&
              (xs.filter fun x => x != 0).length == 2
  let isSpin := (xs.all fun x => x == -1 || x == 1) &&
                (xs.filter fun x => x == -1).length % 2 == 0
  normOk && (isD8 || isSpin)

def isLambdaH8Root (u : Vec8 Int) : Bool :=
  dot8 u u == 4 && H8Code.contains (vec8Mod2Bits8 u)

def mapF (v : Vec8 Int) : Vec8 Int := vec8Div (W8Mul v) 4
def mapG (u : Vec8 Int) : Vec8 Int := vec8Div (W8Mul u) 2

def allD8Roots (p : Vec8 Int → Bool) : Bool :=
  [0, 1, 2, 3, 4, 5, 6, 7].all fun i =>
    ([0, 1, 2, 3, 4, 5, 6, 7].filter (fun j => Nat.ble (i + 1) j)).all fun j =>
      [(-2 : Int), 2].all fun si =>
        [(-2 : Int), 2].all fun sj => p (vec8AtPair i j si sj)

def countD8Roots (p : Vec8 Int → Bool) : Nat :=
  ([0, 1, 2, 3, 4, 5, 6, 7].map fun i =>
    (([0, 1, 2, 3, 4, 5, 6, 7].filter (fun j => Nat.ble (i + 1) j)).map fun j =>
      ([(-2 : Int), 2].map fun si =>
        ([(-2 : Int), 2].map fun sj => if p (vec8AtPair i j si sj) then 1 else 0).foldr (· + ·) 0
      ).foldr (· + ·) 0
    ).foldr (· + ·) 0
  ).foldr (· + ·) 0

def allLambdaH8Axes (p : Vec8 Int → Bool) : Bool :=
  [0, 1, 2, 3, 4, 5, 6, 7].all fun i =>
    [(-2 : Int), 2].all fun s => p (vec8AtAxis i s)

def allLambdaH8Wt4 (p : Vec8 Int → Bool) : Bool :=
  (H8Code.filter fun c => bits8Weight c == 4).all fun c =>
    let f1 (s0 s1 s2 : Bool) := p (wt4Vec c s0 s1 s2 false) && p (wt4Vec c s0 s1 s2 true)
    let f2 (s0 s1 : Bool) := f1 s0 s1 false && f1 s0 s1 true
    let f3 (s0 : Bool) := f2 s0 false && f2 s0 true
    f3 false && f3 true

private theorem int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl
private theorem int_add_eq (a b : Int) : Int.add a b = a + b := rfl
private theorem int_neg_eq (a : Int) : Int.neg a = -a := rfl

private theorem w8_mul_div_int (v : Vec8 Int) (d : Int) (hd : d ≠ 0)
    (hdiv : vec8Divisible v d = true) :
    W8Mul (vec8Div v d) = vec8Div (W8Mul v) d := by
  have hdv : ∀ x : Int, x % d = 0 → d * (x / d) = x := fun x hx => by
    have := Int.mul_ediv_add_emod x d; omega
  simp only [vec8Divisible, vec8ToList, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hdiv
  rcases hdiv with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hW8Scale : ∀ c : Int, ∀ w : Vec8 Int, vec8Scale c (W8Mul w) = W8Mul (vec8Scale c w) := by
    intro c w
    simp only [W8Mul, w4Quad, w2Pair, vec8Scale, CR.add, CR.sub, CR.mul, CR.neg,
      int_add_eq, int_mul_eq, int_neg_eq, Int.mul_add, Int.mul_neg]
  have hv : vec8Scale d (vec8Div v d) = v := by
    simp only [vec8Scale, vec8Div, CR.mul, int_mul_eq]
    rw [hdv _ h0, hdv _ h1, hdv _ h2, hdv _ h3, hdv _ h4, hdv _ h5, hdv _ h6, hdv _ h7]
  have hlin : vec8Scale d (W8Mul (vec8Div v d)) = W8Mul v := by
    rw [hW8Scale, hv]
  have hcancel : ∀ a b : Vec8 Int, vec8Scale d a = b → a = vec8Div b d := by
    intro a b hab
    cases a; cases b
    simp only [vec8Scale, vec8Div, CR.mul, int_mul_eq] at hab ⊢
    injection hab with e0 e1 e2 e3 e4 e5 e6 e7
    rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
    simp only [Int.mul_ediv_cancel_left _ hd]
  exact hcancel _ _ hlin

/-- **Theorem 3.6 (Unconditional Exact Integer `W_8/4` Euclidean Isometry
    `E_8 = D_8^+ (112 + 128 = 240) <-> Lambda(H_8) (16 + 224 = 240)`):**
    1. `F = W_8 / 4` maps all `112` `D_8` roots integrally (`4 | W_8 v`) into `Lambda(H_8)`
       with exact split `0 axes + 112 wt-4`, and all `128` `Spin^+(16)` roots integrally into
       `Lambda(H_8)` with exact split `16 axes + 112 wt-4`;
    2. `G = W_8 / 2` maps all `240` `Lambda(H_8)` roots (`16 + 224`) integrally (`2 | W_8 u`)
       into `D_8^+`;
    3. Universal two-sided inverse: `G (F v) = v` for ALL `v` with `4 | W_8 v`, and
       `F (G u) = u` for ALL `u` with `2 | W_8 u` (hence exact bijection on all `240` roots!);
    4. Exact Euclidean inner-product preservation: `2 * dot8 (F v1) (F v2) = dot8 v1 v2`! -/
theorem walsh_hadamard_W8_div4_isometry_D8plus_to_Lambda_H8 :
    countD8Roots (fun _ => true) = 112 ∧
    sumBits8 (fun x => if bits8Weight x % 2 == 0 then 1 else 0) = 128 ∧
    (H8Code.filter fun c => bits8Weight c == 4).length * 16 + 16 = 240 ∧
    allD8Roots (fun v => vec8Divisible (W8Mul v) 4 && isLambdaH8Root (mapF v) && vec8IsWt4 (mapF v) && !vec8IsAxis (mapF v)) = true ∧
    allBits8 (fun x => !(bits8Weight x % 2 == 0) ||
      (let v := spinVecOfBits8 x; vec8Divisible (W8Mul v) 4 && isLambdaH8Root (mapF v))) = true ∧
    sumBits8 (fun x => if bits8Weight x % 2 == 0 && vec8IsAxis (mapF (spinVecOfBits8 x)) then 1 else 0) = 16 ∧
    sumBits8 (fun x => if bits8Weight x % 2 == 0 && vec8IsWt4 (mapF (spinVecOfBits8 x)) then 1 else 0) = 112 ∧
    allLambdaH8Axes (fun u => vec8Divisible (W8Mul u) 2 && isD8PlusRoot (mapG u)) = true ∧
    allLambdaH8Wt4 (fun u => vec8Divisible (W8Mul u) 2 && isD8PlusRoot (mapG u)) = true ∧
    (∀ v : Vec8 Int, vec8Divisible (W8Mul v) 4 = true → mapG (mapF v) = v) ∧
    (∀ u : Vec8 Int, vec8Divisible (W8Mul u) 2 = true → mapF (mapG u) = u) ∧
    (∀ v1 v2 : Vec8 Int,
      vec8Divisible (W8Mul v1) 4 = true → vec8Divisible (W8Mul v2) 4 = true →
      2 * dot8 (mapF v1) (mapF v2) = dot8 v1 v2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, ?_, ?_, ?_⟩
  · intro v hdiv
    simp only [mapG, mapF]
    rw [w8_mul_div_int (W8Mul v) 4 (by decide) hdiv]
    have hinv := (walsh_hadamard_W8_orthogonality_universal_ring (R := Int) v v).1
    rw [hinv]
    cases v
    have hdiv42 : ∀ x : Int, (8 * x) / 4 / 2 = x := fun x => by
      have h8 : 8 * x = 4 * (2 * x) := by omega
      rw [h8, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    simp only [vec8Scale, vec8Div, cr_ofInt_int, CR.mul, int_mul_eq, hdiv42]
  · intro u hdiv
    simp only [mapF, mapG]
    rw [w8_mul_div_int (W8Mul u) 2 (by decide) hdiv]
    have hinv := (walsh_hadamard_W8_orthogonality_universal_ring (R := Int) u u).1
    rw [hinv]
    cases u
    have hdiv24 : ∀ x : Int, (8 * x) / 2 / 4 = x := fun x => by
      have h8 : 8 * x = 2 * (4 * x) := by omega
      rw [h8, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
    simp only [vec8Scale, vec8Div, cr_ofInt_int, CR.mul, int_mul_eq, hdiv24]
  · intro v1 v2 h1 h2
    have horth := (walsh_hadamard_W8_orthogonality_universal_ring (R := Int) v1 v2).2
    have hdv : ∀ x : Int, x % 4 = 0 → 4 * (x / 4) = x := fun x hx => by
      have := Int.mul_ediv_add_emod x 4; omega
    have hdotScale : ∀ a b : Vec8 Int,
        vec8Divisible a 4 = true → vec8Divisible b 4 = true →
        16 * dot8 (vec8Div a 4) (vec8Div b 4) = dot8 a b := by
      intro a b ha hb
      simp only [vec8Divisible, vec8ToList, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true, beq_iff_eq] at ha hb
      rcases ha with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
      rcases hb with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
      have hm : ∀ x y : Int, x % 4 = 0 → y % 4 = 0 → 16 * ((x / 4) * (y / 4)) = x * y := by
        intro x y hx hy
        have hx' := hdv x hx; have hy' := hdv y hy
        calc 16 * ((x / 4) * (y / 4)) = (4 * (x / 4)) * (4 * (y / 4)) := by
              have := rexpr_eq_of_norm (R := Int) (fun i => if i == 0 then x / 4 else y / 4)
                (.mul (.const 16) (.mul (.var 0) (.var 1)))
                (.mul (.mul (.const 4) (.var 0)) (.mul (.const 4) (.var 1))) (by decide)
              simpa [evalRExpr, cr_ofInt_int, CR.mul, int_mul_eq] using this
          _ = x * y := by rw [hx', hy']
      simp only [dot8, vec8Div, CR.add, CR.mul, int_add_eq, int_mul_eq]
      have e0 := hm _ _ a0 b0; have e1 := hm _ _ a1 b1; have e2 := hm _ _ a2 b2; have e3 := hm _ _ a3 b3
      have e4 := hm _ _ a4 b4; have e5 := hm _ _ a5 b5; have e6 := hm _ _ a6 b6; have e7 := hm _ _ a7 b7
      omega
    have h16 := hdotScale (W8Mul v1) (W8Mul v2) h1 h2
    change 16 * dot8 (mapF v1) (mapF v2) = dot8 (W8Mul v1) (W8Mul v2) at h16
    simp only [cr_ofInt_int, CR.mul, int_mul_eq] at horth
    rw [horth] at h16
    omega

/-! =========================================================================
    PILLAR 4: Khayyam {r_4 = 0} Stratum, Arnold A_{N-1} Cusp Discriminant,
    & Vassiliev Legendre-Witt Composite Drop
    ========================================================================= -/

def discCubic {R : Type} [CR R] (a b c : R) : R :=
  CR.sub
    (CR.add (CR.sub (CR.mul (CR.sq a) (CR.sq b)) (CR.mul (CR.ofInt 4) (CR.cube b)))
            (CR.mul (CR.ofInt 18) (CR.mul a (CR.mul b c))))
    (CR.add (CR.mul (CR.ofInt 4) (CR.mul (CR.cube a) c))
            (CR.mul (CR.ofInt 27) (CR.sq c)))

/-- **Theorem 4.1 (Universal `CR R` Khayyam Conic-Pencil = Shifted Ferrari Resolvent of `x * f(x)`
    & Spurious `{r_4 = 0}` Tangential Stratum):** -/
theorem khayyam_resolvent_eq_ferrari_of_x_mul_f {R : Type} [CR R] (a b c r1 r2 r3 u : R) :
    let aR := CR.neg (CR.add (CR.add r1 r2) r3)
    let bR := CR.add (CR.add (CR.mul r1 r2) (CR.mul r1 r3)) (CR.mul r2 r3)
    let cR := CR.neg (CR.mul (CR.mul r1 r2) r3)
    -- 1. Khayyam R_f(u) = u^3 - b u^2 + a c u - c^2 equals Ferrari resolvent of x*f(x) (roots r1r2, r1r3, r2r3):
    CR.mul (CR.mul (CR.sub u (CR.mul r1 r2)) (CR.sub u (CR.mul r1 r3))) (CR.sub u (CR.mul r2 r3))
      = CR.sub (CR.add (CR.sub (CR.cube u) (CR.mul bR (CR.sq u)))
                       (CR.mul (CR.mul aR cR) u)) (CR.sq cR) ∧
    -- 2. Universal coefficient-level Arnold discriminant factorization disc(R_f) = c^2 * disc(f):
    discCubic (CR.neg b) (CR.mul a c) (CR.neg (CR.sq c))
      = CR.mul (CR.sq c) (discCubic a b c) ∧
    -- 3. Explicit spurious c = 0 tangential {r_4 = 0} stratum witness (roots 0, 2, 5):
    discCubic (-7 : Int) 10 0 = 900 ∧
    discCubic (-10 : Int) 0 0 = 0 := by
  intro aR bR cR
  let env1 : Nat → R := fun i => match i with | 0 => r1 | 1 => r2 | 2 => r3 | _ => u
  let er1 := RExpr.var 0; let er2 := RExpr.var 1; let er3 := RExpr.var 2; let eu := RExpr.var 3
  let eaR := RExpr.neg (.add (.add er1 er2) er3)
  let ebR := RExpr.add (.add (.mul er1 er2) (.mul er1 er3)) (.mul er2 er3)
  let ecR := RExpr.neg (.mul (.mul er1 er2) er3)
  have h1 := rexpr_eq_of_norm env1
    (.mul (.mul (.sub eu (.mul er1 er2)) (.sub eu (.mul er1 er3))) (.sub eu (.mul er2 er3)))
    (.sub (.add (.sub (.mul (.mul eu eu) eu) (.mul ebR (.mul eu eu)))
                (.mul (.mul eaR ecR) eu)) (.mul ecR ecR)) (by decide)
  let env2 : Nat → R := fun i => match i with | 0 => a | 1 => b | _ => c
  let ea := RExpr.var 0; let eb := RExpr.var 1; let ec := RExpr.var 2
  let edisc (pa pb pc : RExpr) : RExpr :=
    .sub (.add (.sub (.mul (.mul pa pa) (.mul pb pb)) (.mul (.const 4) (.mul (.mul pb pb) pb)))
               (.mul (.const 18) (.mul pa (.mul pb pc))))
         (.add (.mul (.const 4) (.mul (.mul (.mul pa pa) pa) pc))
               (.mul (.const 27) (.mul pc pc)))
  have h2 := rexpr_eq_of_norm env2
    (edisc (.neg eb) (.mul ea ec) (.neg (.mul ec ec)))
    (.mul (.mul ec ec) (edisc ea eb ec)) (by decide)
  exact ⟨h1, h2, by decide, by decide⟩

-- Universal Newton Power-Sum Blindness for Cyclotomic N-Star f_t(z) = z^N - t (ALL N >= 2!)
def elemSymStar {R : Type} [CR R] (N : Nat) (t : R) (j : Nat) : R :=
  if j == N then
    if N % 2 == 1 then t else CR.neg t
  else CR.zero

def newtonRecSum {R : Type} [CR R] (e : Nat → R) (p : Nat → R) (k : Nat) : Nat → R
  | 0 => CR.zero
  | j + 1 =>
    let term := CR.mul (e (j + 1)) (p (k - (j + 1)))
    let signed := if j % 2 == 0 then term else CR.neg term
    CR.add (newtonRecSum e p k j) signed

def newtonPowerSum {R : Type} [CR R] (e : Nat → R) : Nat → R
  | 0 => CR.zero
  | k + 1 =>
    let prev := newtonRecSum e (fun m => if m ≤ k then newtonPowerSum e m else CR.zero) (k + 1) k
    let lead := CR.mul (CR.ofNat (k + 1)) (e (k + 1))
    let signedLead := if k % 2 == 0 then lead else CR.neg lead
    CR.add prev signedLead

private theorem newtonRecSum_zero_of_e_zero {R : Type} [CR R] (e p : Nat → R) (k m : Nat)
    (he : ∀ j, 1 ≤ j → j ≤ m → e j = CR.zero) :
    newtonRecSum e p k m = CR.zero := by
  induction m with
  | zero => rfl
  | succ j ih =>
    simp only [newtonRecSum, ih (fun i hi1 hi2 => he i hi1 (by omega)), CR.zero_add]
    rw [he (j + 1) (by omega) (by omega), CR.zero_mul]
    split
    · rfl
    · exact CR.neg_zero

/-- **Theorem 4.2 (Universal `CR R` Cyclotomic `N`-Star Newton Blindness for ALL `N >= 2`):**
    For EVERY degree `N >= 2` and EVERY `t : R` in ANY commutative ring `CR R`, the Newton
    power sums of `f_t(z) = z^N - t` vanish identically through degree `N - 1`
    (`p_k = 0` for ALL `1 <= k < N`) and jump to `p_N = N * t` at degree `N`. -/
theorem arnold_ANm1_cyclotomic_star_newton_blindness_universal {R : Type} [CR R]
    (N : Nat) (hN : 2 ≤ N) (t : R) :
    (∀ k, 1 ≤ k → k < N → newtonPowerSum (elemSymStar N t) k = CR.zero) ∧
    newtonPowerSum (elemSymStar N t) N = CR.mul (CR.ofNat N) t := by
  have heZero : ∀ j, 1 ≤ j → j < N → elemSymStar N t j = CR.zero := by
    intro j _ hlt
    simp only [elemSymStar]
    have hne : (j == N) = false := beq_false_of_ne (by omega)
    simp [hne]
  constructor
  · intro k hk1 hlt
    cases k with
    | zero => omega
    | succ m =>
      simp only [newtonPowerSum]
      have hrec := newtonRecSum_zero_of_e_zero (elemSymStar N t)
        (fun i => if i ≤ m then newtonPowerSum (elemSymStar N t) i else CR.zero) (m + 1) m
        (fun j hj1 hj2 => heZero j hj1 (by omega))
      rw [hrec, CR.zero_add, heZero (m + 1) (by omega) hlt, CR.mul_zero]
      split
      · rfl
      · exact CR.neg_zero
  · cases hN' : N with
    | zero => omega
    | succ m =>
      simp only [newtonPowerSum]
      have hrec := newtonRecSum_zero_of_e_zero (elemSymStar (m + 1) t)
        (fun i => if i ≤ m then newtonPowerSum (elemSymStar (m + 1) t) i else CR.zero) (m + 1) m
        (fun j hj1 hj2 => by
          simp only [elemSymStar]
          have hne : (j == m + 1) = false := beq_false_of_ne (by omega)
          simp [hne])
      rw [hrec, CR.zero_add]
      simp only [elemSymStar, beq_self_eq_true, ↓reduceIte]
      by_cases hm : m % 2 = 0
      · have hodd : ((m + 1) % 2 == 1) = true := by
          have : (m + 1) % 2 = 1 := by omega
          simp [this]
        simp [hm, hodd]
      · have heven : ((m + 1) % 2 == 1) = false := by
          have : (m + 1) % 2 = 0 := by omega
          simp [this]
        have hm0 : (m % 2 == 0) = false := beq_false_of_ne hm
        simp only [heven, hm0, Bool.false_eq_true, ↓reduceIte, CR.mul_neg, CR.neg_neg]

-- Direct (2N-1)x(2N-1) Sylvester Matrix Builder for P(x) = x^N - t and P'(x) = N x^{N-1}
def sylvesterStarDisc (N : Nat) (t : Int) : Int :=
  let dim := 2 * N - 1
  -- Top (N-1) rows: shifts of [1, 0, ..., 0, -t] (deg N, length N+1)
  let topRows := (List.range (N - 1)).map fun r =>
    (List.range dim).map fun c =>
      if c == r then (1 : Int)
      else if c == r + N then -t
      else 0
  -- Bottom N rows: shifts of [N, 0, ..., 0] (deg N-1, length N)
  let botRows := (List.range N).map fun r =>
    (List.range dim).map fun c =>
      if c == r then (N : Int) else 0
  let res := detIntQ (topRows ++ botRows)
  let sgn : Int := if ((N * (N - 1)) / 2) % 2 == 0 then 1 else -1
  sgn * res

def negOnePow (k : Nat) : Int := if k % 2 == 0 then 1 else -1

/-- **Theorem 4.3 (Universal Arnold `A_{N-1}` Cusp Sign Law & Direct Sylvester Resultants `N = 2..8`):**
    1. Universal sign identity for ALL `N >= 1`:
       `(-1)^(C(N, 2)) * (-1)^(N - 1) = (-1)^(C(N - 1, 2))`;
    2. Direct `(2N - 1) x (2N - 1)` Sylvester matrix determinants for `N = 2..8` at `t = 2`
       match `(-1)^(C(N - 1, 2)) * N^N * t^(N - 1)` identically! -/
theorem arnold_ANm1_cusp_discriminant_sign_and_sylvester (N : Nat) (hN : 1 ≤ N) :
    negOnePow (N * (N - 1) / 2) * negOnePow (N - 1) = negOnePow ((N - 1) * (N - 2) / 2) ∧
    (∀ k ∈ [2, 3, 4, 5, 6, 7, 8],
      sylvesterStarDisc k 2 = negOnePow ((k - 1) * (k - 2) / 2) * ((k : Int) ^ k) * (2 ^ (k - 1))) := by
  constructor
  · have hpar : (N * (N - 1) / 2 + (N - 1)) % 2 = ((N - 1) * (N - 2) / 2) % 2 := by
      have hdiff : N * (N - 1) = (N - 1) * (N - 2) + 2 * (N - 1) := by
        cases N with
        | zero => omega
        | succ m =>
          cases m with
          | zero => simp
          | succ r =>
            simp only [Nat.add_sub_cancel]
            have h1 : (r + 1 + 1) * (r + 1) = (r + 1) * (r + 1) + 1 * (r + 1) :=
              Nat.add_mul (r + 1) 1 (r + 1)
            have h2 : (r + 1) * (r + 1) = (r + 1) * r + (r + 1) * 1 :=
              Nat.mul_add (r + 1) r 1
            have h3 : r + 1 + 1 - 2 = r := by omega
            rw [h3, h1, h2, Nat.one_mul, Nat.mul_one]
            omega
      omega
    simp only [negOnePow]
    by_cases h1 : (N * (N - 1) / 2) % 2 = 0 <;> by_cases h2 : (N - 1) % 2 = 0 <;> simp_all <;> omega
  · decide

-- Structurally-recursive Vassiliev Legendre-Witt Functions (reduces instantaneously in `decide`!)
def sumDigitsFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, n => if n == 0 then 0 else (n % p) + sumDigitsFuel fuel p (n / p)

def vpFactFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, p, n => if n == 0 then 0 else (n / p) + vpFactFuel fuel p (n / p)

def sumDigitsBase (p n : Nat) : Nat := if 2 ≤ p then sumDigitsFuel n p n else 0
def vpFact (p n : Nat) : Nat := if 2 ≤ p then vpFactFuel n p n else 0

private theorem sumDigitsFuel_two (p : Nat) (hp : 2 ≤ p) :
    ∀ f k : Nat, k ≤ f → sumDigitsFuel f p k = sumDigitsFuel k p k
  | 0, k, hk => by have : k = 0 := by omega
                   subst this; rfl
  | f + 1, 0, _ => rfl
  | f + 1, k + 1, hk => by
    simp only [sumDigitsFuel, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    have hlt : (k + 1) / p < k + 1 := Nat.div_lt_self (by omega) (by omega)
    rw [sumDigitsFuel_two p hp f ((k + 1) / p) (by omega),
        sumDigitsFuel_two p hp k ((k + 1) / p) (by omega)]

private theorem vpFactFuel_two (p : Nat) (hp : 2 ≤ p) :
    ∀ f k : Nat, k ≤ f → vpFactFuel f p k = vpFactFuel k p k
  | 0, k, hk => by have : k = 0 := by omega
                   subst this; rfl
  | f + 1, 0, _ => rfl
  | f + 1, k + 1, hk => by
    simp only [vpFactFuel, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    have hlt : (k + 1) / p < k + 1 := Nat.div_lt_self (by omega) (by omega)
    rw [vpFactFuel_two p hp f ((k + 1) / p) (by omega),
        vpFactFuel_two p hp k ((k + 1) / p) (by omega)]

private theorem sumDigitsBase_zero (p : Nat) : sumDigitsBase p 0 = 0 := by
  simp [sumDigitsBase, sumDigitsFuel]

private theorem vpFact_zero (p : Nat) : vpFact p 0 = 0 := by
  simp [vpFact, vpFactFuel]

private theorem sumDigitsBase_pos (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    sumDigitsBase p n = (n % p) + sumDigitsBase p (n / p) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [sumDigitsBase, hp, ↓reduceIte, sumDigitsFuel, Nat.succ_ne_zero, beq_iff_eq]
    have hlt : (m + 1) / p ≤ m := by
      have := Nat.div_lt_self (by omega : 0 < m + 1) (by omega : 1 < p); omega
    rw [sumDigitsFuel_two p hp m ((m + 1) / p) hlt]

private theorem vpFact_pos (p n : Nat) (hp : 2 ≤ p) (hn : 0 < n) :
    vpFact p n = (n / p) + vpFact p (n / p) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [vpFact, hp, ↓reduceIte, vpFactFuel, Nat.succ_ne_zero, beq_iff_eq]
    have hlt : (m + 1) / p ≤ m := by
      have := Nat.div_lt_self (by omega : 0 < m + 1) (by omega : 1 < p); omega
    rw [vpFactFuel_two p hp m ((m + 1) / p) hlt]

/-- **Theorem 4.4 (Universal Vassiliev Legendre-Witt Identity for ALL `p >= 2` and ALL `n : Nat`):**
    `(p - 1) * v_p(n!) + s_p(n) = n`, hence `n - s_p(n) = (p - 1) * v_p(n!)` universally! -/
theorem vassiliev_legendre_witt_identity_universal (p : Nat) (hp : 2 ≤ p) (n : Nat) :
    (p - 1) * vpFact p n + sumDigitsBase p n = n ∧
    n - sumDigitsBase p n = (p - 1) * vpFact p n := by
  have hmain : ∀ m : Nat, (p - 1) * vpFact p m + sumDigitsBase p m = m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind k ih =>
      by_cases hk : 0 < k
      · have hlt : k / p < k := Nat.div_lt_self hk (by omega)
        have hrec := ih (k / p) hlt
        rw [vpFact_pos p k hp hk, sumDigitsBase_pos p k hp hk]
        have hdiv : p * (k / p) + k % p = k := Nat.div_add_mod k p
        have hmul : (p - 1) * (k / p + vpFact p (k / p))
            = (p - 1) * (k / p) + (p - 1) * vpFact p (k / p) := Nat.mul_add _ _ _
        have hp1 : (p - 1) * (k / p) + k / p = p * (k / p) := by
          have : (p - 1 + 1) * (k / p) = (p - 1) * (k / p) + 1 * (k / p) := Nat.add_mul _ _ _
          rw [Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.one_mul] at this
          exact this.symm
        omega
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [vpFact_zero, sumDigitsBase_zero]; simp
  have h := hmain n
  exact ⟨h, by omega⟩

/-- **Theorem 4.5 (Universal Prime-Power Sharpness Characterization of `s_p(n) = 1`):**
    For ALL `p >= 2` and ALL `n >= 1`:
    1. `1 <= s_p(n)` (hence `n - s_p(n) <= n - 1` universally);
    2. `s_p(n) = 1 <-> exists k, n = p ^ k`! -/
theorem vassiliev_prime_power_sharpness_iff_universal (p : Nat) (hp : 2 ≤ p) (n : Nat) (hn : 1 ≤ n) :
    1 ≤ sumDigitsBase p n ∧
    (sumDigitsBase p n = 1 ↔ ∃ k : Nat, n = p ^ k) := by
  have hge1 : ∀ m : Nat, 1 ≤ m → 1 ≤ sumDigitsBase p m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rw [sumDigitsBase_pos p k hp (by omega)]
      by_cases hq : k / p = 0
      · have hmod : k % p = k := by
          have hdm := Nat.div_add_mod k p
          rw [hq, Nat.mul_zero, Nat.zero_add] at hdm
          exact hdm
        omega
      · have hlt : k / p < k := Nat.div_lt_self (by omega) (by omega)
        have hq1 : 1 ≤ k / p := Nat.pos_of_ne_zero hq
        have := ih (k / p) hlt hq1
        omega
  have hpow_pos : ∀ e : Nat, 0 < p ^ e := by
    intro e
    induction e with
    | zero => simp
    | succ j ihj => rw [Nat.pow_succ]; exact Nat.mul_pos ihj (by omega)
  refine ⟨hge1 n hn, ?_⟩
  constructor
  · intro h1
    induction n using Nat.strongRecOn with
    | ind k ih =>
      rw [sumDigitsBase_pos p k hp (by omega)] at h1
      by_cases hq : k / p = 0
      · have hq0 : sumDigitsBase p (k / p) = 0 := by rw [hq, sumDigitsBase_zero]
        have hmod : k % p = k := by
          have hdm := Nat.div_add_mod k p
          rw [hq, Nat.mul_zero, Nat.zero_add] at hdm
          exact hdm
        rw [hq0, hmod] at h1
        exact ⟨0, by simp; omega⟩
      · have hlt : k / p < k := Nat.div_lt_self (by omega) (by omega)
        have hq1 : 1 ≤ k / p := Nat.pos_of_ne_zero hq
        have hge := hge1 (k / p) hq1
        have hr0 : k % p = 0 := by omega
        have hsd1 : sumDigitsBase p (k / p) = 1 := by omega
        rcases ih (k / p) hlt hq1 hsd1 with ⟨e, he⟩
        refine ⟨e + 1, ?_⟩
        have hdm := Nat.div_add_mod k p
        rw [hr0, he, Nat.add_zero] at hdm
        rw [Nat.pow_succ, Nat.mul_comm, hdm]
  · rintro ⟨k, rfl⟩
    clear hn
    induction k with
    | zero =>
      simp only [Nat.pow_zero]
      rw [sumDigitsBase_pos p 1 hp (by decide)]
      have hmod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      have hdiv : 1 / p = 0 := Nat.div_eq_of_lt (by omega)
      rw [hmod, hdiv, sumDigitsBase_zero]
    | succ e ih =>
      rw [sumDigitsBase_pos p (p ^ (e + 1)) hp (hpow_pos (e + 1))]
      have hmul : p ^ (e + 1) = p * p ^ e := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hmul, Nat.mul_mod_right, Nat.mul_div_right _ (by omega)]
      simp [ih]

def smallPrimes64 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

def vassilievTC64 (N : Nat) : Nat :=
  (smallPrimes64.filter (· ≤ N)).foldl (fun best p => Nat.max best (N - sumDigitsBase p N)) 0

def isPrimePower64 (N : Nat) : Bool :=
  (smallPrimes64.filter (· ≤ N)).any fun p => sumDigitsBase p N == 1

/-- **Theorem 4.6 (Strict Composite Separation at `N = 6` & Certified Prime-Power Iff `2 <= N <= 64`):**
    At composite `N = 6`, Arnold `A_5` discriminant order `5` (`disc(x^6 - 2) = 1,492,992`)
    and Newton power-sum blindness (`p_1 = ... = p_5 = 0, p_6 = 12`) remain at full degree `5 = N - 1`,
    while Vassiliev's topological branching lower bound strictly drops to `vassilievTC64 6 = 4 < 5`
    (`s_2(6) = s_3(6) = s_5(6) = 2`). Across all `2 <= N <= 64`, `vassilievTC64 N = N - 1`
    iff `N` is a prime power! -/
theorem vassiliev_composite_N6_strict_separation :
    sylvesterStarDisc 6 2 = 1492992 ∧
    vassilievTC64 6 = 4 ∧
    vassilievTC64 6 < 5 ∧
    sumDigitsBase 2 6 = 2 ∧ sumDigitsBase 3 6 = 2 ∧ sumDigitsBase 5 6 = 2 ∧
    vassilievTC64 10 = 8 ∧ vassilievTC64 12 = 10 ∧
    ((List.range 63).all fun i =>
      let N := i + 2
      (vassilievTC64 N == N - 1) == isPrimePower64 N) = true := by
  decide

end ArnoldVassilievSonaE8Core
