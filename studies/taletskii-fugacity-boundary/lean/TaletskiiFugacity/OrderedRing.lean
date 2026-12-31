import Init

/-!
# Ordered fields over pure `Init`

A small, self-contained theory of commutative rings and linearly ordered fields.
Core's `Rat` and `grind` both use `Classical.choice`, so neither is used here.
The file ends with a reflective commutative-ring normaliser `ring_in [atoms]`
whose reification is done by instance search and whose check is run by the kernel.
-/

namespace Taletskii

universe u

/-- Commutative rings, with the usual axioms. -/
class CommRing (K : Type u) extends Zero K, One K, Add K, Mul K, Neg K where
  add_assoc : ∀ a b c : K, a + b + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  add_zero : ∀ a : K, a + 0 = a
  add_neg : ∀ a : K, a + -a = 0
  mul_assoc : ∀ a b c : K, a * b * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_one : ∀ a : K, a * 1 = a
  mul_add : ∀ a b c : K, a * (b + c) = a * b + a * c

/-- Linearly ordered fields, with the usual axioms. -/
class OrderedField (K : Type u) extends CommRing K, Inv K, LE K, LT K where
  zero_ne_one : (0 : K) ≠ 1
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * a⁻¹ = 1
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ a b c : K, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : K, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

section Ring

variable {K : Type u} [CommRing K]

open CommRing

instance instSub : Sub K := ⟨fun a b => a + -b⟩

/-- Powers by repeated multiplication. -/
def pow (x : K) : Nat → K
  | 0 => 1
  | n + 1 => pow x n * x

instance instPow : Pow K Nat := ⟨pow⟩

/-- The canonical image of a natural number. -/
def ofNat : Nat → K
  | 0 => 0
  | 1 => 1
  | n + 2 => ofNat (n + 1) + 1

instance instOfNat (n : Nat) : OfNat K (n + 2) := ⟨ofNat (n + 2)⟩

/-- The canonical image of an integer. -/
def ofInt : Int → K
  | Int.ofNat n => ofNat n
  | Int.negSucc n => -(ofNat (n + 1))

theorem sub_def (a b : K) : a - b = a + -b := rfl
theorem pow_zero (x : K) : x ^ 0 = 1 := rfl
theorem pow_succ (x : K) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

theorem zero_add (a : K) : 0 + a = a := by rw [add_comm, add_zero]
theorem one_mul (a : K) : 1 * a = a := by rw [mul_comm, mul_one]
theorem add_mul (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem add_left_comm (a b c : K) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]
theorem mul_left_comm (a b c : K) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]
theorem neg_add_self (a : K) : -a + a = 0 := by rw [add_comm, add_neg]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h2 : -a + (a + b) = -a + (a + c) := by rw [h]
  rwa [← add_assoc, ← add_assoc, neg_add_self, zero_add, zero_add] at h2

theorem mul_zero (a : K) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← mul_add, add_zero, add_zero]
theorem zero_mul (a : K) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem eq_neg_of_add_eq_zero {a b : K} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a); rw [h, add_neg]

theorem neg_zero : -(0 : K) = 0 := (eq_neg_of_add_eq_zero (add_zero 0)).symm
theorem neg_neg (a : K) : - -a = a := (eq_neg_of_add_eq_zero (neg_add_self a)).symm
theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  refine (eq_neg_of_add_eq_zero ?_).symm
  rw [add_assoc, add_left_comm b, add_neg, add_zero, add_neg]
theorem neg_mul (a b : K) : -a * b = -(a * b) := by
  refine eq_neg_of_add_eq_zero ?_
  rw [← add_mul, add_neg, zero_mul]
theorem mul_neg (a b : K) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem ofNat_zero : (ofNat 0 : K) = 0 := rfl
theorem ofNat_one : (ofNat 1 : K) = 1 := rfl
theorem ofNat_succ (n : Nat) : (ofNat (n + 1) : K) = ofNat n + 1 := by
  cases n with
  | zero => exact (zero_add 1).symm
  | succ n => rfl

theorem ofNat_add (m n : Nat) : (ofNat (m + n) : K) = ofNat m + ofNat n := by
  induction n with
  | zero => exact (add_zero _).symm
  | succ n ih => rw [← Nat.add_assoc, ofNat_succ, ih, ofNat_succ, add_assoc]

theorem ofNat_mul (m n : Nat) : (ofNat (m * n) : K) = ofNat m * ofNat n := by
  induction n with
  | zero => exact (mul_zero _).symm
  | succ n ih => rw [Nat.mul_succ, ofNat_add, ih, ofNat_succ, mul_add, mul_one]

theorem ofInt_natCast (n : Nat) : (ofInt (n : Int) : K) = ofNat n := rfl

theorem ofInt_sub_nat (m n : Nat) : (ofInt ((m : Int) - n) : K) = ofNat m + -ofNat n := by
  by_cases h : n ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (((n + k : Nat) : Int) - n) = (k : Int) by omega, ofInt_natCast, ofNat_add,
      add_comm (ofNat n), add_assoc, add_neg, add_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le h)
    rw [show ((m : Int) - ((m + k + 1 : Nat) : Int)) = Int.negSucc k by omega]
    show -(ofNat (k + 1)) = _
    rw [Nat.add_assoc, ofNat_add m, neg_add, ← add_assoc, add_neg, zero_add]

theorem int_split (a : Int) : ∃ m n : Nat, a = (m : Int) - n :=
  ⟨a.toNat, (-a).toNat, by omega⟩

theorem ofInt_add (a b : Int) : (ofInt (a + b) : K) = ofInt a + ofInt b := by
  obtain ⟨m, n, rfl⟩ := int_split a
  obtain ⟨p, q, rfl⟩ := int_split b
  rw [show ((m : Int) - n + (p - q)) = ((m + p : Nat) : Int) - ((n + q : Nat) : Int) by omega,
    ofInt_sub_nat, ofInt_sub_nat, ofInt_sub_nat, ofNat_add, ofNat_add, neg_add, add_assoc,
    add_assoc, add_left_comm (ofNat p)]

theorem ofInt_neg (a : Int) : (ofInt (-a) : K) = -ofInt a := by
  obtain ⟨m, n, rfl⟩ := int_split a
  rw [show (-((m : Int) - n)) = (n : Int) - m by omega, ofInt_sub_nat, ofInt_sub_nat, neg_add,
    neg_neg, add_comm]

theorem ofInt_nat_mul (m : Nat) (b : Int) : (ofInt (m * b) : K) = ofNat m * ofInt b := by
  induction m with
  | zero => rw [ofNat_zero, zero_mul]; simp only [Int.natCast_zero, Int.zero_mul]; rfl
  | succ m ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ofInt_add, ih, ofNat_succ, add_mul, one_mul]

theorem ofInt_mul (a b : Int) : (ofInt (a * b) : K) = ofInt a * ofInt b := by
  obtain ⟨m, n, rfl⟩ := int_split a
  rw [Int.sub_mul, Int.sub_eq_add_neg, ofInt_add, ofInt_neg, ofInt_nat_mul, ofInt_nat_mul,
    ofInt_sub_nat, add_mul, neg_mul]

theorem pow_add (x : K) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih => rw [← Nat.add_assoc, pow_succ, ih, pow_succ, mul_assoc]

theorem mul_pow (x y : K) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => exact (mul_one _).symm
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, mul_assoc, mul_assoc, mul_left_comm (y ^ n)]

theorem one_pow (n : Nat) : (1 : K) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, mul_one]

/-! ### Reflective normaliser -/

/-- Reified ring expressions. -/
inductive RE where
  | atom (i : Nat)
  | num (z : Int)
  | add (a b : RE)
  | sub (a b : RE)
  | mul (a b : RE)
  | neg (a : RE)
  | pow (a : RE) (n : Nat)

def atomD : List K → Nat → K
  | [], _ => 1
  | x :: _, 0 => x
  | _ :: xs, i + 1 => atomD xs i

def RE.den (ctx : List K) : RE → K
  | .atom i => atomD ctx i
  | .num z => ofInt z
  | .add a b => a.den ctx + b.den ctx
  | .sub a b => a.den ctx - b.den ctx
  | .mul a b => a.den ctx * b.den ctx
  | .neg a => -a.den ctx
  | .pow a n => a.den ctx ^ n

/-- Value of an exponent vector. -/
def monD : List K → List Nat → K
  | [], _ => 1
  | _ :: _, [] => 1
  | x :: xs, e :: es => x ^ e * monD xs es

def monMul : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: monMul a b

def monBeq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: a, y :: b => Nat.beq x y && monBeq a b
  | _, _ => false

def monLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: a, y :: b => Nat.blt x y || (Nat.beq x y && monLt a b)

def monAtom : Nat → List Nat
  | 0 => [1]
  | i + 1 => 0 :: monAtom i

/-- Sparse multivariate polynomials. -/
abbrev MP := List (List Nat × Int)

def mpD (ctx : List K) : MP → K
  | [] => 0
  | (m, c) :: p => ofInt c * monD ctx m + mpD ctx p

def addTerm (m : List Nat) (c : Int) : MP → MP
  | [] => [(m, c)]
  | (m', c') :: p =>
    match monBeq m m' with
    | true => match decide (c + c' = 0) with
      | true => p
      | false => (m, c + c') :: p
    | false => match monLt m m' with
      | true => (m, c) :: (m', c') :: p
      | false => (m', c') :: addTerm m c p

def mpAdd : MP → MP → MP
  | [], q => q
  | (m, c) :: p, q => addTerm m c (mpAdd p q)

def mpMulTerm (m : List Nat) (c : Int) : MP → MP
  | [] => []
  | (m', c') :: p => (monMul m m', c * c') :: mpMulTerm m c p

def mpMul : MP → MP → MP
  | [], _ => []
  | (m, c) :: p, q => mpAdd (mpMulTerm m c q) (mpMul p q)

def mpPow (p : MP) : Nat → MP
  | 0 => [([], 1)]
  | n + 1 => mpMul (mpPow p n) p

def RE.norm : RE → MP
  | .atom i => [(monAtom i, 1)]
  | .num z => match decide (z = 0) with
    | true => []
    | false => [([], z)]
  | .add a b => mpAdd a.norm b.norm
  | .sub a b => mpAdd (mpMulTerm [] (-1) b.norm) a.norm
  | .mul a b => mpMul a.norm b.norm
  | .neg a => mpMulTerm [] (-1) a.norm
  | .pow a n => mpPow a.norm n

theorem monD_nil (ctx : List K) : monD ctx [] = 1 := by cases ctx <;> rfl

theorem monD_mul (ctx : List K) (a b : List Nat) :
    monD ctx (monMul a b) = monD ctx a * monD ctx b := by
  induction ctx generalizing a b with
  | nil => exact (mul_one _).symm
  | cons x xs ih =>
    cases a with
    | nil => rw [monD_nil, one_mul]; rfl
    | cons e a =>
      cases b with
      | nil => rw [monD_nil, mul_one]; rfl
      | cons f b =>
        show x ^ (e + f) * monD xs (monMul a b) = x ^ e * monD xs a * (x ^ f * monD xs b)
        rw [ih, pow_add, mul_assoc, mul_assoc, mul_left_comm (x ^ f)]

theorem monBeq_eq : ∀ {a b : List Nat}, monBeq a b = true → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    simp only [monBeq, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, monBeq_eq h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem monD_atom (ctx : List K) (i : Nat) : monD ctx (monAtom i) = atomD ctx i := by
  induction i generalizing ctx with
  | zero =>
    cases ctx with
    | nil => rfl
    | cons x xs => show 1 * x * monD xs [] = x; rw [monD_nil, mul_one, one_mul]
  | succ i ih =>
    cases ctx with
    | nil => rfl
    | cons x xs => show 1 * monD xs (monAtom i) = _; rw [one_mul, ih]; rfl

theorem addTerm_den (ctx : List K) (m : List Nat) (c : Int) (p : MP) :
    mpD ctx (addTerm m c p) = ofInt c * monD ctx m + mpD ctx p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨m', c'⟩ := t
    simp only [addTerm]
    split
    · next h =>
      cases monBeq_eq h
      split
      · next h0 =>
        have h0 : c + c' = 0 := of_decide_eq_true h0
        show _ = ofInt c * monD ctx m + (ofInt c' * monD ctx m + mpD ctx p)
        rw [← add_assoc, ← add_mul, ← ofInt_add, h0]
        show _ = 0 * _ + _
        rw [zero_mul, zero_add]
      · show ofInt (c + c') * monD ctx m + mpD ctx p = _ + (ofInt c' * monD ctx m + mpD ctx p)
        rw [ofInt_add, add_mul, add_assoc]
    · split
      · rfl
      · show ofInt c' * monD ctx m' + mpD ctx (addTerm m c p) = _ + (_ + _)
        rw [ih, add_left_comm]

theorem mpAdd_den (ctx : List K) (p q : MP) : mpD ctx (mpAdd p q) = mpD ctx p + mpD ctx q := by
  induction p with
  | nil => exact (zero_add _).symm
  | cons t p ih =>
    show mpD ctx (addTerm t.1 t.2 (mpAdd p q)) = (ofInt t.2 * monD ctx t.1 + mpD ctx p) + _
    rw [addTerm_den, ih, add_assoc]

theorem mpMulTerm_den (ctx : List K) (m : List Nat) (c : Int) (p : MP) :
    mpD ctx (mpMulTerm m c p) = ofInt c * monD ctx m * mpD ctx p := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons t p ih =>
    show ofInt (c * t.2) * monD ctx (monMul m t.1) + mpD ctx (mpMulTerm m c p)
      = _ * (ofInt t.2 * monD ctx t.1 + mpD ctx p)
    rw [ih, mul_add, ofInt_mul, monD_mul]
    simp only [mul_assoc]
    rw [mul_left_comm (ofInt t.2)]

theorem mpMul_den (ctx : List K) (p q : MP) : mpD ctx (mpMul p q) = mpD ctx p * mpD ctx q := by
  induction p with
  | nil => exact (zero_mul _).symm
  | cons t p ih =>
    show mpD ctx (mpAdd (mpMulTerm t.1 t.2 q) (mpMul p q))
      = (ofInt t.2 * monD ctx t.1 + mpD ctx p) * _
    rw [mpAdd_den, mpMulTerm_den, ih, add_mul]

theorem ofInt_one : (ofInt 1 : K) = 1 := rfl

theorem mpPow_den (ctx : List K) (p : MP) (n : Nat) : mpD ctx (mpPow p n) = mpD ctx p ^ n := by
  induction n with
  | zero =>
    show ofInt 1 * monD ctx [] + 0 = 1
    rw [monD_nil, add_zero, mul_one]; rfl
  | succ n ih => show mpD ctx (mpMul _ _) = _; rw [mpMul_den, ih]; rfl

theorem ofInt_neg_one_mul (ctx : List K) (x : K) : ofInt (-1) * monD ctx [] * x = -x := by
  rw [monD_nil, mul_one, ofInt_neg, neg_mul, ofInt_one, one_mul]

theorem norm_den (ctx : List K) (e : RE) : mpD ctx e.norm = e.den ctx := by
  induction e with
  | atom i =>
    show ofInt 1 * monD ctx (monAtom i) + 0 = _
    rw [monD_atom, add_zero, ofInt_one, one_mul]; rfl
  | num z =>
    simp only [RE.norm]
    split
    · next h =>
      have h : z = 0 := of_decide_eq_true h
      rw [h]; rfl
    · show ofInt z * monD ctx [] + 0 = _
      rw [monD_nil, add_zero, mul_one]; rfl
  | add a b iha ihb => simp only [RE.norm, RE.den, mpAdd_den, iha, ihb]
  | sub a b iha ihb =>
    simp only [RE.norm, RE.den, mpAdd_den, mpMulTerm_den, iha, ihb, ofInt_neg_one_mul, sub_def]
    rw [add_comm]
  | mul a b iha ihb => simp only [RE.norm, RE.den, mpMul_den, iha, ihb]
  | neg a ih => simp only [RE.norm, RE.den, mpMulTerm_den, ih, ofInt_neg_one_mul]
  | pow a n ih => simp only [RE.norm, RE.den, mpPow_den, ih]

/-- Lookup of an atom, by instance search. -/
class IsAtom (ctx : List K) (x : K) (i : outParam Nat) : Prop where
  eq : atomD ctx i = x

section Atoms

variable (x : K) (l : List K)

instance (priority := high) isAtom_0 : IsAtom (x :: l) x 0 := ⟨rfl⟩
instance (priority := high) isAtom_1 (y0 : K) : IsAtom (y0 :: x :: l) x 1 := ⟨rfl⟩
instance (priority := high) isAtom_2 (y0 y1 : K) : IsAtom (y0 :: y1 :: x :: l) x 2 := ⟨rfl⟩
instance (priority := high) isAtom_3 (y0 y1 y2 : K) : IsAtom (y0 :: y1 :: y2 :: x :: l) x 3 := ⟨rfl⟩
instance (priority := high) isAtom_4 (y0 y1 y2 y3 : K) : IsAtom (y0 :: y1 :: y2 :: y3 :: x :: l) x 4 := ⟨rfl⟩
instance (priority := high) isAtom_5 (y0 y1 y2 y3 y4 : K) : IsAtom (y0 :: y1 :: y2 :: y3 :: y4 :: x :: l) x 5 := ⟨rfl⟩
instance (priority := high) isAtom_6 (y0 y1 y2 y3 y4 y5 : K) : IsAtom (y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: x :: l) x 6 := ⟨rfl⟩
instance (priority := high) isAtom_7 (y0 y1 y2 y3 y4 y5 y6 : K) : IsAtom (y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: x :: l) x 7 := ⟨rfl⟩
instance (priority := high) isAtom_8 (y0 y1 y2 y3 y4 y5 y6 y7 : K) : IsAtom (y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: x :: l) x 8 := ⟨rfl⟩
instance (priority := high) isAtom_9 (y0 y1 y2 y3 y4 y5 y6 y7 y8 : K) : IsAtom (y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: y8 :: x :: l) x 9 := ⟨rfl⟩
instance (priority := low) isAtom_more (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 : K) (i : Nat) [h : IsAtom l x i] :
    IsAtom (y0 :: y1 :: y2 :: y3 :: y4 :: y5 :: y6 :: y7 :: y8 :: y9 :: l) x (i + 10) := ⟨h.eq⟩

end Atoms

/-- Reification of a ring term, by instance search. -/
class Reify (ctx : List K) (x : K) (e : outParam RE) : Prop where
  eq : e.den ctx = x

variable {ctx : List K} {x y : K} {a b : RE}

instance (priority := high) reify_atom {i : Nat} [h : IsAtom ctx x i] : Reify ctx x (.atom i) := ⟨h.eq⟩
instance reify_zero : Reify ctx (0 : K) (.num 0) := ⟨rfl⟩
instance reify_one : Reify ctx (1 : K) (.num 1) := ⟨rfl⟩
instance (priority := low) reify_num {n : Nat} :
    Reify ctx (no_index (OfNat.ofNat (n + 2)) : K) (.num (Int.ofNat (n + 2))) := ⟨rfl⟩
instance reify_ofNat {n : Nat} : Reify ctx (ofNat n : K) (.num (Int.ofNat n)) := ⟨rfl⟩
instance reify_ofInt {n : Int} : Reify ctx (ofInt n : K) (.num n) := ⟨rfl⟩
instance reify_add [h : Reify ctx x a] [k : Reify ctx y b] : Reify ctx (x + y) (.add a b) :=
  ⟨by rw [← h.eq, ← k.eq]; rfl⟩
instance reify_sub [h : Reify ctx x a] [k : Reify ctx y b] : Reify ctx (x - y) (.sub a b) :=
  ⟨by rw [← h.eq, ← k.eq]; rfl⟩
instance reify_mul [h : Reify ctx x a] [k : Reify ctx y b] : Reify ctx (x * y) (.mul a b) :=
  ⟨by rw [← h.eq, ← k.eq]; rfl⟩
instance reify_neg [h : Reify ctx x a] : Reify ctx (-x) (.neg a) :=
  ⟨by rw [← h.eq]; rfl⟩
instance reify_pow {n : Nat} [h : Reify ctx x a] : Reify ctx (x ^ n) (.pow a n) :=
  ⟨by rw [← h.eq]; rfl⟩

theorem sub_self (a : K) : a - a = 0 := add_neg a
theorem eq_of_sub_eq_zero {a b : K} (h : a - b = 0) : a = b := by
  apply add_left_cancel (a := -b)
  rw [neg_add_self, add_comm]; exact h

theorem ring_sound (ctx : List K) {x y : K} {a b : RE} [ha : Reify ctx x a] [hb : Reify ctx y b]
    (h : (RE.sub a b).norm.isEmpty = true) : x = y := by
  apply eq_of_sub_eq_zero
  have h2 := norm_den ctx (RE.sub a b)
  rw [List.isEmpty_iff.1 h] at h2
  rw [← ha.eq, ← hb.eq]
  exact h2.symm

/-- `ring_in [x, y, ...]` proves an identity in commutative rings with the listed atoms. -/
macro "ring_in" "[" xs:term,* "]" : tactic =>
  `(tactic| exact ring_sound [$xs,*] (by decide +kernel))

example (a b : K) : (a + b) ^ 2 - 1 = a * a + 2 * a * b + b ^ 2 + -1 := by ring_in [a, b]

end Ring

section Order

variable {K : Type u} [OrderedField K]

open CommRing OrderedField

instance instDiv : Div K := ⟨fun a b => a * b⁻¹⟩

theorem div_def (a b : K) : a / b = a * b⁻¹ := rfl

theorem le_rfl {a : K} : a ≤ a := le_refl a
theorem le_of_eq {a b : K} (h : a = b) : a ≤ b := h ▸ le_refl a
theorem le_tr {a b c : K} (h : a ≤ b) (k : b ≤ c) : a ≤ c := le_trans a b c h k
theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := ((lt_iff_le_not_le a b).1 h).1
theorem not_le_of_lt {a b : K} (h : a < b) : ¬ b ≤ a := ((lt_iff_le_not_le a b).1 h).2
theorem lt_of_not_le {a b : K} (h : ¬ b ≤ a) : a < b :=
  (lt_iff_le_not_le a b).2 ⟨(le_total a b).resolve_right h, h⟩
theorem ne_of_gt {a b : K} (h : a < b) : b ≠ a := fun e => not_le_of_lt h (le_of_eq e)
theorem lt_of_lt_of_le {a b c : K} (h : a < b) (k : b ≤ c) : a < c :=
  lt_of_not_le fun q => not_le_of_lt h (le_tr k q)
theorem lt_of_le_of_lt {a b c : K} (h : a ≤ b) (k : b < c) : a < c :=
  lt_of_not_le fun q => not_le_of_lt k (le_tr q h)

theorem add_le_add {a b c d : K} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d := by
  refine le_tr (add_le_add_left _ _ a k) ?_
  rw [add_comm a, add_comm b]; exact add_le_add_left _ _ d h

/-- Transfer of an inequality along an identity of differences. -/
theorem le_cert {a b x y : K} (h : x ≤ y) (e : b - a = y - x) : a ≤ b := by
  have h2 := add_le_add_left _ _ (a - x) h
  have e1 : a - x + x = a := by ring_in [a, x]
  have e2 : a - x + y = a + (y - x) := by ring_in [a, x, y]
  have e3 : a + (b - a) = b := by ring_in [a, b]
  rwa [e1, e2, ← e, e3] at h2

theorem sub_nonneg {a b : K} (h : a ≤ b) : 0 ≤ b - a := le_cert h (by ring_in [a, b])
theorem le_of_sub_nonneg {a b : K} (h : 0 ≤ b - a) : a ≤ b := le_cert h (by ring_in [a, b])

theorem mul_nn {a b : K} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a * b := mul_nonneg a b h k
theorem add_nn {a b : K} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a + b :=
  le_cert (add_le_add h k) (by ring_in [a, b])

theorem mul_le_left {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b :=
  le_cert (mul_nn hc (sub_nonneg h)) (by ring_in [a, b, c])
theorem mul_le_right {a b c : K} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c :=
  le_cert (mul_nn hc (sub_nonneg h)) (by ring_in [a, b, c])
theorem mul_le_mul {a b c d : K} (h : a ≤ b) (k : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d := le_tr (mul_le_right hc h) (mul_le_left hb k)

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  cases le_total 0 a with
  | inl h => exact mul_nn h h
  | inr h =>
    have h' : 0 ≤ -a := le_cert h (by ring_in [a])
    exact le_cert (mul_nn h' h') (by ring_in [a])

theorem zero_le_one : (0 : K) ≤ 1 := le_cert (sq_nonneg (1 : K)) (by ring_in [])
theorem zero_lt_one : (0 : K) < 1 :=
  lt_of_not_le fun h => zero_ne_one (le_antisymm _ _ zero_le_one h)

theorem ofNat_nonneg (n : Nat) : (0 : K) ≤ ofNat n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [ofNat_succ]; exact add_nn ih zero_le_one

theorem ofNat_le {m n : Nat} (h : m ≤ n) : (ofNat m : K) ≤ ofNat n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ofNat_add]
  exact le_cert (ofNat_nonneg k) (by ring_in [(ofNat m : K), (ofNat k : K)])

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : K) < ofNat n :=
  lt_of_lt_of_le zero_lt_one (ofNat_le (m := 1) h)

theorem ofNat_lt {m n : Nat} (h : m < n) : (ofNat m : K) < ofNat n := by
  refine lt_of_not_le fun q => not_le_of_lt (zero_lt_one (K := K)) ?_
  have : (ofNat (m + 1) : K) ≤ ofNat m := le_tr (ofNat_le h) q
  rw [ofNat_succ] at this
  exact le_cert this (by ring_in [(ofNat m : K)])

theorem ofInt_nonneg {z : Int} (h : 0 ≤ z) : (0 : K) ≤ ofInt z := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact ofNat_nonneg n

theorem mul_eq_zero_left {a b : K} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  have : a * a⁻¹ * b = a⁻¹ * (a * b) := by ring_in [a, b, a⁻¹]
  rwa [h, mul_inv_cancel a ha, one_mul, mul_zero] at this

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine lt_of_not_le fun q => not_le_of_lt hb ?_
  have h0 := le_antisymm _ _ q (mul_nn (le_of_lt ha) (le_of_lt hb))
  exact le_of_eq (mul_eq_zero_left (ne_of_gt ha) h0)

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b :=
  lt_of_lt_of_le ha (le_cert hb (by ring_in [a, b]))

/-- Cancellation of a positive factor. -/
theorem le_of_mul_le_mul_left {a b c : K} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases le_total a b with
  | inl q => exact q
  | inr q =>
    have e := le_antisymm _ _ h (mul_le_left (le_of_lt hc) q)
    have : c * (a - b) = c * a - c * b := by ring_in [a, b, c]
    rw [e, sub_self] at this
    exact le_of_eq (eq_of_sub_eq_zero (mul_eq_zero_left (ne_of_gt hc) this))

theorem nonneg_of_mul_nonneg {a c : K} (hc : 0 < c) (h : 0 ≤ c * a) : 0 ≤ a :=
  le_of_mul_le_mul_left hc (by rw [mul_zero]; exact h)

theorem inv_pos {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  refine lt_of_not_le fun q => ?_
  have h := mul_nn (le_of_lt ha) (le_cert q (by ring_in [a⁻¹]) : 0 ≤ -a⁻¹)
  rw [mul_neg, mul_inv_cancel a (ne_of_gt ha)] at h
  exact not_le_of_lt zero_lt_one (le_cert h (by ring_in []))

theorem div_le_iff {a b c : K} (hb : 0 < b) : a / b ≤ c ↔ a ≤ b * c := by
  have e : b * (a / b) = a := by
    have : b * (a * b⁻¹) = b * b⁻¹ * a := by ring_in [a, b, b⁻¹]
    rw [div_def, this, mul_inv_cancel b (ne_of_gt hb), one_mul]
  constructor
  · intro h; have := mul_le_left (le_of_lt hb) h; rwa [e] at this
  · intro h; apply le_of_mul_le_mul_left hb; rwa [e]

theorem le_div_iff {a b c : K} (hb : 0 < b) : c ≤ a / b ↔ b * c ≤ a := by
  have e : b * (a / b) = a := by
    have : b * (a * b⁻¹) = b * b⁻¹ * a := by ring_in [a, b, b⁻¹]
    rw [div_def, this, mul_inv_cancel b (ne_of_gt hb), one_mul]
  constructor
  · intro h; have := mul_le_left (le_of_lt hb) h; rwa [e] at this
  · intro h; apply le_of_mul_le_mul_left hb; rwa [e]

theorem pow_nonneg {x : K} (h : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nn ih h

theorem pow_pos {x : K} (h : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact mul_pos ih h

theorem one_le_pow {x : K} (h : 1 ≤ x) (n : Nat) : 1 ≤ x ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := mul_le_mul ih h zero_le_one (le_tr zero_le_one ih)
    rwa [mul_one] at this

/-- Powers grow with the exponent once the base is at least one. -/
theorem pow_mono {x : K} (h : 1 ≤ x) {m n : Nat} (hmn : m ≤ n) : x ^ m ≤ x ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  have := mul_le_left (pow_nonneg (le_tr zero_le_one h) m) (one_le_pow h k)
  rwa [mul_one] at this

/-- Powers grow with a nonnegative base. -/
theorem pow_le_pow_left {x y : K} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact mul_le_mul ih h hx (pow_nonneg (le_tr hx h) n)

end Order

end Taletskii
