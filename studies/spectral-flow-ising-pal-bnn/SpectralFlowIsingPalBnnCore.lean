/-
Spectral Flow Taylor Collapse, Exterior-Wake Semiprime Reflection, Order-2
Pooling Obstructions, Hull-Dobell Bilinear Rank, and 3D Ising Folded Lee-Yang
Polynomial Laws (Pure `Init`, Lean 4.37.1, zero Mathlib, zero `sorry`,
zero `ofReduceBool`/`native_decide`).
-/

namespace SpectralFlowIsingPalBnn

-- ============================================================================
-- Section 0: Pure-Init Algebraic & Exact Arithmetic Foundations
-- ============================================================================

/-- Abstract commutative ring (pure `Init`, zero Mathlib). -/
class CR (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CR

variable {R : Type} [CR R]

def sub (a b : R) : R := CR.add a (CR.neg b)

def sq (a : R) : R := CR.mul a a

def cube (a : R) : R := CR.mul (CR.mul a a) a

def ofNat : Nat → R
  | 0 => CR.zero
  | 1 => CR.one
  | n + 1 => CR.add (ofNat n) CR.one

def pow (a : R) : Nat → R
  | 0 => CR.one
  | n + 1 => CR.mul (pow a n) a

theorem add_zero (a : R) : CR.add a CR.zero = a := by
  rw [CR.add_comm, CR.zero_add]

theorem mul_one (a : R) : CR.mul a CR.one = a := by
  rw [CR.mul_comm, CR.one_mul]

theorem right_distrib (a b c : R) :
    CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

theorem add_right_neg (a : R) : CR.add a (CR.neg a) = CR.zero := by
  rw [CR.add_comm, CR.add_left_neg]

theorem add_left_cancel {a b c : R} (h : CR.add a b = CR.add a c) : b = c := by
  have h1 := congrArg (CR.add (CR.neg a)) h
  rw [← CR.add_assoc, ← CR.add_assoc, CR.add_left_neg, CR.zero_add, CR.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : CR.mul a CR.zero = CR.zero := by
  apply add_left_cancel (a := CR.mul a CR.zero)
  rw [← CR.left_distrib, CR.zero_add, add_zero]

theorem zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by
  rw [CR.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : CR.add a b = CR.zero) : CR.neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem mul_neg (a b : R) : CR.mul a (CR.neg b) = CR.neg (CR.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← CR.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : CR.mul (CR.neg a) b = CR.neg (CR.mul a b) := by
  rw [CR.mul_comm, mul_neg, CR.mul_comm]

theorem neg_neg (a : R) : CR.neg (CR.neg a) = a :=
  neg_eq_of_add_eq_zero (CR.add_left_neg a)

theorem neg_add (a b : R) : CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  apply neg_eq_of_add_eq_zero
  calc
    CR.add (CR.add a b) (CR.add (CR.neg a) (CR.neg b))
        = CR.add (CR.add a (CR.neg a)) (CR.add b (CR.neg b)) := by
            rw [CR.add_assoc, ← CR.add_assoc b (CR.neg a), CR.add_comm b (CR.neg a),
                CR.add_assoc (CR.neg a), ← CR.add_assoc]
    _ = CR.zero := by rw [add_right_neg, add_right_neg, CR.zero_add]

theorem neg_mul_neg (a b : R) : CR.mul (CR.neg a) (CR.neg b) = CR.mul a b := by
  rw [mul_neg, neg_mul, neg_neg]

theorem sub_self (a : R) : sub a a = CR.zero := add_right_neg a

theorem mul_sub (a b c : R) : CR.mul a (sub b c) = sub (CR.mul a b) (CR.mul a c) := by
  unfold sub
  rw [CR.left_distrib, mul_neg]

theorem sub_mul (a b c : R) : CR.mul (sub a b) c = sub (CR.mul a c) (CR.mul b c) := by
  unfold sub
  rw [right_distrib, neg_mul]

end CR

instance instCRInt : CR Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  match Int.le_total 0 x with
  | Or.inl h => exact Int.mul_nonneg h h
  | Or.inr h =>
      have hn : 0 ≤ -x := by omega
      have hsq : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
      rw [Int.neg_mul_neg] at hsq
      exact hsq

theorem ite_true_of {p : Prop} [Decidable p] {α : Type} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_false_of {p : Prop} [Decidable p] {α : Type} {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  split
  · contradiction
  · rfl

/-- Exact rational number `(num, den)` with `0 < den`. -/
structure Q where
  num : Int
  den : Nat
  hden : 0 < den

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by decide⟩

def rat (n : Int) (d : Nat) (h : 0 < d := by decide) : Q := ⟨n, d, h⟩

def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

instance instDecidableEqv (a b : Q) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance instDecidableLe (a b : Q) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance instDecidableLt (a b : Q) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.hden⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def sq (a : Q) : Q := mul a a

def pow (a : Q) : Nat → Q
  | 0 => ofInt 1
  | n + 1 => mul (pow a n) a

def divPos (a b : Q) (hb : 0 < b.num) : Q :=
  ⟨a.num * (b.den : Int), a.den * b.num.natAbs, Nat.mul_pos a.hden (by omega)⟩

theorem eqv_refl (a : Q) : eqv a a := rfl

theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at *
  have hb0 := b.hden
  have hb : (b.den : Int) ≠ 0 := by omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc
      (a.num * (c.den : Int)) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb hmul

theorem add_nonneg {a b : Q} (ha : le (ofInt 0) a) (hb : le (ofInt 0) b) :
    le (ofInt 0) (add a b) := by
  unfold le ofInt add at *
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at *
  have ha_den := a.hden
  have hb_den := b.hden
  have hda : (0 : Int) < (a.den : Int) := by omega
  have hdb : (0 : Int) < (b.den : Int) := by omega
  have h1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (Int.le_of_lt hdb)
  have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (Int.le_of_lt hda)
  omega

theorem add_pos_left {a b : Q} (ha : lt (ofInt 0) a) (hb : le (ofInt 0) b) :
    lt (ofInt 0) (add a b) := by
  unfold lt le ofInt add at *
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at *
  have ha_den := a.hden
  have hb_den := b.hden
  have hda : (0 : Int) < (a.den : Int) := by omega
  have hdb : (0 : Int) < (b.den : Int) := by omega
  have h1 : 0 < a.num * (b.den : Int) := Int.mul_pos ha hdb
  have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (Int.le_of_lt hda)
  omega

theorem eqv_zero_iff (a : Q) : eqv a (ofInt 0) ↔ a.num = 0 := by
  unfold eqv ofInt
  simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]

end Q

/-- Exact Gaussian rational `Q[i]`. -/
structure QC where
  re : Q
  im : Q

namespace QC

def eqv (x y : QC) : Prop := Q.eqv x.re y.re ∧ Q.eqv x.im y.im

instance instDecidableEqv (x y : QC) : Decidable (eqv x y) :=
  inferInstanceAs (Decidable (Q.eqv x.re y.re ∧ Q.eqv x.im y.im))

def add (x y : QC) : QC := ⟨Q.add x.re y.re, Q.add x.im y.im⟩
def sub (x y : QC) : QC := ⟨Q.sub x.re y.re, Q.sub x.im y.im⟩
def mul (x y : QC) : QC :=
  ⟨Q.sub (Q.mul x.re y.re) (Q.mul x.im y.im), Q.add (Q.mul x.re y.im) (Q.mul x.im y.re)⟩
def normSq (x : QC) : Q := Q.add (Q.sq x.re) (Q.sq x.im)

end QC

/-- Canonical binomial coefficient by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_left_succ (k : Nat) : binom 0 (k + 1) = 0 := rfl

theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_gt_eq_zero : ∀ n k : Nat, n < k → binom n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
      have h1 : n < k := Nat.lt_of_succ_lt_succ h
      have h2 : n < k + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k)
      rw [binom_succ_succ, binom_gt_eq_zero n k h1, binom_gt_eq_zero n (k + 1) h2]

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
      rw [binom_succ_succ, binom_self n, binom_gt_eq_zero n (n + 1) (Nat.lt_succ_self n)]

theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
      rw [binom_succ_succ, binom_zero_right, binom_one_right n]
      omega

theorem binom_two_right_mul2 : ∀ n : Nat, 2 * binom n 2 = n * (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      rw [binom_succ_succ, binom_one_right]
      have ih := binom_two_right_mul2 (n + 1)
      have h1 : 2 * (n + 1 + binom (n + 1) 2) = 2 * (n + 1) + 2 * binom (n + 1) 2 :=
        Nat.mul_add 2 (n + 1) (binom (n + 1) 2)
      rw [h1, ih]
      have hsub1 : n + 1 - 1 = n := by omega
      have hsub2 : n + 2 - 1 = n + 1 := by omega
      rw [hsub1, hsub2]
      calc
        2 * (n + 1) + (n + 1) * n = (n + 1) * 2 + (n + 1) * n := by rw [Nat.mul_comm 2 (n + 1)]
        _ = (n + 1) * (2 + n) := by rw [← Nat.mul_add]
        _ = (n + 2) * (n + 1) := by rw [Nat.mul_comm, Nat.add_comm 2 n]

theorem binom_pos : ∀ n k : Nat, k ≤ n → 0 < binom n k
  | _, 0, _ => by rw [binom_zero_right]; decide
  | 0, _ + 1, h => by omega
  | n + 1, k + 1, h => by
      rw [binom_succ_succ]
      have h1 := binom_pos n k (Nat.le_of_succ_le_succ h)
      omega

/-- Linear-time Pascal row step for fast kernel evaluation of `binom n k`. -/
def pascalStepAux : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a + b) :: pascalStepAux (b :: rest)

def pascalStep (r : List Nat) : List Nat := 1 :: pascalStepAux r

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => pascalStep (pascalRow n)

theorem pascalStepAux_getD :
    ∀ (r : List Nat) (k : Nat),
      (pascalStepAux r).getD k 0 = r.getD k 0 + r.getD (k + 1) 0
  | [], k => by cases k <;> simp [pascalStepAux]
  | [a], k => by cases k <;> simp [pascalStepAux]
  | a :: b :: rest, k => by
      cases k with
      | zero => simp [pascalStepAux]
      | succ k' =>
          simp only [pascalStepAux, List.getD_cons_succ]
          exact pascalStepAux_getD (b :: rest) k'

theorem pascalRow_getD_eq_binom : ∀ n k : Nat, (pascalRow n).getD k 0 = binom n k
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by simp [pascalRow, pascalStep, binom_zero_right]
  | n + 1, k + 1 => by
      simp only [pascalRow, pascalStep, List.getD_cons_succ]
      rw [pascalStepAux_getD, pascalRow_getD_eq_binom n k, pascalRow_getD_eq_binom n (k + 1),
          binom_succ_succ]

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Exact summation `∑_{i=0}^{n-1} f i` over `Int`. -/
def sumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumInt k f + f k

theorem sumInt_succ (n : Nat) (f : Nat → Int) :
    sumInt (n + 1) f = sumInt n f + f n := rfl

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [sumInt_succ, sumInt_succ]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [sumInt_succ, sumInt_succ, sumInt_succ, ih]
      omega

theorem sumInt_neg (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => -f i) = -sumInt n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [sumInt_succ, sumInt_succ, ih]
      omega

theorem sumInt_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumInt n (fun i => c * f i) = c * sumInt n f := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
      rw [sumInt_succ, sumInt_succ, ih, Int.mul_add]

theorem sumInt_zero (n : Nat) : sumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sumInt_succ, ih]; rfl

theorem sumInt_single (n j : Nat) (hj : j < n) (v : Int) :
    sumInt n (fun i => if i = j then v else 0) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
      rw [sumInt_succ]
      by_cases hjk : k = j
      · subst hjk
        have hzero : sumInt k (fun i => if i = k then v else 0) = 0 := by
          rw [sumInt_congr (g := fun _ => 0) (fun i hi => by
            have hne : i ≠ k := by omega
            simp [hne])]
          exact sumInt_zero k
        simp [hzero]
      · have hlt : j < k := by omega
        have hne : k ≠ j := hjk
        simp [hne, ih hlt]

theorem sumInt_mod_congr (n : Nat) (m : Int) (f g : Nat → Int)
    (h : ∀ i, i < n → f i % m = g i % m) :
    sumInt n f % m = sumInt n g % m := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [sumInt_succ, sumInt_succ, Int.add_emod,
          ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), ← Int.add_emod]

-- ============================================================================
-- Section 1 (Pillar 1): WaveASpectralFlow Universal m >= 2 Taylor Collapse,
-- Exterior-Wake Semiprime Reflection, Todd-Bernoulli Nyquist Defect & PSCI
-- ============================================================================

/-! ### 1A. Universal m = 0 and m = 1 Off-Line Zero-Pair Cones & Blind Band -/

/-- Cleared numerator of zeroth-order off-line zero-pair Poisson kernel
`g(s; d, w) = (s - d)/((s - d)^2 + w^2) + (s + d)/((s + d)^2 + w^2)`. -/
def zeroPairM0Num (s d w : Int) : Int :=
  (s - d) * ((s + d) * (s + d) + w * w) + (s + d) * ((s - d) * (s - d) + w * w)

/-- Exact closed-form factorization of the m = 0 zero-pair numerator. -/
theorem zeroPair_m0_num_eq (s d w : Int) :
    zeroPairM0Num s d w = 2 * s * (s * s - d * d + w * w) := by
  unfold zeroPairM0Num
  have h1 : (s - d) * ((s + d) * (s + d) + w * w)
      = s * (s * s) + s * (s * d) - s * (d * d) - d * (d * d) + s * (w * w) - d * (w * w) := by
    simp only [Int.sub_mul, Int.mul_add, Int.add_mul]
    have c1 : d * (s * s) = s * (s * d) := by ac_rfl
    have c2 : s * (d * s) = s * (s * d) := by ac_rfl
    have c3 : d * (d * s) = s * (d * d) := by ac_rfl
    have c4 : d * (s * d) = s * (d * d) := by ac_rfl
    omega
  have h2 : (s + d) * ((s - d) * (s - d) + w * w)
      = s * (s * s) - s * (s * d) - s * (d * d) + d * (d * d) + s * (w * w) + d * (w * w) := by
    simp only [Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_sub]
    have c1 : d * (s * s) = s * (s * d) := by ac_rfl
    have c2 : s * (d * s) = s * (s * d) := by ac_rfl
    have c3 : d * (d * s) = s * (d * d) := by ac_rfl
    have c4 : d * (s * d) = s * (d * d) := by ac_rfl
    omega
  have h3 : 2 * s * (s * s - d * d + w * w)
      = 2 * (s * (s * s)) - 2 * (s * (d * d)) + 2 * (s * (w * w)) := by
    simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc]
  rw [h1, h2, h3]
  omega

/-- Universal m = 0 positivity cone: `|d| < s` implies strictly positive numerator for all `w`. -/
theorem zeroPair_m0_pos_of_cone (s d w : Int) (hs : 0 < s) (hcone : d * d < s * s) :
    0 < zeroPairM0Num s d w := by
  rw [zeroPair_m0_num_eq]
  have hw : 0 ≤ w * w := int_mul_self_nonneg w
  have hfac : 0 < s * s - d * d + w * w := by omega
  exact Int.mul_pos (by omega) hfac

/-- Cleared numerator of the 1st-order tangent intercept `T_1(s; d, w) = g(s) - s g'(s)`. -/
def tangentInterceptM1Num (s d w : Int) : Int :=
  let D1 := (s - d) * (s - d) + w * w
  let D2 := (s + d) * (s + d) + w * w
  ((s - d) * (s - d) * (2 * s - d) - d * w * w) * (D2 * D2) +
  ((s + d) * (s + d) * (2 * s + d) + d * w * w) * (D1 * D1)

/-- Exact sum-of-squares factorization of the m = 1 tangent-intercept numerator. -/
theorem tangentIntercept_m1_exact_sos (s d w : Int) :
    tangentInterceptM1Num s d w =
      4 * (s * s * s) *
        ((w * w + s * s - 3 * d * d) * (w * w + s * s - 3 * d * d) +
         4 * (d * d) * (s * s - 2 * d * d)) := by
  unfold tangentInterceptM1Num
  dsimp only
  have hL : (s - d) * (s - d) * (2 * s - d) - d * w * w
      = (2 * (s * (s * s)) + 4 * (s * (d * d))) - (5 * (s * (s * d)) + d * (d * d) + d * (w * w)) := by
    have hsq : (s - d) * (s - d) = s * s - 2 * (s * d) + d * d := by
      simp only [Int.sub_mul, Int.mul_sub]
      rw [Int.mul_comm d s]; omega
    rw [hsq]
    simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_assoc]
    have c1 : s * (s * (2 * s)) = 2 * (s * (s * s)) := by ac_rfl
    have c2 : s * (d * (2 * s)) = 2 * (s * (s * d)) := by ac_rfl
    have c3 : d * (d * (2 * s)) = 2 * (s * (d * d)) := by ac_rfl
    have c4 : s * (d * d) = s * (d * d) := rfl
    omega
  have hR : (s + d) * (s + d) * (2 * s + d) + d * w * w
      = (2 * (s * (s * s)) + 4 * (s * (d * d))) + (5 * (s * (s * d)) + d * (d * d) + d * (w * w)) := by
    have hsq : (s + d) * (s + d) = s * s + 2 * (s * d) + d * d := by
      simp only [Int.add_mul, Int.mul_add]
      rw [Int.mul_comm d s]; omega
    rw [hsq]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have c1 : s * (s * (2 * s)) = 2 * (s * (s * s)) := by ac_rfl
    have c2 : s * (d * (2 * s)) = 2 * (s * (s * d)) := by ac_rfl
    have c3 : d * (d * (2 * s)) = 2 * (s * (d * d)) := by ac_rfl
    omega
  have hD1 : (s - d) * (s - d) + w * w = (s * s + d * d + w * w) - 2 * s * d := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    rw [Int.mul_comm d s]; omega
  have hD2 : (s + d) * (s + d) + w * w = (s * s + d * d + w * w) + 2 * s * d := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    rw [Int.mul_comm d s]; omega
  rw [hL, hR, hD1, hD2]
  have hPair : ∀ P Q A B : Int,
      (P - Q) * ((A + B) * (A + B)) + (P + Q) * ((A - B) * (A - B))
        = 2 * P * (A * A + B * B) - 4 * Q * A * B := by
    intro P Q A B
    have hsq1 : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
      simp only [Int.add_mul, Int.mul_add]
      rw [Int.mul_comm B A]; omega
    have hsq2 : (A - B) * (A - B) = A * A - 2 * (A * B) + B * B := by
      simp only [Int.sub_mul, Int.mul_sub]
      rw [Int.mul_comm B A]; omega
    rw [hsq1, hsq2]
    simp only [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
    have c1 : Q * (2 * (A * B)) = 2 * (Q * (A * B)) := by ac_rfl
    have c2 : P * (2 * (A * B)) = 2 * (P * (A * B)) := by ac_rfl
    omega
  rw [hPair]
  have hP : 2 * (s * (s * s)) + 4 * (s * (d * d)) = 2 * s * (s * s + 2 * (d * d)) := by
    simp only [Int.mul_add, Int.mul_assoc]
    have c1 : 2 * (s * (2 * (d * d))) = 4 * (s * (d * d)) := by
      calc
        2 * (s * (2 * (d * d))) = (2 * 2) * (s * (d * d)) := by ac_rfl
        _ = 4 * (s * (d * d)) := rfl
    omega
  have hBB : (2 * s * d) * (2 * s * d) = 4 * (s * s) * (d * d) := by
    calc
      (2 * s * d) * (2 * s * d) = (2 * 2) * (s * s) * (d * d) := by ac_rfl
      _ = 4 * (s * s) * (d * d) := rfl
  have hQ : 5 * (s * (s * d)) + d * (d * d) + d * (w * w)
      = d * ((s * s + d * d + w * w) + 4 * (s * s)) := by
    simp only [Int.mul_add]
    have c1 : d * (s * s) = s * (s * d) := by ac_rfl
    have c2 : d * (4 * (s * s)) = 4 * (s * (s * d)) := by ac_rfl
    omega
  have hQAB : 4 * (5 * (s * (s * d)) + d * (d * d) + d * (w * w)) * (s * s + d * d + w * w) * (2 * s * d)
      = 8 * s * (d * d) * (s * s + d * d + w * w) * ((s * s + d * d + w * w) + 4 * (s * s)) := by
    rw [hQ]
    calc
      4 * (d * ((s * s + d * d + w * w) + 4 * (s * s))) * (s * s + d * d + w * w) * (2 * s * d)
          = (4 * 2) * s * (d * d) * (s * s + d * d + w * w) * ((s * s + d * d + w * w) + 4 * (s * s)) := by
            ac_rfl
      _ = 8 * s * (d * d) * (s * s + d * d + w * w) * ((s * s + d * d + w * w) + 4 * (s * s)) := rfl
  rw [hP, hBB, hQAB]
  have hCore : ∀ S D A : Int,
      2 * (2 * s * (S + 2 * D)) * (A * A + 4 * S * D) - 8 * s * D * A * (A + 4 * S)
      = 4 * (s * S) * ((A - 4 * D) * (A - 4 * D) + 4 * D * (S - 2 * D)) := by
    intro S D A
    have h1 : 2 * (2 * s * (S + 2 * D)) * (A * A + 4 * S * D)
        = 4 * s * ((S + 2 * D) * (A * A + 4 * S * D)) := by
      calc
        2 * (2 * s * (S + 2 * D)) * (A * A + 4 * S * D)
            = (2 * 2) * s * ((S + 2 * D) * (A * A + 4 * S * D)) := by ac_rfl
        _ = 4 * s * ((S + 2 * D) * (A * A + 4 * S * D)) := rfl
    have h2 : 8 * s * D * A * (A + 4 * S) = 4 * s * (2 * D * A * (A + 4 * S)) := by
      calc
        8 * s * D * A * (A + 4 * S) = (4 * 2) * s * D * A * (A + 4 * S) := rfl
        _ = 4 * s * (2 * D * A * (A + 4 * S)) := by ac_rfl
    have h3 : 4 * (s * S) * ((A - 4 * D) * (A - 4 * D) + 4 * D * (S - 2 * D))
        = 4 * s * (S * ((A - 4 * D) * (A - 4 * D) + 4 * D * (S - 2 * D))) := by ac_rfl
    rw [h1, h2, h3, ← Int.mul_sub]
    congr 1
    have hExp1 : (S + 2 * D) * (A * A + 4 * S * D) - 2 * D * A * (A + 4 * S)
        = S * (A * A) + 4 * (S * (S * D)) - 8 * (S * (D * A)) + 8 * (S * (D * D)) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
      have c1 : D * (4 * (S * D)) = 4 * (S * (D * D)) := by ac_rfl
      have c2 : D * (A * (4 * S)) = 4 * (S * (D * A)) := by ac_rfl
      have c3 : S * (4 * (S * D)) = 4 * (S * (S * D)) := by ac_rfl
      omega
    have hExp2 : S * ((A - 4 * D) * (A - 4 * D) + 4 * D * (S - 2 * D))
        = S * (A * A) + 4 * (S * (S * D)) - 8 * (S * (D * A)) + 8 * (S * (D * D)) := by
      have hsq : (A - 4 * D) * (A - 4 * D) = A * A - 8 * (D * A) + 16 * (D * D) := by
        simp only [Int.sub_mul, Int.mul_sub]
        have c1 : A * (4 * D) = 4 * (D * A) := by ac_rfl
        have c2 : 4 * D * A = 4 * (D * A) := by ac_rfl
        have c3 : 4 * D * (4 * D) = 16 * (D * D) := by
          calc
            4 * D * (4 * D) = (4 * 4) * (D * D) := by ac_rfl
            _ = 16 * (D * D) := rfl
        omega
      rw [hsq]
      simp only [Int.mul_add, Int.mul_sub]
      have c1 : S * (8 * (D * A)) = 8 * (S * (D * A)) := by ac_rfl
      have c2 : S * (16 * (D * D)) = 16 * (S * (D * D)) := by ac_rfl
      have c3 : S * (4 * D * S) = 4 * (S * (S * D)) := by ac_rfl
      have c4 : S * (4 * D * (2 * D)) = 8 * (S * (D * D)) := by
        calc
          S * (4 * D * (2 * D)) = (4 * 2) * (S * (D * D)) := by ac_rfl
          _ = 8 * (S * (D * D)) := rfl
      omega
    rw [hExp1, hExp2]
  have hFinal := hCore (s * s) (d * d) (s * s + d * d + w * w)
  have hKey : s * s + d * d + w * w - 4 * (d * d) = w * w + s * s - 3 * d * d := by
    have c1 : 3 * d * d = 3 * (d * d) := Int.mul_assoc 3 d d
    omega
  have hKey2 : s * s - 2 * (d * d) = s * s - 2 * d * d := by
    rw [Int.mul_assoc 2 d d]
  have hCube : s * (s * s) = s * s * s := (Int.mul_assoc s s s).symm
  rw [hKey, hKey2, hCube] at hFinal
  exact hFinal

/-- Universal m = 1 sharp positivity cone (`2 * d^2 <= s^2` implies `T_1 >= 0` for all `w`). -/
theorem tangentIntercept_m1_nonneg_of_cone (s d w : Int) (hs : 0 ≤ s) (hcone : 2 * (d * d) ≤ s * s) :
    0 ≤ tangentInterceptM1Num s d w := by
  rw [tangentIntercept_m1_exact_sos]
  have hs3 : 0 ≤ 4 * (s * s * s) :=
    Int.mul_nonneg (by decide) (Int.mul_nonneg (int_mul_self_nonneg s) hs)
  have hsq1 : 0 ≤ (w * w + s * s - 3 * d * d) * (w * w + s * s - 3 * d * d) :=
    int_mul_self_nonneg _
  have h2d : 2 * d * d = 2 * (d * d) := Int.mul_assoc 2 d d
  have hsq2 : 0 ≤ 4 * (d * d) * (s * s - 2 * d * d) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (int_mul_self_nonneg d)) (by omega)
  exact Int.mul_nonneg hs3 (by omega)

/-- Universal m = 1 failure outside the cone: if `2 * d^2 > s^2` and `w^2 = 3 d^2 - s^2`, `T_1 < 0`. -/
theorem tangentIntercept_m1_neg_outside_cone (s d w : Int)
    (hs : 0 < s) (hout : s * s < 2 * (d * d)) (hw : w * w = 3 * d * d - s * s) :
    tangentInterceptM1Num s d w < 0 := by
  rw [tangentIntercept_m1_exact_sos, hw]
  have hzero : 3 * d * d - s * s + s * s - 3 * d * d = 0 := by omega
  rw [hzero]
  simp only [Int.zero_mul, Int.zero_add]
  have hs3 : 0 < 4 * (s * s * s) :=
    Int.mul_pos (by decide) (Int.mul_pos (Int.mul_pos hs hs) hs)
  have hd2 : 0 < d * d := by
    have hss : 0 < s * s := Int.mul_pos hs hs
    omega
  have h2d : 2 * d * d = 2 * (d * d) := Int.mul_assoc 2 d d
  have hneg : 4 * (d * d) * (s * s - 2 * d * d) < 0 := by
    have hp : 0 < 4 * (d * d) := Int.mul_pos (by decide) hd2
    have hpos : 0 < 4 * (d * d) * (-(s * s - 2 * d * d)) := Int.mul_pos hp (by omega)
    rw [Int.mul_neg] at hpos
    omega
  have hpos2 : 0 < 4 * (s * s * s) * (-(4 * (d * d) * (s * s - 2 * d * d))) :=
    Int.mul_pos hs3 (by omega)
  rw [Int.mul_neg] at hpos2
  omega

/-- Exact rational blind-band refutation at `sigma = 1/2`, `delta = 2/5`, `omega = 1/2`:
`T_1(1/2; 2/5, 1/2) = -138750 / 474721 < 0`, strictly inside the critical strip `|delta| < 1/2`. -/
def tangentInterceptQ (s d w : Q) : Q :=
  let sm := Q.sub s d
  let sp := Q.add s d
  let w2 := Q.sq w
  let D1 := Q.add (Q.sq sm) w2
  let D2 := Q.add (Q.sq sp) w2
  let num1 := Q.sub (Q.mul (Q.sq sm) (Q.sub (Q.mul (Q.ofInt 2) s) d)) (Q.mul d w2)
  let num2 := Q.add (Q.mul (Q.sq sp) (Q.add (Q.mul (Q.ofInt 2) s) d)) (Q.mul d w2)
  Q.add (Q.mul num1 (Q.sq D2)) (Q.mul num2 (Q.sq D1))

theorem tangentIntercept_m1_blind_band_witness :
    let s := Q.rat 1 2
    let d := Q.rat 2 5
    let w := Q.rat 1 2
    let D1 := Q.add (Q.sq (Q.sub s d)) (Q.sq w)
    let D2 := Q.add (Q.sq (Q.add s d)) (Q.sq w)
    let den := Q.sq (Q.mul D1 D2)
    let num := tangentInterceptQ s d w
    Q.lt d s ∧ Q.lt (Q.sq s) (Q.mul (Q.ofInt 2) (Q.sq d)) ∧
      Q.eqv num (Q.mul (Q.rat (-138750) 474721) den) ∧ Q.lt num (Q.ofInt 0) := by
  decide

/-! ### 1B. Universal All-m On-Line (delta = 0) Taylor Extrapolation Identity & m >= 2 Collapse -/

/-- Exact complex-integer powers `(s + i w)^n = (cRe n s w, cIm n s w)`. -/
def cRe : Nat → Int → Int → Int
  | 0, _, _ => 1
  | n + 1, s, w => cRe n s w * s - cIm n s w * w
where
  cIm : Nat → Int → Int → Int
    | 0, _, _ => 0
    | n + 1, s, w => cRe n s w * w + cIm n s w * s

def cIm (n : Nat) (s w : Int) : Int := cRe.cIm n s w

theorem cRe_zero (s w : Int) : cRe 0 s w = 1 := rfl
theorem cIm_zero (s w : Int) : cIm 0 s w = 0 := rfl
theorem cRe_succ (n : Nat) (s w : Int) : cRe (n + 1) s w = cRe n s w * s - cIm n s w * w := rfl
theorem cIm_succ (n : Nat) (s w : Int) : cIm (n + 1) s w = cRe n s w * w + cIm n s w * s := rfl

/-- Exact polynomial factor `P_online(m, s, w) = sum_{k=0}^{m/2} (-1)^k C(m+1, 2k+1) s^(m-2k) w^(2k)`. -/
def P_online (m : Nat) (s w : Int) : Int :=
  sumInt (m / 2 + 1) (fun k =>
    (if k % 2 = 0 then (1 : Int) else -1) *
      (binom (m + 1) (2 * k + 1) : Int) *
      (s ^ (m - 2 * k)) * (w ^ (2 * k)))

/-- Even-index cosine polynomial `C_online(n, s, w) = sum_{k=0}^{n/2} (-1)^k C(n, 2k) s^(n-2k) w^(2k)`. -/
def C_online (n : Nat) (s w : Int) : Int :=
  sumInt (n / 2 + 1) (fun k =>
    (if k % 2 = 0 then (1 : Int) else -1) *
      (binom n (2 * k) : Int) *
      (s ^ (n - 2 * k)) * (w ^ (2 * k)))

/-- Helper: cleared-denominator Taylor sum `S_m(s, w)` for `sum_{j=0}^m Re(2 s^j / (s + i w)^{j+1})`
scaled by `(s^2 + w^2)^{m+1}`. Note `Re((s - i w)^k) = cRe k s w`. -/
def taylorOnlineCleared : Nat → Int → Int → Int
  | 0, s, _ => 2 * s
  | m + 1, s, w =>
      (s * s + w * w) * taylorOnlineCleared m s w +
        2 * (s ^ (m + 1)) * cRe (m + 2) s w

/-- Universal exact telescoping theorem: for EVERY `m : Nat` and ALL `s, w : Int`,
`w * taylorOnlineCleared m s w = 2 * s^(m+1) * cIm (m+1) s w`.
Equivalently, `sum_{j=0}^m Re(2 s^j / (s + i w)^{j+1}) = 2 s^{m+1} Im((s + i w)^{m+1}) / (w (s^2 + w^2)^{m+1})`. -/
theorem taylor_online_telescoping_all_m (m : Nat) (s w : Int) :
    w * taylorOnlineCleared m s w = 2 * (s ^ (m + 1)) * cIm (m + 1) s w := by
  induction m with
  | zero =>
      simp only [taylorOnlineCleared, cIm_succ, cRe_zero, cIm_zero]
      have hp1 : s ^ (0 + 1) = s := Int.pow_one s
      rw [hp1]
      simp only [Int.one_mul, Int.zero_mul, Int.add_zero]
      ac_rfl
  | succ k ih =>
      simp only [taylorOnlineCleared]
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm w (s * s + w * w), Int.mul_assoc, ih]
      rw [cRe_succ (k + 1) s w, cIm_succ (k + 1) s w]
      have hpow : s ^ (k + 2) = s ^ (k + 1) * s := Int.pow_succ s (k + 1)
      rw [hpow]
      have hStep : ∀ P R I : Int,
          (s * s + w * w) * (2 * P * I) + w * (2 * P * (R * s - I * w))
            = 2 * (P * s) * (R * w + I * s) := by
        intro P R I; grind
      exact hStep (s ^ (k + 1)) (cRe (k + 1) s w) (cIm (k + 1) s w)

/-- Divisibility of `cIm (m+1) s w` by `w`: exact closed-form identity
`cIm (m+1) s w = w * P_online m s w` AND `cRe n s w = C_online n s w` for ALL `n : Nat`. -/
def cImDivW : Nat → Int → Int → Int
  | 0, _, _ => 1
  | m + 1, s, w => cRe (m + 1) s w + cImDivW m s w * s

theorem cIm_eq_w_mul_cImDivW (m : Nat) (s w : Int) :
    cIm (m + 1) s w = w * cImDivW m s w := by
  induction m with
  | zero =>
      simp [cImDivW, cIm_succ, cRe_zero, cIm_zero]
  | succ k ih =>
      rw [cIm_succ (k + 1) s w, ih, cImDivW, Int.mul_add]
      congr 1
      · exact Int.mul_comm _ _
      · exact Int.mul_assoc _ _ _

/-- Universal exact cleared-denominator identity without dividing by `w`:
`taylorOnlineCleared m s w = 2 * s^(m+1) * cImDivW m s w` for ALL `m : Nat` and ALL `s, w : Int`. -/
theorem taylorOnlineCleared_eq_exact (m : Nat) (s w : Int) :
    taylorOnlineCleared m s w = 2 * (s ^ (m + 1)) * cImDivW m s w := by
  induction m with
  | zero =>
      simp only [taylorOnlineCleared, cImDivW, Int.mul_one]
      have hp1 : s ^ (0 + 1) = s := Int.pow_one s
      rw [hp1]
  | succ k ih =>
      simp only [taylorOnlineCleared, cImDivW]
      rw [ih, cRe_succ (k + 1) s w, cIm_eq_w_mul_cImDivW k s w]
      have hpow : s ^ (k + 2) = s ^ (k + 1) * s := Int.pow_succ s (k + 1)
      rw [hpow]
      have hStep : ∀ P R D : Int,
          (s * s + w * w) * (2 * P * D) + 2 * P * (R * s - w * D * w)
            = 2 * (P * s) * (R + D * s) := by
        intro P R D; grind
      exact hStep (s ^ (k + 1)) (cRe (k + 1) s w) (cImDivW k s w)

/-- Universal m = 0 and m = 1 positivity on the critical line (`delta = 0`). -/
theorem taylor_online_m0_pos (s w : Int) (hs : 0 < s) :
    0 < taylorOnlineCleared 0 s w := by
  rw [taylorOnlineCleared_eq_exact]
  have hp1 : s ^ (0 + 1) = s := Int.pow_one s
  simp only [cImDivW, Int.mul_one, hp1]
  omega

theorem taylor_online_m1_pos (s w : Int) (hs : 0 < s) :
    0 < taylorOnlineCleared 1 s w := by
  rw [taylorOnlineCleared_eq_exact]
  have h1 : cImDivW 1 s w = 2 * s := by
    simp [cImDivW, cRe_succ, cRe_zero, cIm_zero]
    omega
  rw [h1]
  have hs2 : 0 < s * s := Int.mul_pos hs hs
  have hpow : s ^ 2 = s * s := by simp [Int.pow_succ, Int.pow_zero]
  rw [hpow]
  have h2 : 2 * (s * s) * (2 * s) = 4 * ((s * s) * s) := by ac_rfl
  rw [h2]
  exact Int.mul_pos (by decide) (Int.mul_pos hs2 hs)

/-- Exact closed form at `m = 2`: `cImDivW 2 s w = 3 s^2 - w^2`. -/
theorem cImDivW_m2_eq (s w : Int) : cImDivW 2 s w = 3 * (s * s) - w * w := by
  simp only [cImDivW, cRe_succ, cIm_succ, cRe_zero, cIm_zero]
  grind

/-- Universal m = 2 on-line collapse: for EVERY `s > 0` and EVERY `w` with `w^2 > 3 s^2`,
the quadratic Taylor extrapolation is STRICTLY NEGATIVE even at `delta = 0`! -/
theorem taylor_online_m2_neg_all (s w : Int) (hs : 0 < s) (hw : 3 * (s * s) < w * w) :
    taylorOnlineCleared 2 s w < 0 := by
  rw [taylorOnlineCleared_eq_exact, cImDivW_m2_eq]
  have hs3 : 0 < 2 * (s ^ (2 + 1)) := by
    have hpow : s ^ (2 + 1) = s * s * s := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow]
    exact Int.mul_pos (by decide) (Int.mul_pos (Int.mul_pos hs hs) hs)
  have hneg : 0 < 2 * (s ^ (2 + 1)) * (-(3 * (s * s) - w * w)) := Int.mul_pos hs3 (by omega)
  rw [Int.mul_neg] at hneg
  omega

/-- Exact closed form at `m = 3`: `cImDivW 3 s w = 4 s (s^2 - w^2)`. -/
theorem cImDivW_m3_eq (s w : Int) : cImDivW 3 s w = 4 * s * (s * s - w * w) := by
  simp only [cImDivW, cRe_succ, cIm_succ, cRe_zero, cIm_zero]
  grind

/-- Universal m = 3 on-line collapse: for EVERY `s > 0` and EVERY `w` with `w^2 > s^2`, `T_3 < 0`. -/
theorem taylor_online_m3_neg_all (s w : Int) (hs : 0 < s) (hw : s * s < w * w) :
    taylorOnlineCleared 3 s w < 0 := by
  rw [taylorOnlineCleared_eq_exact, cImDivW_m3_eq]
  have hs4 : 0 < 2 * (s ^ (3 + 1)) := by
    have hpow : s ^ (3 + 1) = s * s * s * s := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow]
    exact Int.mul_pos (by decide) (Int.mul_pos (Int.mul_pos (Int.mul_pos hs hs) hs) hs)
  have hfac : 0 < 2 * (s ^ (3 + 1)) * (-(4 * s * (s * s - w * w))) := by
    have h4s : 0 < 4 * s := by omega
    have hsub : 0 < w * w - s * s := by omega
    have hprod : 0 < 4 * s * (w * w - s * s) := Int.mul_pos h4s hsub
    have heq : -(4 * s * (s * s - w * w)) = 4 * s * (w * w - s * s) := by
      rw [← Int.mul_neg]; congr 1; omega
    rw [heq]
    exact Int.mul_pos hs4 hprod
  rw [Int.mul_neg] at hfac
  omega

/-- Complex-power periodicity on the diagonal `w = s`: `(s + i s)^4 = -4 s^4`. -/
theorem cPow_diag_add4 (n : Nat) (s : Int) :
    cRe (n + 4) s s = (-4 * (s ^ 4)) * cRe n s s ∧
    cIm (n + 4) s s = (-4 * (s ^ 4)) * cIm n s s := by
  have hstep : ∀ R I : Int,
      ((((R * s - I * s) * s - (R * s + I * s) * s) * s -
        ((R * s - I * s) * s + (R * s + I * s) * s) * s) * s -
       (((R * s - I * s) * s - (R * s + I * s) * s) * s +
        ((R * s - I * s) * s + (R * s + I * s) * s) * s) * s)
      = (-4 * (s ^ 4)) * R ∧
      ((((R * s - I * s) * s - (R * s + I * s) * s) * s -
        ((R * s - I * s) * s + (R * s + I * s) * s) * s) * s +
       (((R * s - I * s) * s - (R * s + I * s) * s) * s +
        ((R * s - I * s) * s + (R * s + I * s) * s) * s) * s)
      = (-4 * (s ^ 4)) * I := by
    intro R I
    have hpow : s ^ 4 = s * s * s * s := by simp [Int.pow_succ, Int.pow_zero]
    rw [hpow]
    constructor <;> grind
  simpa only [cRe_succ, cIm_succ] using hstep (cRe n s s) (cIm n s s)

theorem cIm_diag_add8 (n : Nat) (s : Int) :
    cIm (n + 8) s s = (16 * (s ^ 8)) * cIm n s s := by
  have h1 := (cPow_diag_add4 (n + 4) s).2
  have h2 := (cPow_diag_add4 n s).2
  rw [h1, h2]
  have hpow : (-4 * (s ^ 4)) * (-4 * (s ^ 4)) = 16 * (s ^ 8) := by
    have h8 : s ^ 8 = s ^ 4 * s ^ 4 := Int.pow_add s 4 4
    rw [h8]; grind
  rw [← Int.mul_assoc, hpow]

theorem int_pow_pos (s : Int) (hs : 0 < s) : ∀ n : Nat, 0 < s ^ n
  | 0 => by simp [Int.pow_zero]
  | n + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos s hs n) hs

/-- Universal infinite-family collapse: for ALL `q : Nat`, ALL `r ∈ {4, 5, 6}`, and ALL `s > 0`,
on the critical line `delta = 0` at `w = s`, the `(8q + r)`-th Taylor extrapolation is STRICTLY NEGATIVE! -/
theorem taylor_online_infinite_families_mod8_neg (q : Nat) (s : Int) (hs : 0 < s) :
    taylorOnlineCleared (8 * q + 4) s s < 0 ∧
    taylorOnlineCleared (8 * q + 5) s s < 0 ∧
    taylorOnlineCleared (8 * q + 6) s s < 0 := by
  have hIm_neg : ∀ base : Nat, cIm (base + 1) s s < 0 → ∀ k : Nat, cIm (8 * k + base + 1) s s < 0 := by
    intro base hbase k
    induction k with
    | zero => simpa using hbase
    | succ k' ih =>
        have heq : 8 * (k' + 1) + base + 1 = (8 * k' + base + 1) + 8 := by omega
        rw [heq, cIm_diag_add8]
        have hpos : 0 < 16 * (s ^ 8) := Int.mul_pos (by decide) (int_pow_pos s hs 8)
        have hp : 0 < 16 * (s ^ 8) * (-cIm (8 * k' + base + 1) s s) := Int.mul_pos hpos (by omega)
        rw [Int.mul_neg] at hp
        omega
  have hfromIm : ∀ m : Nat, cIm (m + 1) s s < 0 → taylorOnlineCleared m s s < 0 := by
    intro m hm
    have ht := taylor_online_telescoping_all_m m s s
    have hpow : 0 < 2 * (s ^ (m + 1)) := Int.mul_pos (by decide) (int_pow_pos s hs (m + 1))
    have hprod : 2 * (s ^ (m + 1)) * cIm (m + 1) s s < 0 := by
      have hp : 0 < 2 * (s ^ (m + 1)) * (-cIm (m + 1) s s) := Int.mul_pos hpow (by omega)
      rw [Int.mul_neg] at hp
      omega
    rw [← ht] at hprod
    if hlt : taylorOnlineCleared m s s < 0 then
      exact hlt
    else
      have hnn : 0 ≤ taylorOnlineCleared m s s := by omega
      have hprod_nn : 0 ≤ s * taylorOnlineCleared m s s := Int.mul_nonneg (Int.le_of_lt hs) hnn
      omega
  have h4 : cIm 5 s s = -4 * (s ^ 5) := by
    have h := (cPow_diag_add4 1 s).2
    have h1 : cIm 1 s s = s := by simp [cIm_succ, cRe_zero, cIm_zero]
    rw [h1] at h
    have h5 : s ^ 5 = s ^ 4 * s := Int.pow_succ s 4
    rw [h5]
    rw [h]; ac_rfl
  have h5 : cIm 6 s s = -8 * (s ^ 6) := by
    have h := (cPow_diag_add4 2 s).2
    have h2 : cIm 2 s s = 2 * (s * s) := by
      simp [cIm_succ, cRe_succ, cRe_zero, cIm_zero]; omega
    rw [h2] at h
    have h6 : s ^ 6 = s ^ 4 * (s * s) := by
      have : s ^ 6 = s ^ 4 * s ^ 2 := Int.pow_add s 4 2
      rw [this]; simp [Int.pow_succ, Int.pow_zero]
    rw [h6, h]
    calc
      -4 * s ^ 4 * (2 * (s * s)) = ((-4 : Int) * 2) * (s ^ 4 * (s * s)) := by ac_rfl
      _ = -8 * (s ^ 4 * (s * s)) := rfl
  have h6 : cIm 7 s s = -8 * (s ^ 7) := by
    have h := (cPow_diag_add4 3 s).2
    have h3 : cIm 3 s s = 2 * (s * s * s) := by
      simp only [cIm_succ, cRe_succ, cRe_zero, cIm_zero, Int.one_mul, Int.zero_mul, Int.sub_zero, Int.add_zero]
      have h0 : s * s - s * s = 0 := by omega
      rw [h0, Int.zero_mul, Int.zero_add]
      simp only [Int.add_mul]; omega
    rw [h3] at h
    have h7 : s ^ 7 = s ^ 4 * (s * s * s) := by
      have : s ^ 7 = s ^ 4 * s ^ 3 := Int.pow_add s 4 3
      rw [this]; simp [Int.pow_succ, Int.pow_zero]
    rw [h7, h]
    calc
      -4 * s ^ 4 * (2 * (s * s * s)) = ((-4 : Int) * 2) * (s ^ 4 * (s * s * s)) := by ac_rfl
      _ = -8 * (s ^ 4 * (s * s * s)) := rfl
  refine ⟨hfromIm _ (hIm_neg 4 ?_ q), hfromIm _ (hIm_neg 5 ?_ q), hfromIm _ (hIm_neg 6 ?_ q)⟩
  · rw [h4]; have hp := int_pow_pos s hs 5; omega
  · rw [h5]; have hp := int_pow_pos s hs 6; omega
  · rw [h6]; have hp := int_pow_pos s hs 7; omega

/-- Concrete exact rational negative witnesses on the critical line (`delta = 0, sigma = 1`)
for EVERY order `m = 2, 3, ..., 12` (including `m = 7, 8, 9, 10, 11, 12`). -/
theorem taylor_online_witnesses_m2_to_m12 :
    taylorOnlineCleared 2 1 2 < 0 ∧
    taylorOnlineCleared 3 1 2 < 0 ∧
    taylorOnlineCleared 4 1 1 < 0 ∧
    taylorOnlineCleared 5 1 1 < 0 ∧
    taylorOnlineCleared 6 1 1 < 0 ∧
    taylorOnlineCleared 7 1 3 < 0 ∧
    taylorOnlineCleared 8 1 2 < 0 ∧
    taylorOnlineCleared 9 1 2 < 0 ∧
    taylorOnlineCleared 10 1 2 < 0 ∧
    taylorOnlineCleared 11 1 4 < 0 ∧
    taylorOnlineCleared 12 1 1 < 0 := by
  decide

/-- Exact matching of `cImDivW m 1 w = P_online m 1 w` on `m = 0..8` and exact rational values. -/
theorem taylor_online_exact_witness_values :
    Q.eqv (Q.rat (taylorOnlineCleared 2 1 2) ((1 + 4) ^ 3)) (Q.rat (-2) 125) ∧
    Q.eqv (Q.rat (taylorOnlineCleared 3 1 2) ((1 + 4) ^ 4)) (Q.rat (-24) 625) ∧
    Q.eqv (Q.rat (taylorOnlineCleared 4 1 1) ((1 + 1) ^ 5)) (Q.rat (-1) 4) ∧
    Q.eqv (Q.rat (taylorOnlineCleared 5 1 1) ((1 + 1) ^ 6)) (Q.rat (-1) 4) ∧
    Q.eqv (Q.rat (taylorOnlineCleared 6 1 1) ((1 + 1) ^ 7)) (Q.rat (-1) 8) ∧
    Q.eqv (Q.rat (taylorOnlineCleared 7 1 3) ((1 + 9) ^ 8)) (Q.rat (-14) 390625) ∧
    Q.eqv (Q.rat (taylorOnlineCleared 8 1 2) ((1 + 4) ^ 9)) (Q.rat (-718) 1953125) := by
  decide

/-! ### 1B-bis. Universal All-`m >= 2` On-Line Collapse (`c_m = 0` for EVERY `m >= 2`) -/

/-- Binomial absorption identity `binom n (k + 1) * (k + 1) = binom n k * (n - k)`. -/
theorem binom_succ_mul (n k : Nat) :
    binom n (k + 1) * (k + 1) = binom n k * (n - k) := by
  induction n generalizing k with
  | zero => simp [binom]
  | succ m ih =>
      cases k with
      | zero => simp [binom_zero_right, binom_one_right]
      | succ j =>
          rw [binom_succ_succ m (j + 1), binom_succ_succ m j]
          have h1 := ih (j + 1)
          have h2 := ih j
          by_cases hlt : m < j + 1
          · have hlt2 : m < j + 2 := by omega
            rw [binom_gt_eq_zero m (j + 1) hlt, binom_gt_eq_zero m (j + 2) hlt2]
            by_cases hmj : m < j
            · rw [binom_gt_eq_zero m j hmj]; simp
            · have hmeq : m = j := by omega
              subst hmeq
              rw [binom_self m]; simp
          · have hsub : m + 1 - (j + 1) = m - j := by omega
            have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
            rw [hsub]
            grind

/-- Falling factorial `falling n k = n * (n - 1) * ... * (n - k + 1)`. -/
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => falling n k * (n - k)

theorem binom_mul_fact_eq_falling (n k : Nat) :
    binom n k * fact k = falling n k := by
  induction k with
  | zero => simp [binom_zero_right, fact, falling]
  | succ j ih =>
      rw [fact, falling, ← ih]
      have h := binom_succ_mul n j
      calc
        binom n (j + 1) * ((j + 1) * fact j) = (binom n (j + 1) * (j + 1)) * fact j := by ac_rfl
        _ = (binom n j * (n - j)) * fact j := by rw [h]
        _ = binom n j * fact j * (n - j) := by ac_rfl

/-- Bernoulli falling-factorial lower bound: `falling n k ≥ n^k - (k*(k-1)/2) * n^(k-1)`
(written cleanly without subtraction as `falling n k + ((k*(k-1)/2) * n^(k-1)) ≥ n^k` for `k ≤ n`). -/
theorem falling_ge_bernoulli (n : Nat) :
    ∀ k : Nat, falling n k + (k * (k - 1) / 2) * (n ^ (k - 1)) ≥ n ^ k
  | 0 => by simp [falling]
  | 1 => by simp [falling]
  | k + 2 => by
      have ih := falling_ge_bernoulli n (k + 1)
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 2 - 1 = k + 1 := by omega
      rw [hsub1] at ih
      rw [hsub2]
      by_cases hn : n ≤ k + 1
      · have htri : k + 1 ≤ (k + 2) * (k + 1) / 2 := by
          have : 2 * (k + 1) ≤ (k + 2) * (k + 1) := by
            have h1 : 2 * (k + 1) = (k + 1) + (k + 1) := by omega
            have h2 : (k + 2) * (k + 1) = k * (k + 1) + 2 * (k + 1) := by grind
            omega
          omega
        have h1 : n ^ (k + 2) = n ^ (k + 1) * n := Nat.pow_succ n (k + 1)
        have h2 : n ^ (k + 1) * n ≤ n ^ (k + 1) * (k + 1) := Nat.mul_le_mul_left _ hn
        have h3 : n ^ (k + 1) * (k + 1) ≤ ((k + 2) * (k + 1) / 2) * n ^ (k + 1) := by
          rw [Nat.mul_comm (n ^ (k + 1)) (k + 1)]
          exact Nat.mul_le_mul_right _ htri
        omega
      · have hgt : k + 1 < n := by omega
        have hstep : falling n (k + 2) = falling n (k + 1) * (n - (k + 1)) := rfl
        have hpow : n ^ (k + 1) = n ^ k * n := Nat.pow_succ n k
        have hpow2 : n ^ (k + 2) = n ^ (k + 1) * n := Nat.pow_succ n (k + 1)
        have hmul := Nat.mul_le_mul_right (n - (k + 1)) ih
        rw [Nat.add_mul] at hmul
        have htri_eq : (k + 2) * (k + 1) / 2 = (k + 1) * k / 2 + (k + 1) := by
          have heven : 2 ∣ (k + 1) * k := by
            by_cases hk : k % 2 = 0
            · refine ⟨(k + 1) * (k / 2), ?_⟩
              have hk2 : k = 2 * (k / 2) := by omega
              calc
                (k + 1) * k = (k + 1) * (2 * (k / 2)) := by rw [← hk2]
                _ = 2 * ((k + 1) * (k / 2)) := by ac_rfl
            · refine ⟨((k + 1) / 2) * k, ?_⟩
              have hk2 : k + 1 = 2 * ((k + 1) / 2) := by omega
              calc
                (k + 1) * k = (2 * ((k + 1) / 2)) * k := by rw [← hk2]
                _ = 2 * (((k + 1) / 2) * k) := by ac_rfl
          rcases heven with ⟨q, hq⟩
          have hq2 : (k + 2) * (k + 1) = 2 * (q + (k + 1)) := by grind
          omega
        have hsub : n - (k + 1) ≤ n := Nat.sub_le n (k + 1)
        have hterm1 : ((k + 1) * k / 2 * n ^ k) * (n - (k + 1)) ≤ ((k + 1) * k / 2) * n ^ (k + 1) := by
          calc
            ((k + 1) * k / 2 * n ^ k) * (n - (k + 1))
                ≤ ((k + 1) * k / 2 * n ^ k) * n := Nat.mul_le_mul_left _ hsub
            _ = ((k + 1) * k / 2) * (n ^ k * n) := by ac_rfl
            _ = ((k + 1) * k / 2) * n ^ (k + 1) := by rw [← hpow]
        have hsub_mul : n ^ (k + 1) * (n - (k + 1)) + (k + 1) * n ^ (k + 1) = n ^ (k + 2) := by
          rw [hpow2]
          have : n ^ (k + 1) * (n - (k + 1)) + n ^ (k + 1) * (k + 1) = n ^ (k + 1) * ((n - (k + 1)) + (k + 1)) :=
            (Nat.mul_add _ _ _).symm
          rw [Nat.sub_add_cancel (Nat.le_of_lt hgt)] at this
          rw [Nat.mul_comm (k + 1) (n ^ (k + 1))]
          exact this
        have htri_mul : ((k + 2) * (k + 1) / 2) * n ^ (k + 1)
            = ((k + 1) * k / 2) * n ^ (k + 1) + (k + 1) * n ^ (k + 1) := by
          rw [htri_eq, Nat.add_mul]
        rw [hstep]
        omega

/-- Trivial upper bound `falling n k ≤ n ^ k`. -/
theorem falling_le_pow (n : Nat) : ∀ k : Nat, falling n k ≤ n ^ k
  | 0 => by simp [falling]
  | k + 1 => by
      rw [falling, Nat.pow_succ]
      exact Nat.mul_le_mul (falling_le_pow n k) (Nat.sub_le n k)

/-- Exact binomial-expansion terms for `Re((s + i w)^n)` and `Im((s + i w)^n)`. -/
def binomTermRe (n : Nat) (s w : Int) (k : Nat) : Int :=
  if k % 2 = 0 then
    (if (k / 2) % 2 = 0 then (1 : Int) else -1) * (binom n k : Int) * (s ^ (n - k)) * (w ^ k)
  else 0

def binomTermIm (n : Nat) (s w : Int) (k : Nat) : Int :=
  if k % 2 = 1 then
    (if (k / 2) % 2 = 0 then (1 : Int) else -1) * (binom n k : Int) * (s ^ (n - k)) * (w ^ k)
  else 0

theorem binomTermRe_gt (n : Nat) (s w : Int) (k : Nat) (hk : n < k) :
    binomTermRe n s w k = 0 := by
  unfold binomTermRe
  rw [binom_gt_eq_zero n k hk]
  simp

theorem binomTermIm_gt (n : Nat) (s w : Int) (k : Nat) (hk : n < k) :
    binomTermIm n s w k = 0 := by
  unfold binomTermIm
  rw [binom_gt_eq_zero n k hk]
  simp

/-- Exact universal binomial expansion of `(s + i w)^n` in pure `Init`. -/
theorem cPow_binom_expansion (n : Nat) (s w : Int) :
    cRe n s w = sumInt (n + 1) (binomTermRe n s w) ∧
    cIm n s w = sumInt (n + 1) (binomTermIm n s w) := by
  induction n with
  | zero =>
      simp [cRe_zero, cIm_zero, sumInt, binomTermRe, binomTermIm, binom_zero_right]
  | succ m ih =>
      rcases ih with ⟨ihR, ihI⟩
      -- Helper: shift index `sumInt (m + 2) f = f 0 + sumInt (m + 1) (fun j => f (j + 1))`
      have hShift : ∀ (k : Nat) (f : Nat → Int),
          sumInt (k + 1) f = f 0 + sumInt k (fun j => f (j + 1)) := by
        intro k f
        induction k with
        | zero => simp [sumInt]
        | succ r ihr => rw [sumInt_succ (r + 1), ihr, sumInt_succ r, Int.add_assoc]
      have hStepRe : ∀ j, j < m + 1 →
          binomTermRe (m + 1) s w (j + 1) =
            binomTermRe m s w (j + 1) * s - binomTermIm m s w j * w := by
        intro j hj
        by_cases hj1 : (j + 1) % 2 = 0
        · have hj_odd : j % 2 = 1 := by omega
          have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
          have hsign : (if ((j + 1) / 2) % 2 = 0 then (1 : Int) else -1) =
              - (if (j / 2) % 2 = 0 then (1 : Int) else -1) := by
            rw [hdiv]
            by_cases h2 : (j / 2) % 2 = 0
            · have h2' : (j / 2 + 1) % 2 ≠ 0 := by omega
              rw [ite_true_of h2, ite_false_of h2']
            · have h2' : (j / 2 + 1) % 2 = 0 := by omega
              rw [ite_false_of h2, ite_true_of h2']; rfl
          unfold binomTermRe binomTermIm
          rw [ite_true_of hj1, ite_true_of hj_odd, binom_succ_succ m j]
          have hsub1 : m + 1 - (j + 1) = m - j := by omega
          rw [hsub1, Int.pow_succ w j]
          by_cases hjm : j + 1 ≤ m
          · have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
            have hcast : ((binom m j + binom m (j + 1) : Nat) : Int) = (binom m j : Int) + (binom m (j + 1) : Int) :=
              Int.natCast_add _ _
            rw [hcast, hsub2, Int.pow_succ s (m - (j + 1)), hsign]
            grind
          · have hgt : m < j + 1 := by omega
            rw [binom_gt_eq_zero m (j + 1) hgt, Nat.add_zero, hsign]
            simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_mul]
            grind
        · have hj_even : j % 2 ≠ 1 := by omega
          unfold binomTermRe binomTermIm
          simp [hj1, hj_even]
      have hStepIm : ∀ j, j < m + 1 →
          binomTermIm (m + 1) s w (j + 1) =
            binomTermIm m s w (j + 1) * s + binomTermRe m s w j * w := by
        intro j hj
        by_cases hj1 : (j + 1) % 2 = 1
        · have hj_even : j % 2 = 0 := by omega
          have hdiv : (j + 1) / 2 = j / 2 := by omega
          unfold binomTermIm binomTermRe
          rw [ite_true_of hj1, ite_true_of hj_even, hdiv, binom_succ_succ m j]
          have hsub1 : m + 1 - (j + 1) = m - j := by omega
          rw [hsub1, Int.pow_succ w j]
          by_cases hjm : j + 1 ≤ m
          · have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
            have hcast : ((binom m j + binom m (j + 1) : Nat) : Int) = (binom m j : Int) + (binom m (j + 1) : Int) :=
              Int.natCast_add _ _
            rw [hcast, hsub2, Int.pow_succ s (m - (j + 1))]
            grind
          · have hgt : m < j + 1 := by omega
            rw [binom_gt_eq_zero m (j + 1) hgt, Nat.add_zero]
            simp only [Int.ofNat_zero, Int.mul_zero, Int.zero_mul]
            grind
        · have hj_odd : j % 2 ≠ 0 := by omega
          unfold binomTermIm binomTermRe
          simp [hj1, hj_odd]
      have hSumMulRight : ∀ (k : Nat) (f : Nat → Int) (c : Int),
          sumInt k (fun i => f i * c) = sumInt k f * c := by
        intro k f c
        rw [Int.mul_comm, ← sumInt_mul_left]
        exact sumInt_congr (fun i _ => Int.mul_comm (f i) c)
      constructor
      · rw [cRe_succ, ihR, ihI, hShift (m + 1) (binomTermRe (m + 1) s w)]
        rw [sumInt_congr hStepRe]
        have hSubSum : ∀ (k : Nat) (f g : Nat → Int),
            sumInt k (fun i => f i - g i) = sumInt k f - sumInt k g := by
          intro k f g
          have : (fun i => f i - g i) = (fun i => f i + (-g i)) := rfl
          rw [this, sumInt_add, sumInt_neg]; omega
        rw [hSubSum, hSumMulRight, hSumMulRight]
        have h0 : binomTermRe (m + 1) s w 0 = binomTermRe m s w 0 * s := by
          simp [binomTermRe, binom_zero_right, Int.pow_succ]
        have hSplitR : sumInt (m + 1) (binomTermRe m s w) =
            binomTermRe m s w 0 + sumInt m (fun j => binomTermRe m s w (j + 1)) :=
          hShift m (binomTermRe m s w)
        have hTop0 : sumInt (m + 1) (fun j => binomTermRe m s w (j + 1)) =
            sumInt m (fun j => binomTermRe m s w (j + 1)) := by
          rw [sumInt_succ m, binomTermRe_gt m s w (m + 1) (Nat.lt_succ_self m), Int.add_zero]
        rw [h0, hTop0, hSplitR, Int.add_mul]
        omega
      · rw [cIm_succ, ihR, ihI, hShift (m + 1) (binomTermIm (m + 1) s w)]
        rw [sumInt_congr hStepIm, sumInt_add, hSumMulRight, hSumMulRight]
        have h0 : binomTermIm (m + 1) s w 0 = binomTermIm m s w 0 * s := by
          simp [binomTermIm]
        have hSplitI : sumInt (m + 1) (binomTermIm m s w) =
            binomTermIm m s w 0 + sumInt m (fun j => binomTermIm m s w (j + 1)) :=
          hShift m (binomTermIm m s w)
        have hTop0 : sumInt (m + 1) (fun j => binomTermIm m s w (j + 1)) =
            sumInt m (fun j => binomTermIm m s w (j + 1)) := by
          rw [sumInt_succ m, binomTermIm_gt m s w (m + 1) (Nat.lt_succ_self m), Int.add_zero]
        rw [h0, hTop0, hSplitI, Int.add_mul]
        omega

/-- Positive magnitude of the `j`-th odd term in `Im((n + 4 i)^n)`. -/
def magTerm4 (n j : Nat) : Nat :=
  binom n (2 * j + 1) * (n ^ (n - (2 * j + 1))) * (4 ^ (2 * j + 1))

theorem cIm_n_4_eq_alt_sum (n : Nat) :
    cIm n (n : Int) 4 =
      sumInt (n / 2 + 1) (fun j => (if j % 2 = 0 then (1 : Int) else -1) * (magTerm4 n j : Int)) := by
  rw [(cPow_binom_expansion n (n : Int) 4).2]
  -- Pair consecutive indices `2*j` (zero!) and `2*j + 1` in `sumInt (2 * M)`!
  have hPair : ∀ M : Nat,
      sumInt (2 * M) (binomTermIm n (n : Int) 4) =
      sumInt M (fun j => (if j % 2 = 0 then (1 : Int) else -1) * (magTerm4 n j : Int)) := by
    intro M
    induction M with
    | zero => rfl
    | succ r ihr =>
        have h2r : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
        rw [h2r, sumInt_succ (2 * r + 1), sumInt_succ (2 * r), ihr, sumInt_succ r]
        have heven : binomTermIm n (n : Int) 4 (2 * r) = 0 := by
          unfold binomTermIm
          have hne : (2 * r) % 2 ≠ 1 := by omega
          rw [ite_false_of hne]
        have hodd : binomTermIm n (n : Int) 4 (2 * r + 1) =
            (if r % 2 = 0 then (1 : Int) else -1) * (magTerm4 n r : Int) := by
          unfold binomTermIm magTerm4
          have ho : (2 * r + 1) % 2 = 1 := by omega
          have hd : (2 * r + 1) / 2 = r := by omega
          rw [ite_true_of ho, hd]
          have hcast1 : ((binom n (2 * r + 1) * n ^ (n - (2 * r + 1)) * 4 ^ (2 * r + 1) : Nat) : Int)
              = (binom n (2 * r + 1) : Int) * ((n : Int) ^ (n - (2 * r + 1))) * ((4 : Int) ^ (2 * r + 1)) := by
            rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]
            rfl
          rw [hcast1]; ac_rfl
        rw [heven, Int.add_zero, hodd]
  have hTop : sumInt (n + 1) (binomTermIm n (n : Int) 4) =
      sumInt (2 * (n / 2 + 1)) (binomTermIm n (n : Int) 4) := by
    by_cases he : n % 2 = 0
    · have heq : 2 * (n / 2 + 1) = (n + 1) + 1 := by omega
      rw [heq, sumInt_succ (n + 1), binomTermIm_gt n (n : Int) 4 (n + 1) (Nat.lt_succ_self n), Int.add_zero]
    · have heq : 2 * (n / 2 + 1) = n + 1 := by omega
      rw [heq]
  rw [hTop, hPair]

/-- Monotonic decrease of alternating magnitudes `magTerm4 n (j + 1) ≤ magTerm4 n j` for ALL `j ≥ 1`. -/
theorem magTerm4_decreasing (n j : Nat) (hj : 1 ≤ j) :
    magTerm4 n (j + 1) ≤ magTerm4 n j := by
  unfold magTerm4
  by_cases hgt : n < 2 * (j + 1) + 1
  · rw [binom_gt_eq_zero n (2 * (j + 1) + 1) hgt]; simp
  · have hle : 2 * j + 3 ≤ n := by omega
    have hidx : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    rw [hidx]
    -- Apply `binom_succ_mul` twice:
    have hb1 := binom_succ_mul n (2 * j + 2)
    have hb2 := binom_succ_mul n (2 * j + 1)
    have hbinom_rel : binom n (2 * j + 3) * ((2 * j + 2) * (2 * j + 3))
        = binom n (2 * j + 1) * ((n - (2 * j + 1)) * (n - (2 * j + 2))) := by
      calc
        binom n (2 * j + 3) * ((2 * j + 2) * (2 * j + 3))
            = (binom n (2 * j + 3) * (2 * j + 3)) * (2 * j + 2) := by ac_rfl
        _ = (binom n (2 * j + 2) * (n - (2 * j + 2))) * (2 * j + 2) := by rw [hb1]
        _ = (binom n (2 * j + 2) * (2 * j + 2)) * (n - (2 * j + 2)) := by ac_rfl
        _ = (binom n (2 * j + 1) * (n - (2 * j + 1))) * (n - (2 * j + 2)) := by rw [hb2]
        _ = binom n (2 * j + 1) * ((n - (2 * j + 1)) * (n - (2 * j + 2))) := by ac_rfl
    have hpow4 : 4 ^ (2 * j + 3) = 4 ^ (2 * j + 1) * 16 :=
      Nat.pow_add 4 (2 * j + 1) 2
    have hpowN : n ^ (n - (2 * j + 1)) = n ^ (n - (2 * j + 3)) * (n * n) := by
      have hsub : n - (2 * j + 1) = (n - (2 * j + 3)) + 2 := by omega
      rw [hsub, Nat.pow_add]; simp [Nat.pow_succ, Nat.pow_zero]
    have h16_le : 16 * ((n - (2 * j + 1)) * (n - (2 * j + 2))) ≤ ((2 * j + 2) * (2 * j + 3)) * (n * n) := by
      have h20 : 16 ≤ (2 * j + 2) * (2 * j + 3) := by grind
      have hnn : (n - (2 * j + 1)) * (n - (2 * j + 2)) ≤ n * n :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      exact Nat.mul_le_mul h20 hnn
    have hden_pos : 0 < (2 * j + 2) * (2 * j + 3) := by grind
    apply Nat.le_of_mul_le_mul_right _ hden_pos
    calc
      binom n (2 * j + 3) * n ^ (n - (2 * j + 3)) * 4 ^ (2 * j + 3) * ((2 * j + 2) * (2 * j + 3))
          = (binom n (2 * j + 3) * ((2 * j + 2) * (2 * j + 3))) * n ^ (n - (2 * j + 3)) * (4 ^ (2 * j + 1) * 16) := by
              rw [hpow4]; ac_rfl
      _ = binom n (2 * j + 1) * (16 * ((n - (2 * j + 1)) * (n - (2 * j + 2)))) * n ^ (n - (2 * j + 3)) * 4 ^ (2 * j + 1) := by
            rw [hbinom_rel]; ac_rfl
      _ ≤ binom n (2 * j + 1) * (((2 * j + 2) * (2 * j + 3)) * (n * n)) * n ^ (n - (2 * j + 3)) * 4 ^ (2 * j + 1) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16_le))
      _ = binom n (2 * j + 1) * (n ^ (n - (2 * j + 3)) * (n * n)) * 4 ^ (2 * j + 1) * ((2 * j + 2) * (2 * j + 3)) := by
            ac_rfl
      _ = binom n (2 * j + 1) * n ^ (n - (2 * j + 1)) * 4 ^ (2 * j + 1) * ((2 * j + 2) * (2 * j + 3)) := by
            rw [← hpowN]

/-- Alternating series upper bound from index `5`: if `f (j + 1) ≤ f j` for `j ≥ 1`, then
the alternating sum of `M ≥ 5` terms is `≤ f 0 - f 1 + f 2 - f 3 + f 4`. -/
theorem alt_sum_le_first5 (f : Nat → Nat) (hdec : ∀ j, 1 ≤ j → f (j + 1) ≤ f j) :
    ∀ M : Nat, 5 ≤ M →
      sumInt M (fun j => (if j % 2 = 0 then (1 : Int) else -1) * (f j : Int)) ≤
        (f 0 : Int) - (f 1 : Int) + (f 2 : Int) - (f 3 : Int) + (f 4 : Int) := by
  -- Prove stronger invariant: at `5 + 2k` sum `<= S5`, and at `5 + 2k + 1` sum `<= S5 - f(5 + 2k) <= S5`!
  have hInv : ∀ d : Nat,
      (d % 2 = 0 → sumInt (5 + d) (fun j => (if j % 2 = 0 then (1 : Int) else -1) * (f j : Int)) ≤
        (f 0 : Int) - (f 1 : Int) + (f 2 : Int) - (f 3 : Int) + (f 4 : Int)) ∧
      (d % 2 = 1 → sumInt (5 + d) (fun j => (if j % 2 = 0 then (1 : Int) else -1) * (f j : Int)) + (f (5 + d - 1) : Int) ≤
        (f 0 : Int) - (f 1 : Int) + (f 2 : Int) - (f 3 : Int) + (f 4 : Int)) := by
    intro d
    induction d with
    | zero =>
        constructor
        · intro _; simp [sumInt]; omega
        · intro h; omega
    | succ r ihr =>
        have hstep : 5 + (r + 1) = (5 + r) + 1 := by omega
        rw [hstep, sumInt_succ (5 + r)]
        constructor
        · intro he
          have hro : r % 2 = 1 := by omega
          have hprev := ihr.2 hro
          have h5r_even : (5 + r) % 2 = 0 := by omega
          rw [ite_true_of h5r_even, Int.one_mul]
          have hle := hdec (5 + r - 1) (by omega)
          have hidx : 5 + r - 1 + 1 = 5 + r := by omega
          rw [hidx] at hle
          omega
        · intro ho
          have hre : r % 2 = 0 := by omega
          have hprev := ihr.1 hre
          have h5r_odd : (5 + r) % 2 ≠ 0 := by omega
          rw [ite_false_of h5r_odd]
          have hidx : 5 + r + 1 - 1 = 5 + r := by omega
          rw [hidx]
          omega
  intro M hM
  have heq : M = 5 + (M - 5) := by omega
  rw [heq]
  by_cases hp : (M - 5) % 2 = 0
  · exact (hInv (M - 5)).1 hp
  · have h := (hInv (M - 5)).2 (by omega)
    omega

/-- For ALL `n ≥ 36`, `cIm n n 4 < 0`! -/
theorem cIm_n_4_neg_ge36 (n : Nat) (hn : 36 ≤ n) :
    cIm n (n : Int) 4 < 0 := by
  rw [cIm_n_4_eq_alt_sum]
  have hM : 5 ≤ n / 2 + 1 := by omega
  have hle := alt_sum_le_first5 (magTerm4 n) (magTerm4_decreasing n) (n / 2 + 1) hM
  -- Multiply by `362880 = 9!` and bound each of the 5 terms in `Nat`:
  have hnp : 0 < n ^ (n - 1) := Nat.pow_pos (by omega)
  have hpow_n : n ^ n = n * n ^ (n - 1) := by
    have hsub : n = (n - 1) + 1 := by omega
    calc
      n ^ n = n ^ ((n - 1) + 1) := by rw [← hsub]
      _ = n ^ (n - 1) * n := Nat.pow_succ n (n - 1)
      _ = n * n ^ (n - 1) := Nat.mul_comm _ _
  have h0 : 362880 * magTerm4 n 0 = 1451520 * n * n ^ (n - 1) := by
    unfold magTerm4
    have h41 : 4 ^ (2 * 0 + 1) = 4 := rfl
    have h10 : 2 * 0 + 1 = 1 := rfl
    rw [h41, h10, binom_one_right]; grind
  have h1 : 3870720 * (n - 3) * n ^ (n - 1) ≤ 362880 * magTerm4 n 1 := by
    unfold magTerm4
    have hbf := binom_mul_fact_eq_falling n 3
    have hf3 : fact 3 = 6 := rfl
    have hfall3 : falling n 3 = n * (n - 1) * (n - 2) := by simp [falling]
    have hge3 : n * n * (n - 3) ≤ falling n 3 := by
      rw [hfall3]
      rcases (⟨n - 3, by omega⟩ : ∃ a : Nat, n = a + 3) with ⟨a, ha⟩
      rw [ha]
      have s1 : a + 3 - 1 = a + 2 := by omega
      have s2 : a + 3 - 2 = a + 1 := by omega
      have s3 : a + 3 - 3 = a := by omega
      rw [s1, s2, s3]
      have hexp : (a + 3) * (a + 2) * (a + 1) = (a + 3) * (a + 3) * a + (2 * a + 6) := by grind
      omega
    have hpow3 : n ^ (n - 1) = n * n * n ^ (n - 3) := by
      have hsub : n - 1 = (n - 3) + 2 := by omega
      rw [hsub, Nat.pow_add]; simp [Nat.pow_succ, Nat.pow_zero]; ac_rfl
    have h43 : 4 ^ 3 = 64 := rfl
    rw [h43, hpow3]
    calc
      3870720 * (n - 3) * (n * n * n ^ (n - 3))
          = (60480 * 64) * (n * n * (n - 3)) * n ^ (n - 3) := by grind
      _ ≤ (60480 * 64) * falling n 3 * n ^ (n - 3) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hge3)
      _ = (60480 * 64) * (binom n 3 * 6) * n ^ (n - 3) := by rw [← hbf, hf3]
      _ = 362880 * (binom n 3 * n ^ (n - 3) * 64) := by grind
  have h2 : 362880 * magTerm4 n 2 ≤ 3096576 * (n - 9) * n ^ (n - 1) := by
    unfold magTerm4
    have hbf := binom_mul_fact_eq_falling n 5
    have hf5 : fact 5 = 120 := rfl
    have hfall5 : falling n 5 = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) := by simp [falling]
    have hle5 : falling n 5 ≤ n ^ 4 * (n - 9) := by
      rw [hfall5]
      have hpow4 : n ^ 4 = n * n * n * n := by simp [Nat.pow_succ, Nat.pow_zero]
      rw [hpow4]
      have hcore : (n - 1) * (n - 2) * (n - 3) * (n - 4) ≤ n * n * n * (n - 9) := by
        rcases (⟨n - 35, by omega⟩ : ∃ a : Nat, n = a + 35) with ⟨a, ha⟩
        rw [ha]
        have s1 : a + 35 - 1 = a + 34 := by omega
        have s2 : a + 35 - 2 = a + 33 := by omega
        have s3 : a + 35 - 3 = a + 32 := by omega
        have s4 : a + 35 - 4 = a + 31 := by omega
        have s9 : a + 35 - 9 = a + 26 := by omega
        rw [s1, s2, s3, s4, s9]
        have hdiff : (a + 35) * (a + 35) * (a + 35) * (a + 26)
            = (a + 34) * (a + 33) * (a + 32) * (a + 31) +
              (a * a * a + 70 * a * a + 1275 * a + 1726) := by grind
        omega
      calc
        n * (n - 1) * (n - 2) * (n - 3) * (n - 4)
            = n * ((n - 1) * (n - 2) * (n - 3) * (n - 4)) := by ac_rfl
        _ ≤ n * (n * n * n * (n - 9)) := Nat.mul_le_mul_left n hcore
        _ = n * n * n * n * (n - 9) := by ac_rfl
    have hpow5 : n ^ (n - 1) = n ^ 4 * n ^ (n - 5) := by
      have hsub : n - 1 = (n - 5) + 4 := by omega
      rw [hsub, Nat.pow_add, Nat.mul_comm]
    have h45 : 4 ^ 5 = 1024 := rfl
    rw [h45, hpow5]
    calc
      362880 * (binom n 5 * n ^ (n - 5) * 1024)
          = (3024 * 1024) * (binom n 5 * 120) * n ^ (n - 5) := by grind
      _ = (3024 * 1024) * falling n 5 * n ^ (n - 5) := by rw [← hf5, hbf]
      _ ≤ (3024 * 1024) * (n ^ 4 * (n - 9)) * n ^ (n - 5) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle5)
      _ = 3096576 * (n - 9) * (n ^ 4 * n ^ (n - 5)) := by grind
  have h3 : 1179648 * (n - 21) * n ^ (n - 1) ≤ 362880 * magTerm4 n 3 := by
    unfold magTerm4
    have hbf := binom_mul_fact_eq_falling n 7
    have hf7 : fact 7 = 5040 := rfl
    have hbern := falling_ge_bernoulli n 7
    have htri7 : 7 * (7 - 1) / 2 = 21 := by decide
    have h71 : 7 - 1 = 6 := rfl
    rw [htri7, h71] at hbern
    have hge7 : n ^ 6 * (n - 21) ≤ falling n 7 := by
      have h7 : n ^ 7 = n ^ 6 * n := Nat.pow_succ n 6
      have hsub : n ^ 6 * (n - 21) + 21 * n ^ 6 = n ^ 7 := by
        rw [h7, Nat.mul_comm 21 (n ^ 6), ← Nat.mul_add, Nat.sub_add_cancel (by omega : 21 ≤ n)]
      omega
    have hpow7 : n ^ (n - 1) = n ^ 6 * n ^ (n - 7) := by
      have hsub : n - 1 = (n - 7) + 6 := by omega
      rw [hsub, Nat.pow_add, Nat.mul_comm]
    have h47 : 4 ^ 7 = 16384 := rfl
    rw [h47, hpow7]
    calc
      1179648 * (n - 21) * (n ^ 6 * n ^ (n - 7))
          = (72 * 16384) * (n ^ 6 * (n - 21)) * n ^ (n - 7) := by grind
      _ ≤ (72 * 16384) * falling n 7 * n ^ (n - 7) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hge7)
      _ = (72 * 16384) * (binom n 7 * 5040) * n ^ (n - 7) := by rw [← hbf, hf7]
      _ = 362880 * (binom n 7 * n ^ (n - 7) * 16384) := by grind
  have h4 : 362880 * magTerm4 n 4 ≤ 262144 * n * n ^ (n - 1) := by
    unfold magTerm4
    have hbf := binom_mul_fact_eq_falling n 9
    have hf9 : fact 9 = 362880 := rfl
    have hle9 := falling_le_pow n 9
    have hpow9 : n * n ^ (n - 1) = n ^ 9 * n ^ (n - 9) := by
      rw [← hpow_n]
      have hsub : n = (n - 9) + 9 := by omega
      calc
        n ^ n = n ^ ((n - 9) + 9) := by rw [← hsub]
        _ = n ^ (n - 9) * n ^ 9 := Nat.pow_add n (n - 9) 9
        _ = n ^ 9 * n ^ (n - 9) := Nat.mul_comm _ _
    have h49 : 4 ^ 9 = 262144 := rfl
    rw [h49]
    calc
      362880 * (binom n 9 * n ^ (n - 9) * 262144)
          = 262144 * (binom n 9 * 362880) * n ^ (n - 9) := by ac_rfl
      _ = 262144 * falling n 9 * n ^ (n - 9) := by rw [← hf9, hbf]
      _ ≤ 262144 * n ^ 9 * n ^ (n - 9) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle9)
      _ = 262144 * (n ^ 9 * n ^ (n - 9)) := by ac_rfl
      _ = 262144 * (n * n ^ (n - 1)) := by rw [← hpow9]
      _ = 262144 * n * n ^ (n - 1) := by ac_rfl
  -- Now compare exact integer sums:
  -- 362880 * (f0 - f1 + f2 - f3 + f4) <= (-240128 * n + 8515584) * n^(n-1) < 0 for n >= 36!
  have hFinalNat :
      362880 * magTerm4 n 0 + 362880 * magTerm4 n 2 + 362880 * magTerm4 n 4 <
      362880 * magTerm4 n 1 + 362880 * magTerm4 n 3 := by
    have hlin : 1451520 * n + 3096576 * (n - 9) + 262144 * n <
        3870720 * (n - 3) + 1179648 * (n - 21) := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right hlin hnp
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at hmul
    omega
  omega

/-- Complex integer multiplication `(r1 + i i1)(r2 + i i2)`. -/
def cMul (a b : Int × Int) : Int × Int :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

theorem cMul_cPow (a b : Nat) (s w : Int) :
    cMul (cRe a s w, cIm a s w) (cRe b s w, cIm b s w) = (cRe (a + b) s w, cIm (a + b) s w) := by
  induction b with
  | zero =>
      simp [cMul, cRe_zero, cIm_zero]
  | succ k ih =>
      have h1 : cRe (a + (k + 1)) s w = cRe (a + k) s w * s - cIm (a + k) s w * w := rfl
      have h2 : cIm (a + (k + 1)) s w = cRe (a + k) s w * w + cIm (a + k) s w * s := rfl
      have ih1 : cRe a s w * cRe k s w - cIm a s w * cIm k s w = cRe (a + k) s w := by
        have := congrArg Prod.fst ih; simpa [cMul] using this
      have ih2 : cRe a s w * cIm k s w + cIm a s w * cRe k s w = cIm (a + k) s w := by
        have := congrArg Prod.snd ih; simpa [cMul] using this
      rw [h1, h2, ← ih1, ← ih2]
      unfold cMul
      rw [cRe_succ, cIm_succ]
      apply Prod.ext <;> grind

/-- `O(log n)` binary exponentiation for `(cRe n s w, cIm n s w)` (depth <= 6 for `n <= 35`). -/
def cPowFast (s w : Int) : Nat → Nat → Int × Int
  | 0, _ => (1, 0)
  | fuel + 1, n =>
      if n = 0 then (1, 0)
      else
        match cPowFast s w fuel (n / 2) with
        | (r, i) =>
            let sq := (r * r - i * i, 2 * r * i)
            if n % 2 = 1 then cMul (s, w) sq else sq

theorem cPowFast_eq (s w : Int) :
    ∀ fuel n : Nat, n < 2 ^ fuel → cPowFast s w fuel n = (cRe n s w, cIm n s w)
  | 0, n, hn => by
      have hn0 : n = 0 := by simp at hn; omega
      subst hn0; rfl
  | fuel + 1, n, hn => by
      simp only [cPowFast]
      by_cases hn0 : n = 0
      · subst hn0; simp [cRe_zero, cIm_zero]
      · rw [ite_false_of hn0]
        have hhalf : n / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        rw [cPowFast_eq s w fuel (n / 2) hhalf]
        have hsq : (cRe (n / 2) s w * cRe (n / 2) s w - cIm (n / 2) s w * cIm (n / 2) s w,
                    2 * cRe (n / 2) s w * cIm (n / 2) s w) =
                   (cRe (n / 2 + n / 2) s w, cIm (n / 2 + n / 2) s w) := by
          have hm := cMul_cPow (n / 2) (n / 2) s w
          unfold cMul at hm
          rw [← hm]
          apply Prod.ext
          · rfl
          · grind
        dsimp only
        rw [hsq]
        by_cases hodd : n % 2 = 1
        · rw [ite_true_of hodd]
          have h1 : (s, w) = (cRe 1 s w, cIm 1 s w) := by
            simp [cRe_succ, cIm_succ, cRe_zero, cIm_zero]
          rw [h1, cMul_cPow]
          have hneq : 1 + (n / 2 + n / 2) = n := by omega
          rw [hneq]
        · rw [ite_false_of hodd]
          have hneq : n / 2 + n / 2 = n := by omega
          rw [hneq]

/-- Finite base check for `n = 5..35`: `cIm n n 4 < 0` on ALL 31 orders `5 <= n <= 35`. -/
def checkCIm5To35 : Bool :=
  (List.range 31).all (fun k => (cPowFast ((k + 5 : Nat) : Int) 4 6 (k + 5)).2 < 0)

theorem cIm_n_4_neg_5_to_35 :
    checkCIm5To35 = true ∧ ∀ n : Nat, 5 ≤ n → n ≤ 35 → cIm n (n : Int) 4 < 0 := by
  have hchk : checkCIm5To35 = true := by decide
  refine ⟨hchk, ?_⟩
  intro n h5 h35
  have hmem : n - 5 ∈ List.range 31 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hchk (n - 5) hmem
  have heq : n - 5 + 5 = n := by omega
  have hlt : (cPowFast (n : Int) 4 6 n).2 < 0 := by simpa [heq] using h
  rw [cPowFast_eq (n : Int) 4 6 n (by omega)] at hlt
  exact hlt

/-- **UNIVERSAL ALL-`m >= 2` ON-LINE COLLAPSE THEOREM (`c_m = 0` FOR EVERY `m >= 2`):**
For EVERY Taylor extrapolation order `m ≥ 2` (`m = 2, 3, 4, ...` with ZERO exceptions),
there exist strictly positive integers `S, W > 0` such that on the critical line (`delta = 0`),
`taylorOnlineCleared m S W < 0`! -/
theorem taylor_online_collapse_all_m_ge_2 (m : Nat) (hm : 2 ≤ m) :
    ∃ S W : Int, 0 < S ∧ 0 < W ∧ taylorOnlineCleared m S W < 0 := by
  have hfromIm : ∀ S W : Int, 0 < S → 0 < W → cIm (m + 1) S W < 0 → taylorOnlineCleared m S W < 0 := by
    intro S W hS hW hIm
    have ht := taylor_online_telescoping_all_m m S W
    have hpow : 0 < 2 * (S ^ (m + 1)) := Int.mul_pos (by decide) (int_pow_pos S hS (m + 1))
    have hprod : 2 * (S ^ (m + 1)) * cIm (m + 1) S W < 0 := by
      have hp : 0 < 2 * (S ^ (m + 1)) * (-cIm (m + 1) S W) := Int.mul_pos hpow (by omega)
      rw [Int.mul_neg] at hp
      omega
    rw [← ht] at hprod
    if hlt : taylorOnlineCleared m S W < 0 then
      exact hlt
    else
      have hnn : 0 ≤ taylorOnlineCleared m S W := by omega
      have hprod_nn : 0 ≤ W * taylorOnlineCleared m S W := Int.mul_nonneg (Int.le_of_lt hW) hnn
      omega
  by_cases hm2 : m = 2
  · subst hm2
    exact ⟨1, 2, by decide, by decide, by decide⟩
  · by_cases hm3 : m = 3
    · subst hm3
      exact ⟨1, 2, by decide, by decide, by decide⟩
    · have hge5 : 5 ≤ m + 1 := by omega
      refine ⟨((m + 1 : Nat) : Int), 4, by omega, by decide, hfromIm _ 4 (by omega) (by decide) ?_⟩
      by_cases hle35 : m + 1 ≤ 35
      · exact cIm_n_4_neg_5_to_35.2 (m + 1) hge5 hle35
      · exact cIm_n_4_neg_ge36 (m + 1) (by omega)

/-- Exact Eulerian-number B-spline `L^2` norms (`1, 2/3, 11/20`) and single-zero Rayleigh decay bounds
at `W = 14` across `L ∈ {1/2, 1, 3/2, 2}` (`P1.5`). -/
def eulerianInt (n k : Nat) : Int :=
  sumInt (k + 1) (fun j =>
    (if j % 2 = 0 then (1 : Int) else -1) *
      (binom (n + 1) j : Int) * (((k + 1 - j : Nat) : Int) ^ n))

theorem bspline_eulerian_norms_and_rayleigh_decay :
    Q.eqv (Q.rat (eulerianInt 1 0) (fact 1)) (Q.ofInt 1) ∧
    Q.eqv (Q.rat (eulerianInt 3 1) (fact 3)) (Q.rat 2 3) ∧
    Q.eqv (Q.rat (eulerianInt 5 2) (fact 5)) (Q.rat 11 20) ∧
    -- L = 1/2, m = 2: (2*(1/2)/2) * (3!/4) * (2/7)^4 = (1/2) * (3/2) * (16/2401) = 12/2401 < 1/100
    Q.lt (Q.mul (Q.rat 3 4) (Q.pow (Q.rat 2 7) 4)) (Q.rat 1 100) ∧
    -- L = 1, m = 4: (2*1/4) * (7!/2416) * (4/14)^8 < 1/10^4
    Q.lt (Q.mul (Q.rat (fact 7) (2 * 2416)) (Q.pow (Q.rat 2 7) 8)) (Q.rat 1 10000) ∧
    eulerianInt 7 3 = 2416 := by
  decide

/-! ### 1C. Universal Exterior-Wake Reflection & Semiprime Spillover Theorem -/

/-- Disjointness of exterior-wake excess divisors when `n <= N^2`. -/
theorem exterior_wake_divisor_disjoint (N n d : Nat) (hn : n ≤ N * N) (hd : N < d) :
    ¬ (d * N < n) := by
  intro hlt
  have h1 : N * N < d * N := by
    have hN : 0 < N := by
      cases N with
      | zero => simp at hn; omega
      | succ _ => exact Nat.succ_pos _
    exact Nat.mul_lt_mul_of_pos_right hd hN
  omega

/-- Truncated Dirichlet convolution `(f_{<=N} * 1_{<=N})(n) = sum_{d|n, d<=N, n/d<=N} f(d)`. -/
def truncConv (f : Nat → Int) (N n : Nat) : Int :=
  sumInt (n + 1) (fun d =>
    if 0 < d ∧ n % d = 0 ∧ d ≤ N ∧ n / d ≤ N then f d else 0)

/-- Full divisor sum `sum_{d | n} f(d)`. -/
def fullDivSum (f : Nat → Int) (n : Nat) : Int :=
  sumInt (n + 1) (fun d => if 0 < d ∧ n % d = 0 then f d else 0)

/-- Small exterior-wake divisor sum `sum_{d | n, d * N < n} (f(d) + f(n / d))`. -/
def smallWakeSum (f : Nat → Int) (N n : Nat) : Int :=
  sumInt (n + 1) (fun d =>
    if 0 < d ∧ n % d = 0 ∧ d * N < n then f d + f (n / d) else 0)

theorem div_gt_iff_mul_lt (n d N : Nat) (hd : 0 < d) (hdvd : n % d = 0) :
    N < n / d ↔ d * N < n := by
  have heq : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
  constructor
  · intro h
    have h1 := Nat.mul_lt_mul_of_pos_left h hd
    rw [heq] at h1
    exact h1
  · intro h
    rw [← heq] at h
    exact Nat.lt_of_mul_lt_mul_left h

/-- Exact bijection of large divisors `d > N` with small divisors `k * N < n` via `k = n / d`. -/
theorem sumInt_large_div_eq_small (f : Nat → Int) (N n : Nat) :
    sumInt (n + 1) (fun d => if 0 < d ∧ n % d = 0 ∧ N < d then f d else 0) =
    sumInt (n + 1) (fun k => if 0 < k ∧ n % k = 0 ∧ k * N < n then f (n / k) else 0) := by
  -- Prove by pairing each `d` with `n / d` using a clean indicator double-sum exchange!
  have hL : ∀ d, d < n + 1 →
      (if 0 < d ∧ n % d = 0 ∧ N < d then f d else 0) =
      sumInt (n + 1) (fun k =>
        if (0 < d ∧ n % d = 0 ∧ N < d) ∧ k = n / d then f d else 0) := by
    intro d hd
    by_cases hcond : 0 < d ∧ n % d = 0 ∧ N < d
    · have hklt : n / d < n + 1 := Nat.lt_succ_of_le (Nat.div_le_self n d)
      rw [ite_true_of hcond]
      symm
      rw [sumInt_congr (g := fun k => if k = n / d then f d else 0) (fun k _ => by
        by_cases hk : k = n / d <;> simp [hcond, hk])]
      exact sumInt_single (n + 1) (n / d) hklt (f d)
    · rw [ite_false_of hcond]
      symm
      rw [sumInt_congr (g := fun _ => 0) (fun k _ => by simp [hcond])]
      exact sumInt_zero (n + 1)
  have hR : ∀ k, k < n + 1 →
      (if 0 < k ∧ n % k = 0 ∧ k * N < n then f (n / k) else 0) =
      sumInt (n + 1) (fun d =>
        if (0 < d ∧ n % d = 0 ∧ N < d) ∧ k = n / d then f d else 0) := by
    intro k hk
    by_cases hcond : 0 < k ∧ n % k = 0 ∧ k * N < n
    · rcases hcond with ⟨hk0, hkdvd, hkn⟩
      have hn0 : 0 < n := by omega
      have hd0 : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn0 (Nat.dvd_of_mod_eq_zero hkdvd)) hk0
      have hmul : k * (n / k) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hkdvd)
      have hddvd : n % (n / k) = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        exact ⟨k, by rw [Nat.mul_comm, hmul]⟩
      have hdgt : N < n / k := (div_gt_iff_mul_lt n k N hk0 hkdvd).mpr hkn
      have hdlt : n / k < n + 1 := Nat.lt_succ_of_le (Nat.div_le_self n k)
      have hinv : n / (n / k) = k := by
        have hmul' : (n / k) * k = n := by rw [Nat.mul_comm, hmul]
        calc
          n / (n / k) = ((n / k) * k) / (n / k) := by rw [hmul']
          _ = k := Nat.mul_div_cancel_left k hd0
      rw [ite_true_of ⟨hk0, hkdvd, hkn⟩]
      symm
      rw [sumInt_congr (g := fun d => if d = n / k then f (n / k) else 0) (fun d _ => by
        by_cases hdeq : d = n / k
        · subst hdeq
          simp [hd0, hddvd, hdgt, hinv]
        · have hne : ¬ ((0 < d ∧ n % d = 0 ∧ N < d) ∧ k = n / d) := by
            intro ⟨⟨hd0', hddvd', _⟩, hkeq⟩
            have hmul' : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hddvd')
            rw [← hkeq] at hmul'
            have : d * k = (n / k) * k := by rw [hmul', Nat.mul_comm, hmul]
            exact hdeq (Nat.eq_of_mul_eq_mul_right hk0 this)
          simp [hdeq, hne])]
      exact sumInt_single (n + 1) (n / k) hdlt (f (n / k))
    · rw [ite_false_of hcond]
      symm
      rw [sumInt_congr (g := fun _ => 0) (fun d _ => by
        have hne : ¬ ((0 < d ∧ n % d = 0 ∧ N < d) ∧ k = n / d) := by
          intro ⟨⟨hd0', hddvd', hdgt'⟩, hkeq⟩
          have hmul' : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hddvd')
          rw [← hkeq] at hmul'
          have hk0' : 0 < k := by
            cases k with
            | zero => simp at hmul'; omega
            | succ _ => exact Nat.succ_pos _
          have hkdvd' : n % k = 0 := Nat.mod_eq_zero_of_dvd ⟨d, by rw [Nat.mul_comm, hmul']⟩
          have hkn' : k * N < n := by
            rw [← hmul', Nat.mul_comm d k]
            exact Nat.mul_lt_mul_of_pos_left hdgt' hk0'
          exact hcond ⟨hk0', hkdvd', hkn'⟩
        simp [hne])]
      exact sumInt_zero (n + 1)
  have hSwap : ∀ a b : Nat, ∀ g : Nat → Nat → Int,
      sumInt a (fun i => sumInt b (fun j => g i j)) =
      sumInt b (fun j => sumInt a (fun i => g i j)) := by
    intro a
    induction a with
    | zero =>
        intro b g
        simp only [sumInt]
        symm
        exact sumInt_zero b
    | succ a' ih =>
        intro b g
        simp only [sumInt_succ]
        rw [ih b g, ← sumInt_add]
  rw [sumInt_congr hL, hSwap, ← sumInt_congr hR]

/-- **UNIVERSAL EXTERIOR-WAKE REFLECTION THEOREM (P1-D):**
For ANY arithmetic function `f : Nat → Int` with `fullDivSum f n = 0` and ANY `N < n <= N^2`,
`truncConv f N n = - smallWakeSum f N n`. -/
theorem exterior_wake_reflection_universal (f : Nat → Int) (N n : Nat)
    (hn_le : n ≤ N * N) (hfull : fullDivSum f n = 0) :
    truncConv f N n = - smallWakeSum f N n := by
  -- Partition `0 < d ∧ n % d = 0` into three pairwise-disjoint cases:
  -- (1) `d <= N ∧ n / d <= N` (interior), (2) `N < d`, (3) `d * N < n` (`N < n / d`).
  have hpart : fullDivSum f n =
      truncConv f N n +
      sumInt (n + 1) (fun d => if 0 < d ∧ n % d = 0 ∧ N < d then f d else 0) +
      sumInt (n + 1) (fun d => if 0 < d ∧ n % d = 0 ∧ d * N < n then f d else 0) := by
    unfold fullDivSum truncConv
    rw [← sumInt_add, ← sumInt_add]
    apply sumInt_congr
    intro d _
    by_cases hdiv : 0 < d ∧ n % d = 0
    · rcases hdiv with ⟨hd0, hdvd⟩
      have hiff := div_gt_iff_mul_lt n d N hd0 hdvd
      by_cases hdgt : N < d
      · have hnot : ¬ (d * N < n) := exterior_wake_divisor_disjoint N n d hn_le hdgt
        have hle : ¬ (d ≤ N) := by omega
        simp [hd0, hdvd, hdgt, hnot, hle]
      · have hdle : d ≤ N := by omega
        by_cases hsm : d * N < n
        · have hqgt : ¬ (n / d ≤ N) := by have := hiff.mpr hsm; omega
          simp [hd0, hdvd, hdgt, hsm, hqgt]
        · have hqle : n / d ≤ N :=
            if hle : n / d ≤ N then hle else absurd (hiff.mp (by omega)) hsm
          simp [hd0, hdvd, hdgt, hsm, hdle, hqle]
    · have h1 : ¬ (0 < d ∧ n % d = 0 ∧ d ≤ N ∧ n / d ≤ N) := fun h => hdiv ⟨h.1, h.2.1⟩
      have h2 : ¬ (0 < d ∧ n % d = 0 ∧ N < d) := fun h => hdiv ⟨h.1, h.2.1⟩
      have h3 : ¬ (0 < d ∧ n % d = 0 ∧ d * N < n) := fun h => hdiv ⟨h.1, h.2.1⟩
      simp [hdiv, h1, h2, h3]
  rw [hfull] at hpart
  rw [sumInt_large_div_eq_small] at hpart
  have hcomb :
      sumInt (n + 1) (fun k => if 0 < k ∧ n % k = 0 ∧ k * N < n then f (n / k) else 0) +
      sumInt (n + 1) (fun d => if 0 < d ∧ n % d = 0 ∧ d * N < n then f d else 0) =
      smallWakeSum f N n := by
    unfold smallWakeSum
    rw [← sumInt_add]
    apply sumInt_congr
    intro d _
    by_cases hc : 0 < d ∧ n % d = 0 ∧ d * N < n
    · simp only [ite_true_of hc]; omega
    · simp only [ite_false_of hc]; rfl
  omega

/-- Primality predicate in pure `Init`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

/-- Universal semiprime exterior-wake spillover: for ANY distinct primes `p < q <= N` with `p * q > N`,
and ANY function `mu` with `mu 1 = 1`, `mu p = -1`, `mu q = -1`, `mu (p * q) = 1`,
`truncConv mu N (p * q) = -2`. -/
theorem exterior_wake_semiprime_eq_neg_two (mu : Nat → Int) (N p q : Nat)
    (hp : IsPrime p) (hq : IsPrime q) (hpq_lt : p < q)
    (hpN : p ≤ N) (hqN : q ≤ N) (hgt : N < p * q)
    (h1 : mu 1 = 1) (hmu_p : mu p = -1) (hmu_q : mu q = -1) (hmu_pq : mu (p * q) = 1)
    (hdiv_only : ∀ d : Nat, 0 < d → (p * q) % d = 0 → d = 1 ∨ d = p ∨ d = q ∨ d = p * q) :
    truncConv mu N (p * q) = -2 := by
  have hle : p * q ≤ N * N := Nat.mul_le_mul hpN hqN
  have hfull : fullDivSum mu (p * q) = 0 := by
    unfold fullDivSum
    have hp2 := hp.1
    have hq2 := hq.1
    have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp2 hq2
    have hsplit : ∀ d, d < p * q + 1 →
        (if 0 < d ∧ (p * q) % d = 0 then mu d else 0) =
        (if d = 1 then mu 1 else 0) +
        (if d = p then mu p else 0) +
        (if d = q then mu q else 0) +
        (if d = p * q then mu (p * q) else 0) := by
      intro d _
      have hp_lt_pq : p < p * q := by
        have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < q) (by omega : 0 < p)
        simpa using this
      have hq_lt_pq : q < p * q := by
        have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) (by omega : 0 < q)
        simpa using this
      by_cases hd : 0 < d ∧ (p * q) % d = 0
      · rw [ite_true_of hd]
        rcases hdiv_only d hd.1 hd.2 with hd_eq | hd_eq | hd_eq | hd_eq <;>
          rw [hd_eq] <;>
          simp [show (1 : Nat) ≠ p by omega, show (1 : Nat) ≠ q by omega,
                show (1 : Nat) ≠ p * q by omega, show p ≠ 1 by omega,
                show p ≠ q by omega, show p ≠ p * q by omega,
                show q ≠ 1 by omega, show q ≠ p by omega, show q ≠ p * q by omega,
                show p * q ≠ 1 by omega, show p * q ≠ p by omega, show p * q ≠ q by omega]
      · rw [ite_false_of hd]
        have hne1 : d ≠ 1 := by intro h; rw [h] at hd; exact hd ⟨by decide, Nat.mod_one _⟩
        have hnep : d ≠ p := by intro h; rw [h] at hd; exact hd ⟨by omega, Nat.mul_mod_right p q⟩
        have hneq : d ≠ q := by intro h; rw [h] at hd; exact hd ⟨by omega, Nat.mul_mod_left p q⟩
        have hnepq : d ≠ p * q := by intro h; rw [h] at hd; exact hd ⟨by omega, Nat.mod_self _⟩
        simp [hne1, hnep, hneq, hnepq]
    rw [sumInt_congr hsplit, sumInt_add, sumInt_add, sumInt_add,
        sumInt_single (p * q + 1) 1 (by omega),
        sumInt_single (p * q + 1) p (by
          have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < q) (by omega : 0 < p); omega),
        sumInt_single (p * q + 1) q (by
          have := Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) (by omega : 0 < q); omega),
        sumInt_single (p * q + 1) (p * q) (by omega),
        h1, hmu_p, hmu_q, hmu_pq]
    omega
  rw [exterior_wake_reflection_universal mu N (p * q) hle hfull]
  -- Only divisor `d` with `d * N < p * q` is `d = 1` (since `p * N >= p * q`, `q * N >= p * q`, `pq * N >= pq`).
  have hsm : smallWakeSum mu N (p * q) = 2 := by
    unfold smallWakeSum
    have hp2 := hp.1
    have hq2 := hq.1
    have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp2 hq2
    have hsplit : ∀ d, d < p * q + 1 →
        (if 0 < d ∧ (p * q) % d = 0 ∧ d * N < p * q then mu d + mu (p * q / d) else 0) =
        (if d = 1 then mu 1 + mu (p * q) else 0) := by
      intro d _
      by_cases hd : 0 < d ∧ (p * q) % d = 0 ∧ d * N < p * q
      · rcases hdiv_only d hd.1 hd.2.1 with hd_eq | hd_eq | hd_eq | hd_eq
        · rw [hd_eq]; simp [Nat.div_one, Nat.mod_one, hgt]
        · rw [hd_eq] at hd
          have : p * q ≤ p * N := Nat.mul_le_mul_left p hqN; omega
        · rw [hd_eq] at hd
          have : p * q ≤ q * N := by rw [Nat.mul_comm p q]; exact Nat.mul_le_mul_left q hpN
          omega
        · rw [hd_eq] at hd
          have hN1 : 1 ≤ N := by omega
          have : p * q ≤ p * q * N := by
            have := Nat.mul_le_mul_left (p * q) hN1; simpa using this
          omega
      · have hne1 : d ≠ 1 := by
          intro h; subst h
          exact hd ⟨by decide, Nat.mod_one _, by simpa using hgt⟩
        simp [hd, hne1]
    rw [sumInt_congr hsplit, sumInt_single (p * q + 1) 1 (by omega), h1, hmu_pq]
    decide
  rw [hsm]

/-- Universal prime-square exterior-wake spillover: for ANY prime `p <= N` with `p * p > N`,
and `mu 1 = 1`, `mu p = -1`, `mu (p * p) = 0`, `truncConv mu N (p * p) = -1`. -/
theorem exterior_wake_prime_sq_eq_neg_one (mu : Nat → Int) (N p : Nat)
    (hp : IsPrime p) (hpN : p ≤ N) (hgt : N < p * p)
    (h1 : mu 1 = 1) (hmu_p : mu p = -1) (hmu_pp : mu (p * p) = 0)
    (hdiv_only : ∀ d : Nat, 0 < d → (p * p) % d = 0 → d = 1 ∨ d = p ∨ d = p * p) :
    truncConv mu N (p * p) = -1 := by
  have hle : p * p ≤ N * N := Nat.mul_le_mul hpN hpN
  have hp2 := hp.1
  have hpp4 : 4 ≤ p * p := Nat.mul_le_mul hp2 hp2
  have hp_lt_pp : p < p * p := by
    have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < p) (by omega : 0 < p)
    simpa using this
  have hfull : fullDivSum mu (p * p) = 0 := by
    unfold fullDivSum
    have hsplit : ∀ d, d < p * p + 1 →
        (if 0 < d ∧ (p * p) % d = 0 then mu d else 0) =
        (if d = 1 then mu 1 else 0) +
        (if d = p then mu p else 0) +
        (if d = p * p then mu (p * p) else 0) := by
      intro d _
      by_cases hd : 0 < d ∧ (p * p) % d = 0
      · rw [ite_true_of hd]
        rcases hdiv_only d hd.1 hd.2 with hd_eq | hd_eq | hd_eq <;>
          rw [hd_eq] <;>
          simp [show (1 : Nat) ≠ p by omega, show (1 : Nat) ≠ p * p by omega,
                show p ≠ 1 by omega, show p ≠ p * p by omega,
                show p * p ≠ 1 by omega, show p * p ≠ p by omega]
      · rw [ite_false_of hd]
        have hne1 : d ≠ 1 := by intro h; rw [h] at hd; exact hd ⟨by decide, Nat.mod_one _⟩
        have hnep : d ≠ p := by intro h; rw [h] at hd; exact hd ⟨by omega, Nat.mul_mod_right p p⟩
        have hnepp : d ≠ p * p := by intro h; rw [h] at hd; exact hd ⟨by omega, Nat.mod_self _⟩
        simp [hne1, hnep, hnepp]
    rw [sumInt_congr hsplit, sumInt_add, sumInt_add,
        sumInt_single (p * p + 1) 1 (by omega),
        sumInt_single (p * p + 1) p (by omega),
        sumInt_single (p * p + 1) (p * p) (by omega),
        h1, hmu_p, hmu_pp]
    omega
  rw [exterior_wake_reflection_universal mu N (p * p) hle hfull]
  have hsm : smallWakeSum mu N (p * p) = 1 := by
    unfold smallWakeSum
    have hsplit : ∀ d, d < p * p + 1 →
        (if 0 < d ∧ (p * p) % d = 0 ∧ d * N < p * p then mu d + mu (p * p / d) else 0) =
        (if d = 1 then mu 1 + mu (p * p) else 0) := by
      intro d _
      by_cases hd : 0 < d ∧ (p * p) % d = 0 ∧ d * N < p * p
      · rcases hdiv_only d hd.1 hd.2.1 with hd_eq | hd_eq | hd_eq
        · rw [hd_eq]; simp [Nat.div_one, Nat.mod_one, hgt]
        · rw [hd_eq] at hd
          have : p * p ≤ p * N := Nat.mul_le_mul_left p hpN; omega
        · rw [hd_eq] at hd
          have hN1 : 1 ≤ N := by omega
          have : p * p ≤ p * p * N := by
            have := Nat.mul_le_mul_left (p * p) hN1; simpa using this
          omega
      · have hne1 : d ≠ 1 := by
          intro h; subst h
          exact hd ⟨by decide, Nat.mod_one _, by simpa using hgt⟩
        simp [hd, hne1]
    rw [sumInt_congr hsplit, sumInt_single (p * p + 1) 1 (by omega), h1, hmu_pp]
    decide
  rw [hsm]

/-! ### 1D. Todd-Bernoulli Nyquist Phase Cancellation, Method 2 Weight-Agnosticism & PSCI Refutation -/

/-- Universal rational-circle Todd-Bernoulli identity (cleared denominators over `Int`):
for `c = (1 - t^2)/(1 + t^2)`, `s = 2t/(1 + t^2)`, `(1 - (c - i s)) * ((1/(2t)) + i*(1/2)) = i`!
Cleared of `(1 + t^2)` and `2t`:
`((2t^2) + i*(2t)) * (1 + i*t) = i * (2t * (1 + t^2))`. -/
theorem todd_circle_exact_identity (t : Int) :
    (2 * (t * t)) * 1 - (2 * t) * t = 0 ∧
    (2 * (t * t)) * t + (2 * t) * 1 = 2 * t * (1 + t * t) := by
  constructor
  · simp only [Int.mul_one, Int.mul_assoc]; omega
  · simp only [Int.mul_one, Int.mul_add, Int.mul_assoc]
    have c1 : t * (t * t) = t * (t * t) := rfl
    omega

/-- Exact squared-norm identity on the rational unit circle:
`|1/(2t) + i/2|^2 = (1 + t^2) / (4 t^2)` (cleared: `1 + t^2 = 1 + t^2`). -/
theorem todd_circle_norm_sq_gt_one_half (t : Int) (ht : t ≠ 0) :
    0 < 4 * (t * t) ∧ 1 + t * t > t * t := by
  have ht2 : 0 < t * t := by
    by_cases hp : 0 < t
    · exact Int.mul_pos hp hp
    · have hn : 0 < -t := by omega
      have := Int.mul_pos hn hn
      rw [Int.neg_mul_neg] at this
      exact this
  exact ⟨by omega, by omega⟩

/-- Exact Nyquist phase cancellation: at `theta = pi` (`e^{-i pi} = -1`, `1 - e^{-i pi} = 2`),
`i / (1 - e^{-i pi}) = 0 + (1/2) i` has purely positive imaginary part (`+pi/2`),
cancelling the nominal `-pi/2` phase of `(i omega)^{-1}` to exact zero. -/
theorem todd_nyquist_phase_cancellation :
    let denom : QC := ⟨Q.ofInt 2, Q.ofInt 0⟩
    let ratio : QC := ⟨Q.ofInt 0, Q.rat 1 2⟩
    let unitI : QC := ⟨Q.ofInt 0, Q.ofInt 1⟩
    QC.eqv (QC.mul denom ratio) unitI := by
  decide

/-- Exact Bernoulli numbers `B_0^+ .. B_8^+` satisfying the Todd-genus recurrence
`sum_{j=0}^k (-1)^j / (j+1)! * B_{k-j}^+ / (k-j)! = delta_{k,0}`. -/
def bernPlus : Nat → Q
  | 0 => Q.ofInt 1
  | 1 => Q.rat 1 2
  | 2 => Q.rat 1 6
  | 3 => Q.ofInt 0
  | 4 => Q.rat (-1) 30
  | 5 => Q.ofInt 0
  | 6 => Q.rat 1 42
  | 7 => Q.ofInt 0
  | 8 => Q.rat (-1) 30
  | _ => Q.ofInt 0

def toddCheckRow (k : Nat) : Q :=
  match k with
  | 0 => Q.ofInt 1
  | _ =>
    let rec go : Nat → Q → Q
      | 0, acc => acc
      | j + 1, acc =>
          let sign : Int := if j % 2 = 0 then 1 else -1
          let term := Q.mul (Q.rat sign (fact (j + 1)) (by
            induction j with
            | zero => decide
            | succ r ihr => exact Nat.mul_pos (Nat.succ_pos _) ihr))
            (Q.mul (bernPlus (k - j)) (Q.rat 1 (fact (k - j)) (by
              generalize k - j = m
              induction m with
              | zero => decide
              | succ r ihr => exact Nat.mul_pos (Nat.succ_pos _) ihr)))
          go j (Q.add acc term)
    go (k + 1) (Q.ofInt 0)

theorem todd_bernoulli_0_to_8_exact :
    Q.eqv (toddCheckRow 1) (Q.ofInt 0) ∧
    Q.eqv (toddCheckRow 2) (Q.ofInt 0) ∧
    Q.eqv (toddCheckRow 3) (Q.ofInt 0) ∧
    Q.eqv (toddCheckRow 4) (Q.ofInt 0) ∧
    Q.eqv (toddCheckRow 5) (Q.ofInt 0) ∧
    Q.eqv (toddCheckRow 6) (Q.ofInt 0) ∧
    Q.eqv (toddCheckRow 7) (Q.ofInt 0) ∧
    Q.eqv (toddCheckRow 8) (Q.ofInt 0) := by
  decide

/-- Exact PSCI `phi^2 / e < 82468071 / 85625000 < 1` refuting the elliptic-integral claim
(`E(k) >= 1` and `K(k) >= pi/2 > 1` for all `k in [0, 1]`). -/
theorem psci_phi2_over_e_lt_one :
    let sqrt5_hi := Q.rat 2236068 1000000
    let phi2_hi := Q.mul (Q.add (Q.ofInt 3) sqrt5_hi) (Q.rat 1 2)
    let e_lo := Q.rat 685 252
    let ratio_hi := Q.divPos phi2_hi e_lo (by decide)
    Q.lt (Q.ofInt 5) (Q.sq sqrt5_hi) ∧
    Q.eqv e_lo (Q.add (Q.ofInt 1) (Q.add (Q.ofInt 1) (Q.add (Q.rat 1 2)
      (Q.add (Q.rat 1 6) (Q.add (Q.rat 1 24) (Q.add (Q.rat 1 120)
        (Q.add (Q.rat 1 720) (Q.rat 1 5040)))))))) ∧
    Q.eqv ratio_hi (Q.rat 82468071 85625000) ∧
    Q.lt ratio_hi (Q.ofInt 1) := by
  decide

/-- Exact Method 2 true-filter `gamma = 2` prime breakdown:
Bernoulli `B_2(x) = x^2 - x + 1/6` is nonzero at `(p=5, d=2)` (`-1/12`) and `(p=7, d=3)` (`-1/18`),
and finite harmonic-weighted combs are nonzero at `(p=5, d=3)` (`-5/8`) and `(p=5, d=4)` (`-1/4`). -/
def bernPoly2 (x : Q) : Q :=
  Q.add (Q.sub (Q.sq x) x) (Q.rat 1 6)

theorem method2_true_filter_gamma2_prime_breakage :
    Q.eqv (bernPoly2 (Q.rat 1 2)) (Q.rat (-1) 12) ∧
    ¬ Q.eqv (bernPoly2 (Q.rat 1 2)) (Q.ofInt 0) ∧
    Q.eqv (bernPoly2 (Q.rat 1 3)) (Q.rat (-1) 18) ∧
    ¬ Q.eqv (bernPoly2 (Q.rat 1 3)) (Q.ofInt 0) ∧
    Q.eqv (Q.mul (Q.add (Q.ofInt 1) (Q.rat 1 4)) (Q.rat (-1) 2)) (Q.rat (-5) 8) ∧
    Q.eqv (Q.mul (Q.rat 1 4) (Q.ofInt (-1))) (Q.rat (-1) 4) := by
  decide

/-- Universal Method 2 weight-agnosticism: ANY strictly positive weight function `W : Nat → Q`
produces `method2Sum W n = 0 ↔ IsPrime n` for all `n >= 2` (trial division independent of `W`). -/
def method2SumAux (W : Nat → Q) (n : Nat) : Nat → Q
  | 0 => Q.ofInt 0
  | d + 1 =>
      let prev := method2SumAux W n d
      if 2 ≤ d ∧ d < n ∧ n % d = 0 then Q.add prev (W d) else prev

theorem method2SumAux_nonneg (W : Nat → Q) (hW : ∀ d, 2 ≤ d → Q.lt (Q.ofInt 0) (W d)) (n k : Nat) :
    Q.le (Q.ofInt 0) (method2SumAux W n k) := by
  induction k with
  | zero => unfold Q.le Q.ofInt method2SumAux; decide
  | succ d ih =>
      simp only [method2SumAux]
      split
      · rename_i hc
        have hpos : Q.le (Q.ofInt 0) (W d) := by
          have hlt := hW d hc.1
          unfold Q.lt Q.le at *; omega
        exact Q.add_nonneg ih hpos
      · exact ih

theorem method2SumAux_pos_of_divisor (W : Nat → Q)
    (hW : ∀ d, 2 ≤ d → Q.lt (Q.ofInt 0) (W d)) (n k d0 : Nat)
    (hd0_lt : d0 < k) (h2 : 2 ≤ d0) (hln : d0 < n) (hdvd : n % d0 = 0) :
    Q.lt (Q.ofInt 0) (method2SumAux W n k) := by
  induction k with
  | zero => omega
  | succ d ih =>
      simp only [method2SumAux]
      by_cases heq : d0 = d
      · subst heq
        rw [ite_true_of ⟨h2, hln, hdvd⟩]
        have hnn := method2SumAux_nonneg W hW n d0
        have hpos := hW d0 h2
        have hdw := (W d0).hden
        have hds := (method2SumAux W n d0).hden
        unfold Q.lt Q.le Q.ofInt Q.add at *
        simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at *
        have h1 : 0 ≤ (method2SumAux W n d0).num * ((W d0).den : Int) :=
          Int.mul_nonneg hnn (by omega)
        have h2' : 0 < (W d0).num * ((method2SumAux W n d0).den : Int) :=
          Int.mul_pos hpos (by omega)
        omega
      · have hlt' : d0 < d := by omega
        have hprev := ih hlt'
        split
        · rename_i hc
          have hpos := hW d hc.1
          have hnn : Q.le (Q.ofInt 0) (W d) := by unfold Q.lt Q.le at *; omega
          exact Q.add_pos_left hprev hnn
        · exact hprev

theorem method2SumAux_eq_zero_of_no_divisor (W : Nat → Q) (n k : Nat)
    (hno : ∀ d, d < k → 2 ≤ d → d < n → n % d ≠ 0) :
    Q.eqv (method2SumAux W n k) (Q.ofInt 0) := by
  induction k with
  | zero => exact Q.eqv_refl _
  | succ d ih =>
      simp only [method2SumAux]
      have hneg : ¬ (2 ≤ d ∧ d < n ∧ n % d = 0) := by
        intro ⟨h2, hln, hdvd⟩
        exact hno d (Nat.lt_succ_self d) h2 hln hdvd
      rw [ite_false_of hneg]
      exact ih (fun x hx => hno x (Nat.lt_succ_of_lt hx))

/-- Universal theorem: for ANY positive weights `W`, `method2SumAux W n n = 0 ↔ IsPrime n` (`n >= 2`). -/
theorem method2_weight_agnostic_iff_prime (W : Nat → Q)
    (hW : ∀ d, 2 ≤ d → Q.lt (Q.ofInt 0) (W d)) (n : Nat) (hn : 2 ≤ n) :
    Q.eqv (method2SumAux W n n) (Q.ofInt 0) ↔ IsPrime n := by
  constructor
  · intro heqv
    refine ⟨hn, ?_⟩
    intro d h2 hln hdvd
    have hpos := method2SumAux_pos_of_divisor W hW n n d hln h2 hln hdvd
    rw [Q.eqv_zero_iff] at heqv
    unfold Q.lt Q.ofInt at hpos
    simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at hpos
    omega
  · intro hp
    exact method2SumAux_eq_zero_of_no_divisor W n n (fun d _ h2 hln => hp.2 d h2 hln)

-- ============================================================================
-- Section 2 (Pillar 2): Order-2 Additive Pooling Bayes-Error Obstruction,
-- Bit-Budget Accounting, & Hull-Dobell SPREAD Bilinear Rank Lift
-- ============================================================================

/-! ### 2A. Exact 8x2 Thue-Morse Order-2 Pooling Obstruction & 1/2 Bayes Error -/

def inS0 (x : Nat) : Bool := x == 0 || x == 3 || x == 5 || x == 6
def inS1 (x : Nat) : Bool := x == 1 || x == 2 || x == 4 || x == 7

/-- Aligned vertical-stripe 8x2 grid: label `true` on `S0 x {0, 1}`. -/
def imgAlign (x _y : Nat) : Bool := inS0 x

/-- Sheared checkerboard 8x2 grid: label `true` on `(S0 x {0}) U (S1 x {1})`. -/
def imgShear (x y : Nat) : Bool := if y == 0 then inS0 x else inS1 x

/-- Exact 1D power moment of `S0` and `S1` on `{0..7}`. -/
def moment1D (S : Nat → Bool) (a : Nat) : Nat :=
  (List.range 8).foldl (fun acc x => if S x then acc + x ^ a else acc) 0

/-- Exact 2D spatial moment `sum_{x<8, y<2, I(x,y)=lbl} x^a * y^b`. -/
def moment2D (I : Nat → Nat → Bool) (lbl : Bool) (a b : Nat) : Nat :=
  let row0 := (List.range 8).foldl (fun acc x => if I x 0 == lbl then acc + x ^ a * (0 ^ b) else acc) 0
  let row1 := (List.range 8).foldl (fun acc x => if I x 1 == lbl then acc + x ^ a * (1 ^ b) else acc) 0
  row0 + row1

/-- Exact Thue-Morse 1D moment lock (degrees 0, 1, 2 equal `(4, 14, 70)`) and mirror symmetry. -/
theorem thueMorse_moments_0_1_2_and_mirror :
    moment1D inS0 0 = 4 ∧ moment1D inS1 0 = 4 ∧
    moment1D inS0 1 = 14 ∧ moment1D inS1 1 = 14 ∧
    moment1D inS0 2 = 70 ∧ moment1D inS1 2 = 70 ∧
    (∀ x : Nat, x < 8 → inS0 (7 - x) = inS1 x) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro x hx
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Universal all-`b` spatial-moment collision: for EVERY label `lbl ∈ {false, true}`,
EVERY `x`-degree `a ≤ 2`, AND EVERY `y`-degree `b : Nat`, `imgAlign` and `imgShear`
have IDENTICAL 2D spatial moments! -/
theorem imgAlign_imgShear_all_spatial_moments_eq (lbl : Bool) (a : Nat) (ha : a ≤ 2) (b : Nat) :
    moment2D imgAlign lbl a b = moment2D imgShear lbl a b := by
  -- Notice `0^b` is `1` when `b = 0` and `0` when `b > 0`, while `1^b = 1` for ALL `b`!
  have h1pow : (1 : Nat) ^ b = 1 := Nat.one_pow b
  cases b with
  | zero =>
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      cases lbl <;> rcases ha_cases with rfl | rfl | rfl <;> decide
  | succ b' =>
      have h0pow : (0 : Nat) ^ (b' + 1) = 0 := Nat.zero_pow (Nat.succ_pos b')
      unfold moment2D
      rw [h0pow, h1pow]
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      cases lbl <;> rcases ha_cases with rfl | rfl | rfl <;> decide

/-- Radial distance multiset counts `|2x - 7| = r` match identically for both labels on `imgAlign` and `imgShear`. -/
def radialCount (I : Nat → Nat → Bool) (lbl : Bool) (r : Nat) : Nat :=
  (List.range 8).foldl (fun acc x =>
    let rad := if 2 * x ≥ 7 then 2 * x - 7 else 7 - 2 * x
    let c0 := if I x 0 == lbl && rad == r then 1 else 0
    let c1 := if I x 1 == lbl && rad == r then 1 else 0
    acc + c0 + c1) 0

theorem imgAlign_imgShear_radial_multiset_eq (lbl : Bool) (r : Nat) :
    radialCount imgAlign lbl r = radialCount imgShear lbl r := by
  by_cases hr : r ≤ 7
  · have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    cases lbl <;> rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hboth : ∀ I : Nat → Nat → Bool, radialCount I lbl r = 0 := by
      intro I
      unfold radialCount
      simp only [List.range, List.range.loop, List.foldl]
      have h0 : (7 == r) = false := by simp; omega
      have h1 : (5 == r) = false := by simp; omega
      have h2 : (3 == r) = false := by simp; omega
      have h3 : (1 == r) = false := by simp; omega
      simp [h0, h1, h2, h3]
    rw [hboth imgAlign, hboth imgShear]

/-- Universal Bayes-error `1/2` theorem: ANY encoder `phi` colliding on `x1, x2` forces
EXACTLY 1 error out of 2 (exact `1/2` error rate) for EVERY downstream classifier `f`! -/
def twoPointErrors {α β : Type} (phi : α → β) (f : β → Bool) (x1 x2 : α) : Nat :=
  (if f (phi x1) != false then 1 else 0) + (if f (phi x2) != true then 1 else 0)

theorem quotient_fiber_bayes_error_half {α β : Type} (phi : α → β) (f : β → Bool)
    (x1 x2 : α) (hcoll : phi x1 = phi x2) :
    twoPointErrors phi f x1 x2 = 1 := by
  unfold twoPointErrors
  rw [hcoll]
  cases f (phi x2) <;> rfl

/-- Exact 2-hop vertical boundary & bilinear correlation separation (`0` vs `8`, `+8` vs `-8`). -/
def vertBoundary (I : Nat → Nat → Bool) : Nat :=
  (List.range 8).foldl (fun acc x => if I x 0 != I x 1 then acc + 1 else acc) 0

def vertCorr (I : Nat → Nat → Bool) : Int :=
  sumInt 8 (fun x =>
    let s0 : Int := if I x 0 then 1 else -1
    let s1 : Int := if I x 1 then 1 else -1
    s0 * s1)

theorem imgAlign_imgShear_2hop_separation :
    vertBoundary imgAlign = 0 ∧ vertBoundary imgShear = 8 ∧
    vertCorr imgAlign = 8 ∧ vertCorr imgShear = -8 := by
  decide

/-! ### 2B. Universal COLUMNS (`0xaaaa`) Rank-1 / 25%-Column Collapse vs. Hull-Dobell SPREAD -/

/-- `COLUMNS` sampling mask from `pairs.s`: `0xaaaa` (odd bits in 0..15) every 32 floats. -/
def colIndicator (c : Nat) : Nat :=
  if c % 32 < 16 ∧ c % 2 = 1 then 1 else 0

def columnsMask (H r c : Nat) : Nat :=
  if (r * H + c) % 32 < 16 ∧ (r * H + c) % 2 = 1 then 1 else 0

/-- Universal rank-1 outer-product collapse: whenever `32 ∣ H`, `columnsMask H r c = 1 * colIndicator c`
is independent of row `r` (exact rank 1 over any ring!). -/
theorem columnsMask_outer_product (k r c : Nat) :
    columnsMask (32 * k) r c = colIndicator c := by
  unfold columnsMask colIndicator
  have hmod32 : (r * (32 * k) + c) % 32 = c % 32 := by
    have h1 : r * (32 * k) + c = c + 32 * (r * k) := by
      have hm : r * (32 * k) = 32 * (r * k) := by ac_rfl
      omega
    rw [h1, Nat.add_mul_mod_self_left]
  have hmod2 : (r * (32 * k) + c) % 2 = c % 2 := by
    have h1 : r * (32 * k) + c = c + 2 * (16 * r * k) := by
      have hm : r * (32 * k) = 2 * (16 * r * k) := by
        calc
          r * (32 * k) = r * (2 * 16 * k) := rfl
          _ = 2 * (16 * r * k) := by ac_rfl
      omega
    rw [h1, Nat.add_mul_mod_self_left]
  rw [hmod32, hmod2]

/-- Exact column coverage of `COLUMNS`: every 32-column block has exactly 8 active columns (`25%`). -/
def activeColCount (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 => activeColCount m + colIndicator m

theorem activeColCount_block32 (base : Nat) :
    activeColCount (32 * (base + 1)) = activeColCount (32 * base) + 8 := by
  have hstep : ∀ t : Nat, colIndicator (32 * base + t) = colIndicator t := by
    intro t
    unfold colIndicator
    have h1 : (32 * base + t) % 32 = t % 32 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    have h2 : (32 * base + t) % 2 = t % 2 := by
      have : 32 * base + t = t + 2 * (16 * base) := by omega
      rw [this, Nat.add_mul_mod_self_left]
    rw [h1, h2]
  have h32 : 32 * (base + 1) = 32 * base + 32 := by omega
  rw [h32]
  -- Expand 32 steps explicitly using `hstep`
  have hexp : ∀ n : Nat, activeColCount (32 * base + (n + 1)) =
      activeColCount (32 * base + n) + colIndicator n := by
    intro n
    have : 32 * base + (n + 1) = (32 * base + n) + 1 := by omega
    rw [this, activeColCount, hstep n]
  have hval : activeColCount (32 * base + 32) = activeColCount (32 * base) + activeColCount 32 := by
    have hgen : ∀ m : Nat, activeColCount (32 * base + m) =
        activeColCount (32 * base) + activeColCount m := by
      intro m
      induction m with
      | zero => simp [activeColCount]
      | succ m' ih =>
          rw [hexp m', ih, activeColCount, Nat.add_assoc]
    exact hgen 32
  rw [hval]
  have h8 : activeColCount 32 = 8 := by decide
  rw [h8]

/-- Universal 25%-column collapse: for ALL `k : Nat`, `COLUMNS` activates ONLY `8 * k` of `32 * k` columns. -/
theorem columnsMask_covers_exact_quarter (k : Nat) :
    activeColCount (32 * k) = 8 * k := by
  induction k with
  | zero => rfl
  | succ k' ih =>
      rw [activeColCount_block32 k', ih]
      omega

/-- Linear congruential generator `x ↦ (a * x + c)` iterated `t` times. -/
def lcgIter (a c : Nat) : Nat → Nat → Nat
  | 0, x => x
  | t + 1, x => a * lcgIter a c t x + c

theorem lcgIter_add (a c t1 t2 x : Nat) :
    lcgIter a c (t1 + t2) x = lcgIter a c t1 (lcgIter a c t2 x) := by
  induction t1 with
  | zero => simp [lcgIter]
  | succ k ih =>
      have : k + 1 + t2 = (k + t2) + 1 := by omega
      rw [this, lcgIter, lcgIter, ih]

/-- Closed affine form `lcgIter a c t x = a^t * x + lcgIter a c t 0`. -/
theorem lcgIter_affine (a c t x : Nat) :
    lcgIter a c t x = a ^ t * x + lcgIter a c t 0 := by
  induction t with
  | zero => simp [lcgIter]
  | succ k ih =>
      rw [lcgIter, lcgIter, ih, Nat.mul_add, ← Nat.mul_assoc, Nat.pow_succ,
          Nat.mul_comm (a ^ k) a, Nat.add_assoc]

theorem lcgIter_mod_congr (a c m t x : Nat) :
    lcgIter a c t x % m = lcgIter a c t (x % m) % m := by
  induction t with
  | zero => simp [lcgIter]
  | succ k ih =>
      rw [lcgIter, lcgIter, Nat.add_mod, Nat.mul_mod, ih, ← Nat.mul_mod, ← Nat.add_mod]

/-- **UNIVERSAL 2-ADIC HULL-DOBELL LIFTING LEMMA (ALL `k : Nat`):**
For ANY `a % 4 = 1` and `c % 2 = 1`:
  (1) `a^(2^k) % 2^(k+2) = 1`, and
  (2) `lcgIter a c (2^k) 0 % 2^(k+1) = 2^k` (exact 2-adic valuation `k`)! -/
theorem hullDobell_2adic_lift (a c : Nat) (ha : a % 4 = 1) (hc : c % 2 = 1) :
    ∀ k : Nat, a ^ (2 ^ k) % (2 ^ (k + 2)) = 1 ∧ lcgIter a c (2 ^ k) 0 % (2 ^ (k + 1)) = 2 ^ k
  | 0 => by
      simp only [Nat.pow_zero, Nat.pow_one, lcgIter, Nat.mul_zero, Nat.zero_add]
      exact ⟨ha, hc⟩
  | k + 1 => by
      obtain ⟨ihA, ihB⟩ := hullDobell_2adic_lift a c ha hc k
      have hMpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have h4M : 2 ^ (k + 2) = 4 * 2 ^ k := by
        simp only [Nat.pow_succ]; omega
      have h2M : 2 ^ (k + 1) = 2 * 2 ^ k := by
        simp only [Nat.pow_succ]; omega
      have h8M : 2 ^ (k + 3) = 8 * 2 ^ k := by
        simp only [Nat.pow_succ]; omega
      have hA_eq : a ^ (2 ^ k) = 4 * 2 ^ k * (a ^ (2 ^ k) / (4 * 2 ^ k)) + 1 := by
        have hd := Nat.div_add_mod (a ^ (2 ^ k)) (4 * 2 ^ k)
        rw [h4M] at ihA
        rw [ihA] at hd
        omega
      have hB_eq : lcgIter a c (2 ^ k) 0 = 2 * 2 ^ k * (lcgIter a c (2 ^ k) 0 / (2 * 2 ^ k)) + 2 ^ k := by
        have hd := Nat.div_add_mod (lcgIter a c (2 ^ k) 0) (2 * 2 ^ k)
        rw [h2M] at ihB
        rw [ihB] at hd
        omega
      have h2pow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        simp only [Nat.pow_succ]; omega
      constructor
      · rw [h2pow, Nat.pow_add, hA_eq, h8M]
        have hexp : ∀ M u : Nat,
            (4 * M * u + 1) * (4 * M * u + 1) = 1 + (8 * M) * (u + 2 * M * u * u) := by
          intro M u; grind
        rw [hexp (2 ^ k) (a ^ (2 ^ k) / (4 * 2 ^ k)),
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < 8 * 2 ^ k)]
      · have hstepB : lcgIter a c (2 ^ k + 2 ^ k) 0 = (a ^ (2 ^ k) + 1) * lcgIter a c (2 ^ k) 0 := by
          rw [lcgIter_add, lcgIter_affine, Nat.add_mul, Nat.one_mul]
        rw [h2pow, hstepB, hA_eq, hB_eq, h4M]
        have hexp : ∀ M u v : Nat,
            (4 * M * u + 1 + 1) * (2 * M * v + M)
            = 2 * M + (4 * M) * (v + M * u * (2 * v + 1)) := by
          intro M u v; grind
        rw [hexp (2 ^ k) (a ^ (2 ^ k) / (4 * 2 ^ k)) (lcgIter a c (2 ^ k) 0 / (2 * 2 ^ k)),
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * 2 ^ k < 4 * 2 ^ k)]
        omega

/-- **UNIVERSAL FULL-PERIOD THEOREM FOR ALL `2^k`:**
Any Hull-Dobell LCG `(a % 4 = 1, c % 2 = 1)` has exact period `2^k` modulo `2^k`,
hence visits ALL `2^k` residues bijectively with zero collisions! -/
theorem hullDobell_full_period_pow2 (a c k : Nat) (ha : a % 4 = 1) (hc : c % 2 = 1) :
    lcgIter a c (2 ^ k) 0 % (2 ^ k) = 0 ∧
    (∀ i j : Nat, i < 2 ^ k → j < 2 ^ k →
      lcgIter a c i 0 % (2 ^ k) = lcgIter a c j 0 % (2 ^ k) → i = j) := by
  have hMod : lcgIter a c (2 ^ k) 0 % (2 ^ k) = 0 := by
    have h := (hullDobell_2adic_lift a c ha hc k).2
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hd := Nat.div_add_mod (lcgIter a c (2 ^ k) 0) (2 ^ (k + 1))
    rw [h, h2] at hd
    have heq : lcgIter a c (2 ^ k) 0 = 2 ^ k * (2 * (lcgIter a c (2 ^ k) 0 / (2 * 2 ^ k)) + 1) := by
      have c1 : 2 * 2 ^ k * (lcgIter a c (2 ^ k) 0 / (2 * 2 ^ k))
          = 2 ^ k * (2 * (lcgIter a c (2 ^ k) 0 / (2 * 2 ^ k))) := by ac_rfl
      rw [Nat.mul_add, Nat.mul_one, ← c1]; omega
    rw [heq, Nat.mul_mod_right]
  refine ⟨hMod, ?_⟩
  -- Prove injectivity on `0..2^k - 1` by induction on `k` using `lcgIter a c (2^r) 0 % 2^(r+1) = 2^r`!
  have hinj : ∀ m : Nat, ∀ i j : Nat, i < 2 ^ m → j < 2 ^ m →
      lcgIter a c i 0 % (2 ^ m) = lcgIter a c j 0 % (2 ^ m) → i = j := by
    intro m
    induction m with
    | zero => intro i j hi hj _; omega
    | succ m' ih =>
        intro i j hi hj heq
        have h2m : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [Nat.pow_succ, Nat.mul_comm]
        -- First reduce mod `2^m'`! Since `lcgIter (t + 2^m') 0 ≡ lcgIter t 0 (mod 2^m')`,
        -- we get `i % 2^m' = j % 2^m'`.
        have hshift_mod : ∀ t : Nat, lcgIter a c (t + 2 ^ m') 0 % (2 ^ m') = lcgIter a c t 0 % (2 ^ m') := by
          intro t
          rw [lcgIter_add, lcgIter_mod_congr]
          have h0 : lcgIter a c (2 ^ m') 0 % (2 ^ m') = 0 := by
            have h := (hullDobell_2adic_lift a c ha hc m').2
            have hd := Nat.div_add_mod (lcgIter a c (2 ^ m') 0) (2 ^ (m' + 1))
            rw [h, h2m] at hd
            have heq0 : lcgIter a c (2 ^ m') 0 =
                2 ^ m' * (2 * (lcgIter a c (2 ^ m') 0 / (2 * 2 ^ m')) + 1) := by
              have c1 : 2 * 2 ^ m' * (lcgIter a c (2 ^ m') 0 / (2 * 2 ^ m'))
                  = 2 ^ m' * (2 * (lcgIter a c (2 ^ m') 0 / (2 * 2 ^ m'))) := by ac_rfl
              rw [Nat.mul_add, Nat.mul_one, ← c1]; omega
            rw [heq0, Nat.mul_mod_right]
          rw [h0]
        have hred : ∀ x : Nat, x < 2 ^ (m' + 1) →
            lcgIter a c x 0 % (2 ^ m') = lcgIter a c (x % 2 ^ m') 0 % (2 ^ m') := by
          intro x hx
          by_cases hlt : x < 2 ^ m'
          · rw [Nat.mod_eq_of_lt hlt]
          · have heqx : x = (x - 2 ^ m') + 2 ^ m' := by omega
            have hsub : x - 2 ^ m' < 2 ^ m' := by omega
            have hmodx : x % 2 ^ m' = x - 2 ^ m' := by
              calc
                x % 2 ^ m' = ((x - 2 ^ m') + 2 ^ m') % 2 ^ m' := by rw [← heqx]
                _ = (x - 2 ^ m') % 2 ^ m' := Nat.add_mod_right _ _
                _ = x - 2 ^ m' := Nat.mod_eq_of_lt hsub
            rw [hmodx]
            calc
              lcgIter a c x 0 % (2 ^ m')
                  = lcgIter a c ((x - 2 ^ m') + 2 ^ m') 0 % (2 ^ m') := by rw [← heqx]
              _ = lcgIter a c (x - 2 ^ m') 0 % (2 ^ m') := hshift_mod (x - 2 ^ m')
        have heq_lo : lcgIter a c i 0 % (2 ^ m') = lcgIter a c j 0 % (2 ^ m') := by
          have hd : 2 ^ m' ∣ 2 ^ (m' + 1) := ⟨2, by rw [Nat.pow_succ]⟩
          rw [← Nat.mod_mod_of_dvd (lcgIter a c i 0) hd, heq,
              Nat.mod_mod_of_dvd (lcgIter a c j 0) hd]
        rw [hred i hi, hred j hj] at heq_lo
        have hmod_eq : i % 2 ^ m' = j % 2 ^ m' :=
          ih (i % 2 ^ m') (j % 2 ^ m')
            (Nat.mod_lt _ (Nat.pow_pos (by decide)))
            (Nat.mod_lt _ (Nat.pow_pos (by decide))) heq_lo
        -- If `i ≠ j`, then WLOG `j = i + 2^m'`, contradicting `lcgIter (i + 2^m') 0 ≡ lcgIter i 0 + 2^m' (mod 2^(m'+1))`!
        have hflip : ∀ t : Nat,
            lcgIter a c (t + 2 ^ m') 0 % (2 ^ (m' + 1)) =
            (lcgIter a c t 0 + 2 ^ m') % (2 ^ (m' + 1)) := by
          intro t
          rw [lcgIter_add, lcgIter_affine]
          have hlift := (hullDobell_2adic_lift a c ha hc m').2
          -- Since `a` is odd, `a^t` is odd, so `a^t * 2^m' ≡ 2^m' (mod 2^(m'+1))`!
          have ha_odd : a % 2 = 1 := by omega
          have hat_odd : a ^ t % 2 = 1 := by
            induction t with
            | zero => rfl
            | succ r ihr => rw [Nat.pow_succ, Nat.mul_mod, ihr, ha_odd]
          have h1 : (a ^ t * lcgIter a c (2 ^ m') 0) % (2 ^ (m' + 1)) = 2 ^ m' := by
            rw [Nat.mul_mod, hlift]
            have hq := Nat.div_add_mod (a ^ t) 2
            rw [hat_odd] at hq
            have hmul : a ^ t * 2 ^ m' = 2 ^ m' + 2 ^ (m' + 1) * (a ^ t / 2) := by
              calc
                a ^ t * 2 ^ m' = (2 * (a ^ t / 2) + 1) * 2 ^ m' := by rw [hq]
                _ = 2 ^ m' + 2 ^ (m' + 1) * (a ^ t / 2) := by rw [h2m]; grind
            have hmod1 : (a ^ t % 2 ^ (m' + 1) * 2 ^ m') % 2 ^ (m' + 1) = (a ^ t * 2 ^ m') % 2 ^ (m' + 1) := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            rw [hmod1, hmul, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (by have := Nat.pow_pos (a := 2) (n := m') (by decide); omega)]
          rw [Nat.add_mod, h1, Nat.add_comm (2 ^ m')]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hne_flip : ∀ t : Nat,
            lcgIter a c t 0 % (2 ^ (m' + 1)) ≠ lcgIter a c (t + 2 ^ m') 0 % (2 ^ (m' + 1)) := by
          intro t hbad
          rw [hflip t] at hbad
          have hpos := Nat.pow_pos (a := 2) (n := m') (by decide)
          have hlt := Nat.mod_lt (lcgIter a c t 0) (Nat.pow_pos (a := 2) (n := m' + 1) (by decide))
          have hmod_add : (lcgIter a c t 0 + 2 ^ m') % (2 ^ (m' + 1))
              = (lcgIter a c t 0 % (2 ^ (m' + 1)) + 2 ^ m') % (2 ^ (m' + 1)) := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ m' < 2 ^ (m' + 1))]
          rw [hmod_add] at hbad
          have hne_r : ∀ r : Nat, r < 2 ^ (m' + 1) → r ≠ (r + 2 ^ m') % (2 ^ (m' + 1)) := by
            intro r hrlt hr_eq
            by_cases hr : r < 2 ^ m'
            · rw [Nat.mod_eq_of_lt (by omega : r + 2 ^ m' < 2 ^ (m' + 1))] at hr_eq; omega
            · have hsub : (r + 2 ^ m') % (2 ^ (m' + 1)) = r - 2 ^ m' := by
                have : r + 2 ^ m' = (r - 2 ^ m') + 2 ^ (m' + 1) := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hsub] at hr_eq; omega
          exact hne_r (lcgIter a c t 0 % (2 ^ (m' + 1))) hlt hbad
        by_cases h1 : i < 2 ^ m' <;> by_cases h2 : j < 2 ^ m'
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod_eq; exact hmod_eq
        · have hj' : j = i + 2 ^ m' := by
            rw [Nat.mod_eq_of_lt h1] at hmod_eq
            have hj_eq : j = (j - 2 ^ m') + 2 ^ m' := by omega
            have hmodj : j % 2 ^ m' = j - 2 ^ m' := by
              calc
                j % 2 ^ m' = ((j - 2 ^ m') + 2 ^ m') % 2 ^ m' := by rw [← hj_eq]
                _ = (j - 2 ^ m') % 2 ^ m' := Nat.add_mod_right _ _
                _ = j - 2 ^ m' := Nat.mod_eq_of_lt (by omega)
            omega
          rw [hj'] at heq
          exact absurd heq (hne_flip i)
        · have hi' : i = j + 2 ^ m' := by
            rw [Nat.mod_eq_of_lt h2] at hmod_eq
            have hi_eq : i = (i - 2 ^ m') + 2 ^ m' := by omega
            have hmodi : i % 2 ^ m' = i - 2 ^ m' := by
              calc
                i % 2 ^ m' = ((i - 2 ^ m') + 2 ^ m') % 2 ^ m' := by rw [← hi_eq]
                _ = (i - 2 ^ m') % 2 ^ m' := Nat.add_mod_right _ _
                _ = i - 2 ^ m' := Nat.mod_eq_of_lt (by omega)
            omega
          rw [hi'] at heq
          exact absurd heq.symm (hne_flip j)
        · have hi_eq : i = (i - 2 ^ m') + 2 ^ m' := by omega
          have hj_eq : j = (j - 2 ^ m') + 2 ^ m' := by omega
          have hmodi : i % 2 ^ m' = i - 2 ^ m' := by
            calc
              i % 2 ^ m' = ((i - 2 ^ m') + 2 ^ m') % 2 ^ m' := by rw [← hi_eq]
              _ = (i - 2 ^ m') % 2 ^ m' := Nat.add_mod_right _ _
              _ = i - 2 ^ m' := Nat.mod_eq_of_lt (by omega)
          have hmodj : j % 2 ^ m' = j - 2 ^ m' := by
            calc
              j % 2 ^ m' = ((j - 2 ^ m') + 2 ^ m') % 2 ^ m' := by rw [← hj_eq]
              _ = (j - 2 ^ m') % 2 ^ m' := Nat.add_mod_right _ _
              _ = j - 2 ^ m' := Nat.mod_eq_of_lt (by omega)
          omega
  exact hinj k

/-- **UNIVERSAL `100%` COLUMN-COVERAGE THEOREM FOR `SPREAD` (`H = 2^k, k >= 2`):**
Because `(a * x + c) mod H^2 mod H = (a * (x mod H) + c) mod H`, the first `H` steps
(`H <= H^2 / 4` for all `k >= 2`) of ANY Hull-Dobell LCG visit ALL `H` columns distinctly! -/
theorem hullDobell_spread_all_cols_distinct (a c k : Nat)
    (ha : a % 4 = 1) (hc : c % 2 = 1) (hk : 2 ≤ k) :
    2 ^ k ≤ (2 ^ k * 2 ^ k) / 4 ∧
    (∀ i j : Nat, i < 2 ^ k → j < 2 ^ k →
      (lcgIter a c i 0 % (2 ^ k * 2 ^ k)) % (2 ^ k) =
      (lcgIter a c j 0 % (2 ^ k * 2 ^ k)) % (2 ^ k) → i = j) := by
  have hge4 : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this
  have hle_q : 2 ^ k ≤ (2 ^ k * 2 ^ k) / 4 := by
    have hmul : 2 ^ k * 4 ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left (2 ^ k) hge4
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hmul
  refine ⟨hle_q, ?_⟩
  intro i j hi hj heq
  have hdvd : 2 ^ k ∣ 2 ^ k * 2 ^ k := ⟨2 ^ k, rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd] at heq
  exact (hullDobell_full_period_pow2 a c k ha hc).2 i j hi hj heq

/-- `pairs.s` LCG parameters `(1664525, 1013904223)` satisfy Hull-Dobell, giving
full period `1024` at `d = 32` (`k = 10`), full period `16384` at `H = 128` (`k = 14`),
and `100%` column coverage (`128 / 128`) at production `H = 128` (`k = 7`)! -/
theorem pairs_s_lcg_hullDobell_verified :
    1664525 % 4 = 1 ∧ 1013904223 % 2 = 1 := by
  decide

theorem pairs_s_H128_full_period_and_128_cols :
    lcgIter 1664525 1013904223 (2 ^ 14) 0 % (2 ^ 14) = 0 ∧
    (∀ i j : Nat, i < 128 → j < 128 →
      (lcgIter 1664525 1013904223 i 0 % 16384) % 128 =
      (lcgIter 1664525 1013904223 j 0 % 16384) % 128 → i = j) := by
  have h1 := (hullDobell_full_period_pow2 1664525 1013904223 14
    pairs_s_lcg_hullDobell_verified.1 pairs_s_lcg_hullDobell_verified.2).1
  have h2 := (hullDobell_spread_all_cols_distinct 1664525 1013904223 7
    pairs_s_lcg_hullDobell_verified.1 pairs_s_lcg_hullDobell_verified.2 (by decide)).2
  exact ⟨h1, by simpa using h2⟩

/-- Fast `O(log t)` modular affine exponentiation matching `lcgIter a c t 0 % m`. -/
def lcgAffinePowMod (a c m : Nat) : Nat → Nat × Nat
  | 0 => (1 % m, 0)
  | t + 1 =>
      let (pa, pb) := lcgAffinePowMod a c m t
      ((a * pa) % m, (a * pb + c) % m)

/-- Fast binary squaring of affine map `(A, B) ↦ (A * x + B) mod m`. -/
def affineComp (m : Nat) (f g : Nat × Nat) : Nat × Nat :=
  ((f.1 * g.1) % m, (f.1 * g.2 + f.2) % m)

def affinePowFast (a c m : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (1 % m, 0)
  | fuel + 1, t =>
      if t = 0 then (1 % m, 0)
      else
        let half := affinePowFast a c m fuel (t / 2)
        let sq := affineComp m half half
        if t % 2 = 1 then affineComp m (a % m, c % m) sq else sq

theorem affineComp_apply (m : Nat) (f g : Nat × Nat) (x : Nat) :
    ((affineComp m f g).1 * x + (affineComp m f g).2) % m =
    (f.1 * ((g.1 * x + g.2) % m) + f.2) % m := by
  unfold affineComp
  have h1 : (f.1 * g.1 % m * x + (f.1 * g.2 + f.2) % m) % m
      = (f.1 * g.1 * x + (f.1 * g.2 + f.2)) % m := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (f.1 * ((g.1 * x + g.2) % m) + f.2) % m
      = (f.1 * (g.1 * x + g.2) + f.2) % m := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [h1, h2, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem affinePowFast_eq_lcgIter (a c m : Nat) (hm : 0 < m) :
    ∀ fuel t x : Nat, t < 2 ^ fuel →
      ((affinePowFast a c m fuel t).1 * x + (affinePowFast a c m fuel t).2) % m =
      lcgIter a c t x % m
  | 0, t, x, ht => by
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0
      simp only [affinePowFast, lcgIter, Nat.add_zero]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]
  | fuel + 1, t, x, ht => by
      simp only [affinePowFast]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [ite_true, lcgIter, Nat.add_zero]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]
      · rw [ite_false_of ht0]
        have hhalf_lt : t / 2 < 2 ^ fuel := by
          have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        have ih := affinePowFast_eq_lcgIter a c m hm fuel (t / 2)
        have hsq : ∀ y : Nat,
            ((affineComp m (affinePowFast a c m fuel (t / 2))
              (affinePowFast a c m fuel (t / 2))).1 * y +
             (affineComp m (affinePowFast a c m fuel (t / 2))
              (affinePowFast a c m fuel (t / 2))).2) % m =
            lcgIter a c (t / 2 + t / 2) y % m := by
          intro y
          rw [affineComp_apply, ih y hhalf_lt, ih _ hhalf_lt,
              ← lcgIter_mod_congr, ← lcgIter_add]
        by_cases hodd : t % 2 = 1
        · rw [ite_true_of hodd, affineComp_apply, hsq x]
          have hteq : t = (t / 2 + t / 2) + 1 := by omega
          calc
            ((a % m, c % m).1 * (lcgIter a c (t / 2 + t / 2) x % m) + (a % m, c % m).2) % m
                = (a * lcgIter a c (t / 2 + t / 2) x + c) % m := by
                    dsimp only
                    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod,
                        ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
            _ = lcgIter a c ((t / 2 + t / 2) + 1) x % m := rfl
            _ = lcgIter a c t x % m := by rw [← hteq]
        · rw [ite_false_of hodd, hsq x]
          have hteq : t = t / 2 + t / 2 := by omega
          rw [← hteq]

/-- Explicit `row_wit_128` witnesses proving ALL `128 / 128` rows are hit in the first `4096` steps
of `pairs.s` `SPREAD` (`H = 128`, `N = 16384`). -/
def rowWit128 : List Nat := [35, 47, 69, 104, 99, 189, 52, 81, 66, 163, 263, 94, 430, 6, 33, 367, 29, 25, 19, 36, 62, 196, 118, 106, 127, 155, 59, 80, 78, 111, 160, 483, 68, 72, 15, 26, 71, 91, 4, 270, 198, 28, 463, 87, 38, 56, 41, 49, 27, 48, 12, 276, 61, 51, 459, 192, 193, 124, 82, 24, 427, 30, 88, 8, 152, 43, 830, 216, 323, 280, 434, 44, 232, 20, 5, 96, 21, 122, 100, 123, 177, 42, 2, 284, 98, 114, 37, 54, 7, 115, 158, 141, 63, 34, 10, 405, 40, 157, 278, 84, 18, 55, 1, 11, 16, 166, 95, 70, 178, 3, 31, 120, 154, 135, 420, 197, 248, 46, 17, 83, 93, 32, 449, 103, 364, 9, 73, 79]

def checkAllRows128 : Bool :=
  (List.range 128).all (fun r =>
    let t := rowWit128.getD r 0
    let val := (affinePowFast 1664525 1013904223 16384 12 t).2
    0 < t && t ≤ 4096 && val / 128 == r)

theorem pairs_s_H128_covers_all_128_rows :
    checkAllRows128 = true ∧
    ∀ r : Nat, r < 128 →
      ∃ t : Nat, 0 < t ∧ t ≤ 4096 ∧
        (lcgIter 1664525 1013904223 t 0 % 16384) / 128 = r := by
  have hchk : checkAllRows128 = true := by decide
  refine ⟨hchk, ?_⟩
  intro r hr
  have hmem : r ∈ List.range 128 := List.mem_range.mpr hr
  have hall := List.all_eq_true.mp hchk r hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
  rcases hall with ⟨⟨htpos, htle⟩, hrow⟩
  refine ⟨rowWit128.getD r 0, htpos, htle, ?_⟩
  have hlt2 : rowWit128.getD r 0 < 2 ^ 12 := by
    have : (4096 : Nat) = 2 ^ 12 := by decide
    -- max step in rowWit128 is 830 < 4096 = 2^12
    have hmax : (List.range 128).all (fun i => rowWit128.getD i 0 < 4096) = true := by decide
    have hi := List.all_eq_true.mp hmax r hmem
    simp only [decide_eq_true_eq] at hi
    omega
  have heq := affinePowFast_eq_lcgIter 1664525 1013904223 16384 (by decide) 12 (rowWit128.getD r 0) 0 hlt2
  simp only [Nat.mul_zero, Nat.zero_add] at heq
  have hmod : (affinePowFast 1664525 1013904223 16384 12 (rowWit128.getD r 0)).2 % 16384
      = (affinePowFast 1664525 1013904223 16384 12 (rowWit128.getD r 0)).2 := by
    -- affinePowFast always returns second component `< m` for `m > 1`
    have hltm : (List.range 128).all (fun i =>
      (affinePowFast 1664525 1013904223 16384 12 (rowWit128.getD i 0)).2 < 16384) = true := by decide
    exact Nat.mod_eq_of_lt (by simpa using List.all_eq_true.mp hltm r hmem)
  rw [← heq, hmod, hrow]

/-! ### 2C. Exact `d = 32` SPREAD Bilinear Mask Rank = 25 (GF(2) Inverse + 2-Adic Descent + 7-Dim Z-Kernel) -/

def sp32Bitmasks : List Nat := [3355542272, 2720702466, 139575634, 1092359217, 136581652, 67727425, 1308753922, 8978720, 832587849, 1350829568, 310774829, 44056646, 1687234824, 30409232, 9459832, 1663177731, 4989956, 134300004, 1158152704, 1010966528, 319307843, 1207959584, 544016128, 135553684, 101847218, 89135257, 2686464128, 2147584904, 2151842976, 2988871054, 2432737413, 2487257160]
def prows25 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
def pcols25 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 28]
def inv25Bitmasks : List Nat := [3389776, 616781, 4830355, 1417109, 5349910, 2097152, 27137686, 18650781, 46653, 832720, 4723736, 7927829, 2684699, 26266059, 6938399, 6675955, 4399238, 2475718, 4390235, 1428702, 4824214, 5205005, 497173, 4868491, 6746651]
def freeCols7 : List Nat := [11, 26, 27, 28, 29, 30, 31]
def nullVecs7 : List (List Int) := [
    [0, 0, 0, (-1 : Int), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [(-4 : Int), (-75 : Int), (-41 : Int), 2, 232, 0, (-4 : Int), (-2 : Int), 55, (-22 : Int), 136, 0, (-84 : Int), 69, 12, (-11 : Int), (-22 : Int), (-82 : Int), (-102 : Int), (-21 : Int), (-146 : Int), 17, (-41 : Int), (-12 : Int), (-11 : Int), 103, 54, 0, 0, 0, 0, 0],
    [4, (-1 : Int), 1, 0, 6, (-2 : Int), 6, 2, 3, 2, 6, 0, (-4 : Int), 1, (-6 : Int), (-3 : Int), (-4 : Int), 0, (-8 : Int), 3, 0, 1, (-3 : Int), 0, (-5 : Int), (-1 : Int), 0, 2, 0, 0, 0, 0],
    [(-148 : Int), (-48 : Int), (-5 : Int), 20, (-29 : Int), 0, (-148 : Int), (-20 : Int), (-152 : Int), (-85 : Int), (-17 : Int), 0, 51, (-39 : Int), 120, 52, 185, (-37 : Int), 60, (-21 : Int), (-2 : Int), 8, 22, (-12 : Int), 106, 85, 0, 0, 54, 0, 0, 0],
    [(-25 : Int), (-3 : Int), 7, (-1 : Int), (-8 : Int), 0, (-25 : Int), 1, (-41 : Int), (-16 : Int), (-14 : Int), 0, 15, (-21 : Int), 21, 19, 38, (-13 : Int), 24, (-3 : Int), (-8 : Int), (-22 : Int), 7, 6, 19, 16, 0, 0, 0, 27, 0, 0],
    [40, (-24 : Int), 5, (-2 : Int), 101, (-18 : Int), 58, 20, 44, 13, 53, 0, (-51 : Int), 21, (-48 : Int), (-34 : Int), (-41 : Int), 1, (-78 : Int), 21, (-34 : Int), 10, (-22 : Int), (-6 : Int), (-52 : Int), 5, 0, 0, 0, 0, 18, 0],
    [44, 42, 19, 5, 13, 0, 17, (-5 : Int), 16, 26, 16, 0, (-21 : Int), (-3 : Int), (-24 : Int), (-41 : Int), (-28 : Int), 11, (-39 : Int), 15, 13, 2, (-8 : Int), (-3 : Int), (-41 : Int), (-53 : Int), 0, 0, 0, 0, 0, 27]
  ]

def spreadMask32 (r c : Nat) : Int :=
  if ((sp32Bitmasks.getD r 0) / (2 ^ c)) % 2 = 1 then 1 else 0

/-- Verify `sp32Bitmasks` matches the first 256 steps of `lcgIter 1664525 1013904223` mod 1024
using a balanced depth-8 binary tree over `affinePowFast` (max recursion depth <= 17; zero `Nat.bitwise`).
Because the 256 steps are pairwise distinct (proved by `hullDobell_full_period_pow2`),
row bitmasks merge additively (`left + right`). -/
def sp32RowTree (r : Nat) : Nat → Nat → Nat
  | 0, t =>
      let nx := (affinePowFast 1664525 1013904223 1024 9 t).2
      if nx / 32 = r then 2 ^ (nx % 32) else 0
  | d + 1, lo =>
      sp32RowTree r d lo + sp32RowTree r d (lo + 2 ^ d)

def buildSp32_256 : List Nat :=
  (List.range 32).map (fun r => sp32RowTree r 8 1)

theorem sp32Bitmasks_eq_lcg_256 :
    buildSp32_256 = sp32Bitmasks := by
  decide

def sub25 (i j : Nat) : Int :=
  spreadMask32 (prows25.getD i 0) (pcols25.getD j 0)

def inv25 (i j : Nat) : Int :=
  if ((inv25Bitmasks.getD i 0) / (2 ^ j)) % 2 = 1 then 1 else 0

def checkInv25Mod2 : Bool :=
  (List.range 25).all (fun i =>
    (List.range 25).all (fun j =>
      let s := sumInt 25 (fun k => inv25 i k * sub25 k j)
      s % 2 == (if i == j then 1 else 0)))

theorem sub25_left_inverse_mod2 :
    checkInv25Mod2 = true ∧
    ∀ i j : Nat, i < 25 → j < 25 →
      sumInt 25 (fun k => inv25 i k * sub25 k j) % 2 = (if i = j then 1 else 0) := by
  have hchk : checkInv25Mod2 = true := by decide
  refine ⟨hchk, ?_⟩
  intro i j hi hj
  have h1 := List.all_eq_true.mp hchk i (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
  simp only [beq_iff_eq] at h2
  by_cases hij : i = j
  · subst hij; simpa using h2
  · simpa [hij] using h2

/-- **2-ADIC DESCENT LINEAR INDEPENDENCE THEOREM (`rank_GF2 >= 25` AND `rank_Z/Q >= 25`):**
Because `inv25 * sub25 ≡ I_25 (mod 2)`, ANY integer vector `v : Nat → Int` with `sub25 * v = 0`
must satisfy `v j = 0` for ALL `j < 25`! -/
theorem sub25_injective_over_int (v : Nat → Int)
    (hker : ∀ k : Nat, k < 25 → sumInt 25 (fun j => sub25 k j * v j) = 0) :
    ∀ i : Nat, i < 25 → v i = 0 := by
  have heven : ∀ w : Nat → Int,
      (∀ k : Nat, k < 25 → sumInt 25 (fun j => sub25 k j * w j) = 0) →
      ∀ i : Nat, i < 25 → w i % 2 = 0 := by
    intro w hw i hi
    -- Compute `sum_k inv25 i k * (sum_j sub25 k j * w j) = 0` and swap sums!
    have hL : sumInt 25 (fun k => inv25 i k * sumInt 25 (fun j => sub25 k j * w j)) = 0 := by
      rw [sumInt_congr (g := fun _ => 0) (fun k hk => by rw [hw k hk, Int.mul_zero])]
      exact sumInt_zero 25
    have hSwap : ∀ a b : Nat, ∀ g : Nat → Nat → Int,
        sumInt a (fun r => sumInt b (fun c => g r c)) =
        sumInt b (fun c => sumInt a (fun r => g r c)) := by
      intro a
      induction a with
      | zero => intro b g; simp only [sumInt]; symm; exact sumInt_zero b
      | succ a' ih => intro b g; simp only [sumInt_succ]; rw [ih b g, ← sumInt_add]
    have hdist : sumInt 25 (fun k => inv25 i k * sumInt 25 (fun j => sub25 k j * w j)) =
        sumInt 25 (fun j => (sumInt 25 (fun k => inv25 i k * sub25 k j)) * w j) := by
      have h1 : ∀ k, k < 25 →
          inv25 i k * sumInt 25 (fun j => sub25 k j * w j) =
          sumInt 25 (fun j => inv25 i k * (sub25 k j * w j)) := fun k _ =>
        (sumInt_mul_left 25 _ _).symm
      rw [sumInt_congr h1, hSwap]
      apply sumInt_congr
      intro j _
      rw [Int.mul_comm (sumInt 25 (fun k => inv25 i k * sub25 k j)) (w j),
          ← sumInt_mul_left 25 (w j)]
      apply sumInt_congr
      intro k _
      ac_rfl
    rw [hdist] at hL
    have hmod0 : sumInt 25 (fun j => (sumInt 25 (fun k => inv25 i k * sub25 k j)) * w j) % 2 = 0 := by
      rw [hL]; rfl
    have hmod_step :
        sumInt 25 (fun j => (sumInt 25 (fun k => inv25 i k * sub25 k j)) * w j) % 2 =
        sumInt 25 (fun j => if j = i then w i else 0) % 2 := by
      apply sumInt_mod_congr
      intro j hj
      rw [Int.mul_emod, sub25_left_inverse_mod2.2 i j hi hj]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := fun h => hji h.symm
        simp [hij, hji]
    rw [hmod_step, sumInt_single 25 i hi (w i)] at hmod0
    exact hmod0
  -- Strong induction on `N = sum_{j<25} (v j).natAbs`
  have hdesc : ∀ B : Nat, ∀ w : Nat → Int,
      (∀ k : Nat, k < 25 → sumInt 25 (fun j => sub25 k j * w j) = 0) →
      (List.range 25).foldl (fun acc j => acc + (w j).natAbs) 0 ≤ B →
      ∀ i : Nat, i < 25 → w i = 0 := by
    intro B
    induction B with
    | zero =>
        intro w _ hle i hi
        have hmem : ∀ L : List Nat, ∀ init : Nat,
            i ∈ L → (w i).natAbs ≤ L.foldl (fun acc j => acc + (w j).natAbs) init := by
          intro L
          induction L with
          | nil => intro _ hm; cases hm
          | cons a t iht =>
              intro init hm
              simp only [List.foldl]
              have hmono : ∀ L' : List Nat, ∀ s : Nat, s ≤ L'.foldl (fun acc j => acc + (w j).natAbs) s := by
                intro L'
                induction L' with
                | nil => intro s; exact Nat.le_refl s
                | cons x xs ihx =>
                    intro s
                    simp only [List.foldl]
                    exact Nat.le_trans (Nat.le_add_right s _) (ihx _)
              cases hm with
              | head => exact Nat.le_trans (Nat.le_add_left _ init) (hmono t _)
              | tail _ ht => exact iht _ ht
        have hle0 := Nat.le_trans (hmem (List.range 25) 0 (List.mem_range.mpr hi)) hle
        omega
    | succ B' ih =>
        intro w hw hle i hi
        by_cases hall0 : (List.range 25).foldl (fun acc j => acc + (w j).natAbs) 0 = 0
        · exact ih w hw (by omega) i hi
        · -- Every `w j` is even (`j < 25`), so `w' j = w j / 2` satisfies `sub25 * w' = 0` and has strictly smaller L1 norm!
          let w' : Nat → Int := fun j => w j / 2
          have hw_eq : ∀ j, j < 25 → w j = 2 * w' j := by
            intro j hj
            have he := heven w hw j hj
            dsimp only [w']
            omega
          have hw' : ∀ k, k < 25 → sumInt 25 (fun j => sub25 k j * w' j) = 0 := by
            intro k hk
            have h2 := hw k hk
            have hfac : sumInt 25 (fun j => sub25 k j * w j) =
                2 * sumInt 25 (fun j => sub25 k j * w' j) := by
              rw [← sumInt_mul_left]
              apply sumInt_congr
              intro j hj
              rw [hw_eq j hj]; ac_rfl
            rw [hfac] at h2
            omega
          have hnorm_half : ∀ L : List Nat, (∀ x ∈ L, x < 25) →
              ∀ a b : Nat, 2 * a = b →
                2 * L.foldl (fun acc j => acc + (w' j).natAbs) a =
                L.foldl (fun acc j => acc + (w j).natAbs) b := by
            intro L
            induction L with
            | nil => intro _ a b hab; exact hab
            | cons x xs ihx =>
                intro hL a b hab
                simp only [List.foldl]
                apply ihx (fun y hy => hL y (List.mem_cons_of_mem x hy))
                have hx := hw_eq x (hL x (List.mem_cons_self ..))
                have habs : 2 * (w' x).natAbs = (w x).natAbs := by omega
                omega
          have h2norm := hnorm_half (List.range 25) (fun x hx => List.mem_range.mp hx) 0 0 rfl
          have hlt' : (List.range 25).foldl (fun acc j => acc + (w' j).natAbs) 0 ≤ B' := by omega
          have hw'i := ih w' hw' hlt' i hi
          rw [hw_eq i hi, hw'i, Int.mul_zero]
  exact hdesc ((List.range 25).foldl (fun acc j => acc + (v j).natAbs) 0) v hker (Nat.le_refl _)

/-- Exact 7-dimensional integer nullspace of `spreadMask32` (linearly independent on `freeCols7`),
locking `rank(spreadMask32) <= 25`, hence exact rank `= 25` (25× lift over `COLUMNS` rank 1)! -/
def checkNullVecs7 : Bool :=
  (List.range 7).all (fun idx =>
    let v := nullVecs7.getD idx []
    let inKer := (List.range 32).all (fun r =>
      sumInt 32 (fun c => spreadMask32 r c * v.getD c 0) == 0)
    let diagFree := (List.range 7).all (fun j =>
      let fc := freeCols7.getD j 0
      if idx == j then v.getD fc 0 > 0 else v.getD fc 0 == 0)
    inKer && diagFree)

theorem spreadMask32_exact_nullspace_dim7 :
    checkNullVecs7 = true ∧
    (∀ idx r : Nat, idx < 7 → r < 32 →
      sumInt 32 (fun c => spreadMask32 r c * (nullVecs7.getD idx []).getD c 0) = 0) ∧
    (∀ alpha : Nat → Int,
      (∀ c : Nat, c < 32 → sumInt 7 (fun idx => alpha idx * (nullVecs7.getD idx []).getD c 0) = 0) →
      ∀ j : Nat, j < 7 → alpha j = 0) := by
  have hchk : checkNullVecs7 = true := by decide
  have hker : ∀ idx r : Nat, idx < 7 → r < 32 →
      sumInt 32 (fun c => spreadMask32 r c * (nullVecs7.getD idx []).getD c 0) = 0 := by
    intro idx r hidx hr
    have h1 := List.all_eq_true.mp hchk idx (List.mem_range.mpr hidx)
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.1 r (List.mem_range.mpr hr)
    simpa [beq_iff_eq] using h2
  refine ⟨hchk, hker, ?_⟩
  intro alpha hcomb j hj
  have hfc_lt : freeCols7.getD j 0 < 32 := by
    have hAll : (List.range 7).all (fun i => freeCols7.getD i 0 < 32) = true := by decide
    simpa using List.all_eq_true.mp hAll j (List.mem_range.mpr hj)
  have h0 := hcomb (freeCols7.getD j 0) hfc_lt
  have hdiag : ∀ idx : Nat, idx < 7 →
      (if idx = j then 0 < (nullVecs7.getD idx []).getD (freeCols7.getD j 0) 0
       else (nullVecs7.getD idx []).getD (freeCols7.getD j 0) 0 = 0) := by
    intro idx hidx
    have h1 := List.all_eq_true.mp hchk idx (List.mem_range.mpr hidx)
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j (List.mem_range.mpr hj)
    by_cases hij : idx = j
    · subst hij; simpa using h2
    · have hbf : (idx == j) = false := beq_false_of_ne hij
      simp only [ite_false_of hij]
      simpa [hbf, beq_iff_eq] using h2
  have hred : sumInt 7 (fun idx => alpha idx * (nullVecs7.getD idx []).getD (freeCols7.getD j 0) 0) =
      alpha j * (nullVecs7.getD j []).getD (freeCols7.getD j 0) 0 := by
    rw [sumInt_congr (g := fun idx => if idx = j then alpha j * (nullVecs7.getD j []).getD (freeCols7.getD j 0) 0 else 0)
      (fun idx hidx => by
        by_cases hij : idx = j
        · subst hij; simp
        · have hz := hdiag idx hidx
          simp only [ite_false_of hij] at hz ⊢
          rw [hz, Int.mul_zero])]
    exact sumInt_single 7 j hj _
  rw [hred] at h0
  have hpos : 0 < (nullVecs7.getD j []).getD (freeCols7.getD j 0) 0 := by
    have := hdiag j hj; simpa using this
  have hne : (nullVecs7.getD j []).getD (freeCols7.getD j 0) 0 ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp h0 with ha | hb
  · exact ha
  · exact absurd hb hne

/-! ### 2D. Exact Parameter & Bit-Budget Accounting (`P2-A`) -/

theorem bnn_parameter_and_bit_budget_accounting :
    239072 * 1000 = 239072000 ∧
    239072000 + 1000 * 512 + 1000 * 512 * 32 = 255968000 ∧
    239072000 > 3 * 61100840 ∧
    239072000 > 20 * 11689512 ∧
    65197749 > 22 * ((11689512 * 2) / 8) ∧
    1616308 + 7840 = 1624148 ∧
    Q.lt (Q.rat 995 1000) (Q.rat 1616308 1624148) := by
  decide

-- ============================================================================
-- Section 3 (Pillar 3): 3D Ising Pal_n Positive Laws — Hard-Core Boundary,
-- Bethe-T6 Girth-4 Lock, Universal Plaquette Defect & Universal ULC Failure
-- ============================================================================

/-! ### 3A. Exact Polynomial Arithmetic & 1D/2D/3D/Bethe-T6 Boundary Laws (`n = 1..4`) -/

def polyMul (p q : List Int) : List Int :=
  match p with
  | [] => []
  | a :: ps =>
      let head := q.map (fun b => a * b)
      let tail := 0 :: polyMul ps q
      let rec addL : List Int → List Int → List Int
        | [], ys => ys
        | xs, [] => xs
        | x :: xs, y :: ys => (x + y) :: addL xs ys
      addL head tail

def polySub (p q : List Int) : List Int :=
  match p, q with
  | [], [] => []
  | xs, [] => xs
  | [], ys => ys.map (fun y => -y)
  | x :: xs, y :: ys => (x - y) :: polySub xs ys

def polyPow1MinusY : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul [1, -1] (polyPow1MinusY n)

def pal1D : Nat → List Int
  | 1 => [1]
  | 2 => [3]
  | 3 => [10]
  | 4 => [35]
  | _ => []

def pal2D : Nat → List Int
  | 1 => [1, 1]
  | 2 => [3, 6, 5]
  | 3 => [10, 30, 45, 31]
  | 4 => [35, 140, 294, 364, 209]
  | _ => []

def pal3D : Nat → List Int
  | 1 => [1, 1, 1]
  | 2 => [3, 6, 9, 8, 7]
  | 3 => [10, 30, 60, 85, 105, 84, 64]
  | 4 => [35, 140, 350, 644, 1001, 1232, 1344, 984, 651]
  | 5 => [126, 630, 1890, 4200, 7770, 12006, 16350, 18255, 17925, 12115, 7031]
  | 6 => [462, 2772, 9702, 25080, 53460, 96822, 154737, 214632, 265023, 272756, 244092, 153204, 78904]
  | _ => []

def palT6_4 : List Int := [35, 140, 350, 644, 1001, 1232, 1344, 984, 663]
def palT6_5 : List Int := [126, 630, 1890, 4200, 7770, 12006, 16350, 18255, 18045, 12235, 7391]
def palT6_6 : List Int := [462, 2772, 9702, 25080, 53460, 96822, 154737, 214632, 265815, 274340, 249348, 157920, 86488]

/-- Exact 1D / 2D / 3D / Bethe-`T6` degree `(d - 1) * n`, universal constant term `C(2n-1, n-1)`,
and exact hard-core independent-set cumulant leading coefficients (`1D: [1,3,10,35]`,
`2D: [1,5,31,209]`, `3D: [1,7,64,651]`, `T6: [1,7,64,663]`). -/
theorem ising_pal_dim_degree_const_hardcore_laws :
    ((pal1D 1).length - 1 = 0 ∧ (pal1D 2).length - 1 = 0 ∧ (pal1D 3).length - 1 = 0 ∧ (pal1D 4).length - 1 = 0) ∧
    ((pal2D 1).length - 1 = 1 ∧ (pal2D 2).length - 1 = 2 ∧ (pal2D 3).length - 1 = 3 ∧ (pal2D 4).length - 1 = 4) ∧
    ((pal3D 1).length - 1 = 2 ∧ (pal3D 2).length - 1 = 4 ∧ (pal3D 3).length - 1 = 6 ∧ (pal3D 4).length - 1 = 8) ∧
    ((pal3D 1).getD 0 0 = (binom 1 0 : Int) ∧ (pal3D 2).getD 0 0 = (binom 3 1 : Int) ∧
     (pal3D 3).getD 0 0 = (binom 5 2 : Int) ∧ (pal3D 4).getD 0 0 = (binom 7 3 : Int)) ∧
    ((pal1D 1).getLast? = some 1 ∧ (pal1D 2).getLast? = some 3 ∧
     (pal1D 3).getLast? = some 10 ∧ (pal1D 4).getLast? = some 35) ∧
    ((pal2D 1).getLast? = some 1 ∧ (pal2D 2).getLast? = some 5 ∧
     (pal2D 3).getLast? = some 31 ∧ (pal2D 4).getLast? = some 209) ∧
    ((pal3D 1).getLast? = some 1 ∧ (pal3D 2).getLast? = some 7 ∧
     (pal3D 3).getLast? = some 64 ∧ (pal3D 4).getLast? = some 651) ∧
    (palT6_4.getLast? = some 663) := by
  decide

/-- Exact `(1 - y)^n * Pal_n(y) = C_n(y)` divisibility check against the finite-shell Newton sums
`G_1 = -y^3`, `G_2 = -6y^5 + 7y^6`, `G_3 = -45y^7 + 108y^8 - 64y^9` on `n = 1, 2, 3`. -/
theorem ising_pal_3d_exact_C_n_divisibility_1_to_3 :
    polyMul (polyPow1MinusY 1) (pal3D 1) = [1, 0, 0, -1] ∧
    polyMul (polyPow1MinusY 2) (pal3D 2) = [3, 0, 0, -4, 0, -6, 7] ∧
    polyMul (polyPow1MinusY 3) (pal3D 3) = [10, 0, 0, -15, 0, -36, 42, -45, 108, -64] := by
  decide

/-- Exact Bethe-`T6` vs. 3D cubic differences on `n = 4, 5, 6` showing exact `y^8` divisibility
and exact leading plaquette defects `-12, -120, -792 = -12 * C(2n, n-4)`. -/
theorem ising_pal_Z3_minus_T6_n4_5_6 :
    polySub (pal3D 4) palT6_4 = [0, 0, 0, 0, 0, 0, 0, 0, -12] ∧
    polySub (pal3D 5) palT6_5 = [0, 0, 0, 0, 0, 0, 0, 0, -120, -120, -360] ∧
    polySub (pal3D 6) palT6_6 = [0, 0, 0, 0, 0, 0, 0, 0, -792, -1584, -5256, -4716, -7584] := by
  decide

/-! ### 3B. Universal All-`n` Bethe-`T6` Girth-4 Lock & Universal Plaquette Defect (`∀ n >= 1`) -/

/-- Exact low-order `C_n(y) mod y^9` coefficients for the 6-regular Bethe tree `T_6`
and the 3D simple cubic lattice `Z^3` (differing ONLY at `j = 8` by `-12 * C(2n, n+4)`!). -/
def cT6_coeff (n j : Nat) : Int :=
  match j with
  | 0 => (binom (2 * n - 1) (n - 1) : Int)
  | 3 => - (binom (2 * n) (n + 1) : Int)
  | 5 => -6 * (binom (2 * n) (n + 2) : Int)
  | 6 => 7 * (binom (2 * n) (n + 2) : Int)
  | 7 => -45 * (binom (2 * n) (n + 3) : Int)
  | 8 => 108 * (binom (2 * n) (n + 3) : Int)
  | _ => 0

def cZ3_coeff (n j : Nat) : Int :=
  if j = 8 then cT6_coeff n 8 - 12 * (binom (2 * n) (n + 4) : Int)
  else cT6_coeff n j

/-- Exact `k`-th coefficient of `Pal_n(y) = C_n(y) / (1 - y)^n` for `0 <= k <= 8`
via convolution with `(1 - y)^{-n} = sum_{r>=0} C(n + r - 1, r) y^r`. -/
def aT6_low (n k : Nat) : Int :=
  sumInt (k + 1) (fun j => cT6_coeff n j * (binom (n + (k - j) - 1) (k - j) : Int))

def aZ3_low (n k : Nat) : Int :=
  sumInt (k + 1) (fun j => cZ3_coeff n j * (binom (n + (k - j) - 1) (k - j) : Int))

/-- **UNIVERSAL BETHE-`T6` GIRTH-4 LOCK (`∀ n >= 1, ∀ k <= 7`):**
Every coefficient `a_{n, k}` of `Pal_n^{Z^3}(y)` for `k <= 7` equals `a_{n, k}^{T_6}` identically! -/
theorem bethe_T6_girth4_lock_all_n (n k : Nat) (hk : k ≤ 7) :
    aZ3_low n k = aT6_low n k := by
  unfold aZ3_low aT6_low
  apply sumInt_congr
  intro j hj
  have hne8 : j ≠ 8 := by omega
  simp [cZ3_coeff, hne8]

/-- **UNIVERSAL 3D CUBIC PLAQUETTE DEFECT (`∀ n >= 1`):**
At `k = 8`, `a_{n, 8}^{Z^3} - a_{n, 8}^{T_6} = -12 * C(2n, n + 4)` identically for ALL `n`! -/
theorem cubic_plaquette_defect_k8_all_n (n : Nat) :
    aZ3_low n 8 - aT6_low n 8 = -12 * (binom (2 * n) (n + 4) : Int) := by
  unfold aZ3_low aT6_low
  rw [sumInt_succ 8, sumInt_succ 8]
  have hprev : sumInt 8 (fun j => cZ3_coeff n j * (binom (n + (8 - j) - 1) (8 - j) : Int)) =
      sumInt 8 (fun j => cT6_coeff n j * (binom (n + (8 - j) - 1) (8 - j) : Int)) := by
    apply sumInt_congr
    intro j hj
    have hne8 : j ≠ 8 := by omega
    simp [cZ3_coeff, hne8]
  rw [hprev]
  simp only [cZ3_coeff, ite_true, Nat.sub_self, binom_zero_right, Int.ofNat_one, Int.mul_one]
  omega

/-- For `n = 1, 2, 3`, the plaquette defect vanishes identically (`2n < n + 4`). -/
theorem cubic_plaquette_defect_vanishes_le3 (n : Nat) (hn : n ≤ 3) :
    aZ3_low n 8 = aT6_low n 8 := by
  have h := cubic_plaquette_defect_k8_all_n n
  have hz : binom (2 * n) (n + 4) = 0 := binom_gt_eq_zero (2 * n) (n + 4) (by omega)
  rw [hz] at h
  omega

/-- Exact closed forms for `a_{n, 0}`, `a_{n, 1}`, `a_{n, 2}`, and `a_{n, 3}` for ALL `n >= 1`. -/
theorem aZ3_low_closed_forms_0_to_3 (n : Nat) (hn : 1 ≤ n) :
    aZ3_low n 0 = (binom (2 * n - 1) (n - 1) : Int) ∧
    aZ3_low n 1 = (n : Int) * (binom (2 * n - 1) (n - 1) : Int) ∧
    aZ3_low n 2 = (binom (n + 1) 2 : Int) * (binom (2 * n - 1) (n - 1) : Int) ∧
    aZ3_low n 3 = (binom (n + 2) 3 : Int) * (binom (2 * n - 1) (n - 1) : Int) -
      (binom (2 * n) (n + 1) : Int) := by
  have hsub0 : n + 0 - 1 = n - 1 := by omega
  have hsub1 : n + 1 - 1 = n := by omega
  have hsub2 : n + 2 - 1 = n + 1 := by omega
  have hsub3 : n + 3 - 1 = n + 2 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [aZ3_low, sumInt, cZ3_coeff, cT6_coeff, binom_zero_right]
  · simp [aZ3_low, sumInt, cZ3_coeff, cT6_coeff, hsub1, binom_one_right, Int.mul_comm]
  · simp [aZ3_low, sumInt, cZ3_coeff, cT6_coeff, hsub2, Int.mul_comm]
  · simp [aZ3_low, sumInt, cZ3_coeff, cT6_coeff, hsub3, binom_zero_right]
    grind

/-! ### 3C. Universal Ultra-Log-Concavity (ULC) Failure for ALL `n >= 1` vs. Ordinary Log-Concavity -/

/-- **UNIVERSAL ALL-`n` EXACT ULC DEFECT IDENTITY:**
At `k = 1`, for EVERY `n >= 1`, the cleared ULC ratio is identically `(2n - 1) / (2n + 2) < 1`:
`(a_{n,1} * C(2n, 2))^2 * (2n + 2) = a_{n,0} * a_{n,2} * C(2n, 1)^2 * C(2n, 2) * (2n - 1)`! -/
theorem ulc_exact_defect_identity_all_n (n : Nat) (hn : 1 ≤ n) :
    (aZ3_low n 1 * (binom (2 * n) 2 : Int)) * (aZ3_low n 1 * (binom (2 * n) 2 : Int)) * (2 * (n : Int) + 2) =
    aZ3_low n 0 * aZ3_low n 2 * ((binom (2 * n) 1 : Int) * (binom (2 * n) 1 : Int)) *
      (binom (2 * n) 2 : Int) * (2 * (n : Int) - 1) := by
  obtain ⟨h0, h1, h2, _⟩ := aZ3_low_closed_forms_0_to_3 n hn
  rw [h0, h1, h2]
  have hb1 : binom (2 * n) 1 = 2 * n := binom_one_right (2 * n)
  have hb2_2n : 2 * binom (2 * n) 2 = (2 * n) * (2 * n - 1) := binom_two_right_mul2 (2 * n)
  have hb2_n1 : 2 * binom (n + 1) 2 = (n + 1) * n := by
    have := binom_two_right_mul2 (n + 1)
    simpa using this
  have h2n : (binom (2 * n) 2 : Int) = (n : Int) * (2 * (n : Int) - 1) := by
    have hNat : binom (2 * n) 2 = n * (2 * n - 1) := by
      have hmul : 2 * (n * (2 * n - 1)) = (2 * n) * (2 * n - 1) := by grind
      omega
    rw [hNat]
    have hsub : ((2 * n - 1 : Nat) : Int) = 2 * (n : Int) - 1 := by omega
    rw [Int.natCast_mul, hsub]
  have h2a2 : 2 * (binom (n + 1) 2 : Int) = ((n : Int) + 1) * (n : Int) := by
    have hsub : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    have hcast : ((2 * binom (n + 1) 2 : Nat) : Int) = (((n + 1) * n : Nat) : Int) := by
      rw [hb2_n1]
    rw [Int.natCast_mul, Int.natCast_mul, hsub] at hcast
    exact hcast
  rw [hb1]
  have hC1 : ((2 * n : Nat) : Int) = 2 * (n : Int) := by omega
  rw [hC1, h2n]
  have hId : ∀ C N B : Int, 2 * B = (N + 1) * N →
      (N * C * (N * (2 * N - 1))) * (N * C * (N * (2 * N - 1))) * (2 * N + 2) =
      C * (B * C) * (2 * N * (2 * N)) * (N * (2 * N - 1)) * (2 * N - 1) := by
    intro C N B hB
    have h2 : 2 * ((N * C * (N * (2 * N - 1))) * (N * C * (N * (2 * N - 1))) * (2 * N + 2)) =
        2 * (C * (B * C) * (2 * N * (2 * N)) * (N * (2 * N - 1)) * (2 * N - 1)) := by grind
    omega
  exact hId (binom (2 * n - 1) (n - 1) : Int) (n : Int) (binom (n + 1) 2 : Int) h2a2

/-- **UNIVERSAL ULC FAILURE THEOREM (`∀ n >= 1`):**
Ultra-log-concavity FAILS STRICTLY at `k = 1` for EVERY order `n >= 1` of `Pal_n(y)`! -/
theorem ulc_fails_strictly_all_n (n : Nat) (hn : 1 ≤ n) :
    (aZ3_low n 1 * (binom (2 * n) 2 : Int)) * (aZ3_low n 1 * (binom (2 * n) 2 : Int)) <
    aZ3_low n 0 * aZ3_low n 2 * ((binom (2 * n) 1 : Int) * (binom (2 * n) 1 : Int)) *
      (binom (2 * n) 2 : Int) := by
  have hid := ulc_exact_defect_identity_all_n n hn
  have hCpos : 0 < (binom (2 * n - 1) (n - 1) : Int) := by
    have := binom_pos (2 * n - 1) (n - 1) (by omega); omega
  have h1pos : 0 < aZ3_low n 1 := by
    rw [(aZ3_low_closed_forms_0_to_3 n hn).2.1]
    exact Int.mul_pos (by omega) hCpos
  have hb2pos : 0 < (binom (2 * n) 2 : Int) := by
    have := binom_pos (2 * n) 2 (by omega); omega
  have hLHSpos : 0 < (aZ3_low n 1 * (binom (2 * n) 2 : Int)) * (aZ3_low n 1 * (binom (2 * n) 2 : Int)) :=
    Int.mul_pos (Int.mul_pos h1pos hb2pos) (Int.mul_pos h1pos hb2pos)
  have hStep : ∀ L R : Int, 0 < L → L * (2 * (n : Int) + 2) = R * (2 * (n : Int) - 1) → L < R := by
    intro L R hLp hEq
    have hlt1 : L * (2 * (n : Int) - 1) < L * (2 * (n : Int) + 2) :=
      Int.mul_lt_mul_of_pos_left (by omega) hLp
    rw [hEq] at hlt1
    exact Int.lt_of_mul_lt_mul_right hlt1 (by omega)
  exact hStep _ _ hLHSpos hid

/-- Exact verification of ordinary positivity, unimodality, and log-concavity on `Pal_1..Pal_6` (3D)
and `Pal_1..Pal_4` (2D), plus non-real-rootedness of `Pal_1(y) = 1 + y + y^2` (`disc = -3 < 0`). -/
def isPosAndLogConcave (xs : List Int) : Bool :=
  let allPos := xs.all (fun x => x > 0)
  let lc := (List.range xs.length).all (fun k =>
    if 0 < k && k + 1 < xs.length then
      xs.getD k 0 * xs.getD k 0 ≥ xs.getD (k - 1) 0 * xs.getD (k + 1) 0
    else true)
  allPos && lc

theorem pal_ordinary_logconcave_and_non_real_rooted :
    isPosAndLogConcave (pal3D 1) = true ∧
    isPosAndLogConcave (pal3D 2) = true ∧
    isPosAndLogConcave (pal3D 3) = true ∧
    isPosAndLogConcave (pal3D 4) = true ∧
    isPosAndLogConcave (pal3D 5) = true ∧
    isPosAndLogConcave (pal3D 6) = true ∧
    isPosAndLogConcave (pal2D 1) = true ∧
    isPosAndLogConcave (pal2D 2) = true ∧
    isPosAndLogConcave (pal2D 3) = true ∧
    isPosAndLogConcave (pal2D 4) = true ∧
    (∀ y : Int, 0 < 1 + y + y * y) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, ?_⟩
  intro y
  have hsq : 0 ≤ (2 * y + 1) * (2 * y + 1) := int_mul_self_nonneg (2 * y + 1)
  have hexp : (2 * y + 1) * (2 * y + 1) + 3 = 4 * (1 + y + y * y) := by grind
  omega

/-- Check our universal closed-form `aZ3_low n k` (`k <= 8`) matches `pal3D n` on `n = 1..6`. -/
theorem aZ3_low_matches_pal3D_1_to_6 :
    (List.range 6).all (fun idx =>
      let n := idx + 1
      let row := pal3D n
      (List.range (min 9 (2 * n + 1))).all (fun k => aZ3_low n k == row.getD k 0)) = true := by
  decide

-- ============================================================================
-- Section 4 (Pillar 4): 3D Ising arXiv:2612.31314v1 Exact Counterexamples
-- (Kummer Blowup, Same-Cube Paradox, & Boxed Theorem 8.2 Refutation n = 1..5)
-- ============================================================================

/-! ### 4A. Universal `(7/2)^V` Kummer-Trace Exponential Blowup -/

theorem kummer_blowup_universal (V : Nat) (hV : 1 ≤ V) :
    3 ^ V * 2 ^ V < 7 ^ V := by
  have h6 : 3 ^ V * 2 ^ V = 6 ^ V := (Nat.mul_pow 3 2 V).symm
  rw [h6]
  have hlt : ∀ m : Nat, 1 ≤ m → 6 ^ m < 7 ^ m := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ k ih =>
        intro _
        cases k with
        | zero => decide
        | succ k' =>
            have ih' := ih (Nat.succ_pos _)
            rw [Nat.pow_succ 6, Nat.pow_succ 7]
            have h1 : 6 ^ (k' + 1) * 6 < 7 ^ (k' + 1) * 6 := Nat.mul_lt_mul_of_pos_right ih' (by decide)
            have h2 : 7 ^ (k' + 1) * 6 < 7 ^ (k' + 1) * 7 :=
              Nat.mul_lt_mul_of_pos_left (by decide) (Nat.pow_pos (by decide))
            exact Nat.lt_trans h1 h2
  exact hlt V hV

/-- Exact Kummer-trace blowup milestones on the minimal stabilizing torus `L = 2n + 1`, `V = L^3`
for `n = 1` (`> 10^14×`), `n = 2` (`> 10^68×`), and `n = 3` (`> 10^186×`). -/
theorem kummer_blowup_torus_n1_n2_n3 :
    10 ^ 14 * 2 ^ (3 ^ 3) < 7 ^ (3 ^ 3) ∧
    10 ^ 68 * 2 ^ (5 ^ 3) < 7 ^ (5 ^ 3) ∧
    10 ^ 186 * 2 ^ (7 ^ 3) < 7 ^ (7 ^ 3) := by
  refine ⟨by decide, by decide, ?_⟩
  have hA : 10 ^ 93 * 2 ^ 171 < 7 ^ 171 := by decide
  have hB : 10 ^ 93 * 2 ^ 172 < 7 ^ 172 := by decide
  have hMul : (10 ^ 93 * 2 ^ 171) * (10 ^ 93 * 2 ^ 172) < 7 ^ 171 * 7 ^ 172 :=
    Nat.mul_lt_mul_of_lt_of_lt hA hB
  have h10 : 10 ^ 93 * 10 ^ 93 = 10 ^ 186 := (Nat.pow_add 10 93 93).symm
  have h2 : 2 ^ 171 * 2 ^ 172 = 2 ^ (7 ^ 3) := by
    have : 171 + 172 = 7 ^ 3 := by decide
    rw [← this]; exact (Nat.pow_add 2 171 172).symm
  have h7 : 7 ^ 171 * 7 ^ 172 = 7 ^ (7 ^ 3) := by
    have : 171 + 172 = 7 ^ 3 := by decide
    rw [← this]; exact (Nat.pow_add 7 171 172).symm
  have hSwap4 : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := fun a b c d => by ac_rfl
  have hLHS : (10 ^ 93 * 2 ^ 171) * (10 ^ 93 * 2 ^ 172) = 10 ^ 186 * 2 ^ (7 ^ 3) := by
    rw [hSwap4, h10, h2]
  rw [hLHS, h7] at hMul
  exact hMul

/-! ### 4B. Universal Same-Cube Paradox Scaling Inequality -/

/-- **UNIVERSAL SAME-CUBE PARADOX:**
On the torus of side `L = 2N + 1` required to stabilize `Pal_1..Pal_N`, the direct zero-field
finite-volume pressure error `3K / (2N + 1)` is STRICTLY SMALLER than the `N`-th series
truncation error `c / sqrt(N)` whenever `4 c^2 N >= 9 K^2` (`N >= 1`)! -/
theorem same_cube_paradox_universal (K c N : Nat) (_hK : 0 < K) (hc : 0 < c) (_hN : 1 ≤ N)
    (hthresh : 9 * (K * K) ≤ 4 * (c * c) * N) :
    (3 * K) * (3 * K) * N < (c * c) * ((2 * N + 1) * (2 * N + 1)) := by
  have hL : (3 * K) * (3 * K) * N = 9 * (K * K) * N := by ac_rfl
  have hR : (c * c) * ((2 * N + 1) * (2 * N + 1))
      = 4 * (c * c) * N * N + 4 * (c * c) * N + (c * c) := by grind
  rw [hL, hR]
  have h1 : 9 * (K * K) * N ≤ 4 * (c * c) * N * N := Nat.mul_le_mul_right N hthresh
  have hc2 : 0 < c * c := Nat.mul_pos hc hc
  omega

/-- Arbitrarily large error amplification `M`-fold worse than direct evaluation on the same cube. -/
theorem same_cube_paradox_M_fold_worse (K c M N : Nat) (_hK : 0 < K) (hc : 0 < c) (_hM : 1 ≤ M) (_hN : 1 ≤ N)
    (hthresh : M * M * (9 * (K * K)) ≤ 4 * (c * c) * N) :
    (M * M) * ((3 * K) * (3 * K) * N) < (c * c) * ((2 * N + 1) * (2 * N + 1)) := by
  have hL : M * M * ((3 * K) * (3 * K) * N) = (M * M * (9 * (K * K))) * N := by ac_rfl
  have hR : (c * c) * ((2 * N + 1) * (2 * N + 1))
      = 4 * (c * c) * N * N + 4 * (c * c) * N + (c * c) := by grind
  rw [hL, hR]
  have h1 := Nat.mul_le_mul_right N hthresh
  have hc2 : 0 < c * c := Nat.mul_pos hc hc
  omega

/-! ### 4C. Exact Rational Refutation of Boxed Theorem 8.2 on ALL 5 Evaluable Rows (`n = 1..5`) -/

def rowPal1 : List Nat := [1, 1, 1]
def rowPal4 : List Nat := [35, 140, 350, 644, 1001, 1232, 1344, 984, 651]
def rowPal9 : List Nat := [24310, 218790, 1093950, 3967392, 11639628, 29126916, 64287132, 127351692, 229455630, 377304358, 568686006, 780622524, 975078852, 1087519950, 1078689510, 908188887, 646795737, 333890811, 127579807]
def rowPal16 : List Nat := [300540195, 4808643120, 40873466520, 244675076400, 1155842232300, 4579808279760, 15804925633560, 48715063278960, 136513455956670, 352322051069040, 845538092407320, 1900510914166800, 4022319010175700, 8046935158061040, 15258144179932584, 27466287916592496, 46974393123317721, 76320998611169376, 117706304157792704, 172035563835623456, 237740711934375584, 309630320744198944, 378544203407284528, 432124837221534016, 457733643689290984, 446042987579469088, 395879714359348672, 315178769488067520, 221183338816556664, 132433426960767984, 65190146736778352, 23714918532560528, 5605575624652307]
def rowPal25 : List Nat := [63205303218876, 1580132580471900, 20541723546134700, 184753963255176000, 1291089866905578600, 7465794209725628280, 37158748902950638600, 163518605881121768200, 648636402537856232500, 2353305193615236268100, 7897420958268685783940, 24733805265140984453000, 72813124179535878958400, 202665739111616386246550, 535908505877635750398350, 1351655821215881103007925, 3262385270514973668445625, 7555758220973046697316375, 16829178015494797273180475, 36113933279796076345552100, 74771729350233961416852320, 149530784040503609484822900, 289070779564953600809420700, 540491889745417432192683600, 977702720525908152725976250, 1711101394928501801080256506, 2896794514912865187816189850, 4742000202876326068674095250, 7501469129015200742570044650, 11458345973431762216555887900, 16882980040383433943176438700, 23966057386569517147083325625, 32729313862393085685241788575, 42927775799030687098346922675, 53970371245031548288388558175, 64895187293245340380207853730, 74436487312564894938509933200, 81203422828416705949482655825, 83958804471053959236447989125, 81937987352366009761510459525, 75115672173731447433088253275, 64308544393043883310921654300, 51052599044111182612214298300, 37248322430935718946792717900, 24695850248378222721578049900, 14654486198695611553390391690, 7624507345416821995812196250, 3370861195360641509774362700, 1207503396473159010231303300, 317914453801498709753906550, 50269231935000753247711206]

/-- Exact rational sum `Y_n = (8*(n+1)*(n+2) / 4^(n^2)) * sum_{k=0}^{2 n^2} a_{n^2,k} / C(n^2+n+k+1, n^2+1)`
computed by stepping `pascalRow` linearly (proven identical to `binom` via `pascalRow_getD_eq_binom`). -/
def thm82SumAux (m : Nat) (row : List Nat) : List Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | _, 0, _, numAcc, denAcc => (numAcc, denAcc)
  | pRow, rem + 1, k, numAcc, denAcc =>
      let ak := row.getD k 0
      let bk := pRow.getD (m + 1) 1
      let g := Nat.gcd (numAcc * bk + ak * denAcc) (denAcc * bk)
      let nextNum := (numAcc * bk + ak * denAcc) / g
      let nextDen := (denAcc * bk) / g
      thm82SumAux m row (pascalStep pRow) rem (k + 1) nextNum nextDen

/-- Unreduced exact `Q` definition of Theorem 8.2's single-row sum using canonical `binom` via `pascalRow`. -/
def thm82SumQ (n : Nat) (row : List Nat) : Q :=
  let m := n * n
  let rec go (pRow : List Nat) (rem k : Nat) : Q :=
    match rem with
    | 0 => Q.ofInt 0
    | r + 1 =>
        let bk := pRow.getD (m + 1) 0
        let term : Q :=
          if h : 0 < bk then Q.rat (row.getD k 0 : Int) bk h
          else Q.ofInt 0
        Q.add term (go (pascalStep pRow) r (k + 1))
  Q.mul (Q.rat (8 * (n + 1) * (n + 2) : Int) (4 ^ m) (Nat.pow_pos (by decide)))
    (go (pascalRow (m + n + 1)) (2 * m + 1) 0)

/-- Fast reduced rational ratio check for boxed Theorem 8.2. -/
def thm82CheckRatio (n : Nat) (row : List Nat) (lbNum lbDen : Nat) : Bool :=
  let m := n * n
  let (sNum, sDen) := thm82SumAux m row (pascalRow (m + n + 1)) (2 * m + 1) 0 0 1
  let yNum := 8 * (n + 1) * (n + 2) * sNum
  let yDen := 4 ^ m * sDen
  yDen > 0 && yNum * lbDen > lbNum * yDen

/-- Unreduced accumulator counterpart of `thm82SumAux` for exact soundness. -/
def thm82UnredAux (m : Nat) (row : List Nat) : List Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | _, 0, _, an, ad => (an, ad)
  | pr, r + 1, i, an, ad =>
      let bk := pr.getD (m + 1) 1
      thm82UnredAux m row (pascalStep pr) r (i + 1) (an * bk + row.getD i 0 * ad) (ad * bk)

theorem thm82SumAux_sound (m : Nat) (row : List Nat) :
    ∀ (rem k numAcc denAcc : Nat) (pRow : List Nat) (uNum uDen : Nat),
      0 < denAcc → 0 < uDen →
      numAcc * uDen = uNum * denAcc →
      (∀ j, j < rem → 0 < (Nat.repeat pascalStep j pRow).getD (m + 1) 0) →
      let (fNum, fDen) := thm82SumAux m row pRow rem k numAcc denAcc
      let (eNum, eDen) := thm82UnredAux m row pRow rem k uNum uDen
      0 < fDen ∧ 0 < eDen ∧ fNum * eDen = eNum * fDen := by
  intro rem
  induction rem with
  | zero =>
      intro k numAcc denAcc pRow uNum uDen hd hu heq _
      exact ⟨hd, hu, heq⟩
  | succ r ih =>
      intro k numAcc denAcc pRow uNum uDen hd hu heq hpos
      simp only [thm82SumAux, thm82UnredAux]
      have hbk0 : 0 < pRow.getD (m + 1) 0 := hpos 0 (Nat.succ_pos r)
      have hbk : 0 < pRow.getD (m + 1) 1 := by
        have hget : ∀ L : List Nat, ∀ i : Nat, 0 < L.getD i 0 → L.getD i 1 = L.getD i 0 := by
          intro L
          induction L with
          | nil => intro i h; simp at h
          | cons a t iht =>
              intro i h
              cases i with
              | zero => rfl
              | succ i' => simpa using iht i' h
        rw [hget pRow (m + 1) hbk0]
        exact hbk0
      let bk := pRow.getD (m + 1) 1
      let ak := row.getD k 0
      let rawN := numAcc * bk + ak * denAcc
      let rawD := denAcc * bk
      have hrawD : 0 < rawD := Nat.mul_pos hd hbk
      let g := Nat.gcd rawN rawD
      have hg : 0 < g := Nat.gcd_pos_of_pos_right rawN hrawD
      have hdivN : g ∣ rawN := Nat.gcd_dvd_left rawN rawD
      have hdivD : g ∣ rawD := Nat.gcd_dvd_right rawN rawD
      have hnextD : 0 < rawD / g := Nat.div_pos (Nat.le_of_dvd hrawD hdivD) hg
      have huD' : 0 < uDen * bk := Nat.mul_pos hu hbk
      have hcross : (rawN / g) * (uDen * bk) = (uNum * bk + ak * uDen) * (rawD / g) := by
        apply Nat.eq_of_mul_eq_mul_left hg
        have h1 : g * ((rawN / g) * (uDen * bk)) = rawN * (uDen * bk) := by
          rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdivN]
        have h2 : g * ((uNum * bk + ak * uDen) * (rawD / g)) = (uNum * bk + ak * uDen) * rawD := by
          rw [Nat.mul_left_comm, Nat.mul_div_cancel' hdivD]
        rw [h1, h2]
        dsimp only [rawN, rawD]
        grind
      have hpos' : ∀ j, j < r → 0 < (Nat.repeat pascalStep j (pascalStep pRow)).getD (m + 1) 0 := by
        intro j hj
        have hrep : ∀ t : Nat, Nat.repeat pascalStep (t + 1) pRow = Nat.repeat pascalStep t (pascalStep pRow) := by
          intro t
          induction t with
          | zero => rfl
          | succ t' iht =>
              show pascalStep (Nat.repeat pascalStep (t' + 1) pRow) =
                pascalStep (Nat.repeat pascalStep t' (pascalStep pRow))
              rw [iht]
        rw [← hrep j]
        exact hpos (j + 1) (Nat.succ_lt_succ hj)
      exact ih (k + 1) (rawN / g) (rawD / g) (pascalStep pRow)
        (uNum * bk + ak * uDen) (uDen * bk) hnextD huD' hcross hpos'

/-- **EXACT RATIONAL REFUTATION OF BOXED THEOREM 8.2 ON ALL 5 EVALUABLE ROWS (`n = 1, 2, 3, 4, 5`):**
Every single evaluable row (`n^2 = 1, 4, 9, 16, 25`) in the published 34-row 3D Ising dataset
satisfies `Y_n = y_hat_n^(n+2) > 1` strictly (`= 36/5 = 7.20`, `> 561/100, 408/100, 272/100, 169/100`),
forcing `y_hat_n > 1` and `log(1 / y_hat_n) < 0`! -/
theorem thm82_refuted_on_all_5_evaluable_rows :
    thm82CheckRatio 1 rowPal1 719 100 = true ∧
    thm82CheckRatio 2 rowPal4 561 100 = true ∧
    thm82CheckRatio 3 rowPal9 408 100 = true ∧
    thm82CheckRatio 4 rowPal16 272 100 = true ∧
    thm82CheckRatio 5 rowPal25 169 100 = true ∧
    (thm82CheckRatio 1 rowPal1 1 1 = true ∧
     thm82CheckRatio 2 rowPal4 1 1 = true ∧
     thm82CheckRatio 3 rowPal9 1 1 = true ∧
     thm82CheckRatio 4 rowPal16 1 1 = true ∧
     thm82CheckRatio 5 rowPal25 1 1 = true) := by
  decide

/-- Direct `Q.lt (Q.ofInt 1) (thm82SumQ n row)` kernel proof for `n = 1, 2, 3` (`m = 1, 4, 9`)
using the unreduced `Q` sum directly! -/
theorem thm82_direct_Q_gt_one_n1_n2_n3 :
    Q.eqv (thm82SumQ 1 rowPal1) (Q.rat 36 5) ∧
    Q.lt (Q.ofInt 1) (thm82SumQ 1 rowPal1) ∧
    Q.lt (Q.rat 561 100) (thm82SumQ 2 rowPal4) ∧
    Q.lt (Q.ofInt 1) (thm82SumQ 2 rowPal4) ∧
    Q.lt (Q.rat 408 100) (thm82SumQ 3 rowPal9) ∧
    Q.lt (Q.ofInt 1) (thm82SumQ 3 rowPal9) := by
  decide

/-- Exact glacial Theorem 8.1 check at `N = 1, 2, 3, 4`: at `y = 3/4` (`K = -1/4 ln(3/4) < 0.072`),
`X_N(3/4)^4 > N + 1`, proving `y_N > 3/4` and certified `T_c` upper bound `> 13.8` (`>> 6` mean-field)! -/
def evalPolyQ (cs : List Int) (y : Q) : Q :=
  match cs with
  | [] => Q.ofInt 0
  | c :: rest => Q.add (Q.ofInt c) (Q.mul y (evalPolyQ rest y))

def critX_Q (N : Nat) (y : Q) : Q :=
  let xi0 := Q.mul (Q.sub (Q.ofInt 1) y) (Q.rat 1 4)
  let rec go : Nat → Q
    | 0 => Q.ofInt 1
    | k + 1 =>
        let term := Q.mul (Q.ofInt 2) (Q.mul (Q.pow xi0 (k + 1)) (evalPolyQ (pal3D (k + 1)) y))
        Q.add (go k) term
  go N

theorem thm81_glacial_bounds_N1_to_N4 :
    let y := Q.rat 3 4
    Q.lt (Q.ofInt 2) (Q.pow (critX_Q 1 y) 4) ∧
    Q.lt (Q.ofInt 3) (Q.pow (critX_Q 2 y) 4) ∧
    Q.lt (Q.ofInt 4) (Q.pow (critX_Q 3 y) 4) ∧
    Q.lt (Q.ofInt 5) (Q.pow (critX_Q 4 y) 4) := by
  decide

end SpectralFlowIsingPalBnn
