import Init

/-!
# Ten-Slot Book Proof: Riordan-Fibonacci Decomposition Core

Pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero Std, zero `sorry`,
zero `native_decide`, zero `ofReduceBool`, zero `set_option`).
-/

namespace TenslotBookproofRiordan

/-! ## Section 0: Summation and sign helpers -/

def sumRange (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRange f n + f n

theorem sumRange_zero (f : Nat → Int) : sumRange f 0 = 0 := rfl
theorem sumRange_succ (f : Nat → Int) (n : Nat) : sumRange f (n + 1) = sumRange f n + f n := rfl

def neg1Pow : Nat → Int
  | 0 => 1
  | n + 1 => -neg1Pow n

theorem neg1Pow_zero : neg1Pow 0 = 1 := rfl
theorem neg1Pow_succ (n : Nat) : neg1Pow (n + 1) = -neg1Pow n := rfl

theorem neg1Pow_add (a b : Nat) : neg1Pow (a + b) = neg1Pow a * neg1Pow b := by
  induction b with
  | zero => simp [neg1Pow_zero]
  | succ b ih =>
    rw [Nat.add_succ, neg1Pow_succ, ih, neg1Pow_succ, Int.mul_neg]

/-! ## Section 1: Binomial coefficients, Fibonacci, and Riordan recurrences -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_left (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_gt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose_succ_succ]
      have h1 : n < k := by omega
      have h2 : n < k + 1 := by omega
      rw [ih k h1, ih (k + 1) h2]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_succ_succ, ih]
    have h : n < n + 1 := by omega
    rw [choose_gt n (n + 1) h]

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_zero : fib 0 = 0 := rfl
theorem fib_one : fib 1 = 1 := rfl
theorem fib_rec (n : Nat) : fib (n + 2) = fib (n + 1) + fib n := rfl

def fibInt : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fibInt (n + 1) + fibInt n

theorem fibInt_zero : fibInt 0 = 0 := rfl
theorem fibInt_one : fibInt 1 = 1 := rfl
theorem fibInt_rec (n : Nat) : fibInt (n + 2) = fibInt (n + 1) + fibInt n := rfl

theorem cassini (n : Nat) :
    fibInt (n + 2) * fibInt n - fibInt (n + 1) * fibInt (n + 1) = neg1Pow (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h3 : fibInt (n + 3) = fibInt (n + 2) + fibInt (n + 1) := fibInt_rec (n + 1)
    have hsq : fibInt (n + 1) * fibInt (n + 1) = fibInt (n + 2) * fibInt n - neg1Pow (n + 1) := by
      omega
    have hexpand : (fibInt (n + 2) + fibInt (n + 1)) * fibInt (n + 1) =
        fibInt (n + 2) * fibInt (n + 1) + fibInt (n + 1) * fibInt (n + 1) := by
      rw [Int.add_mul]
    have hcancel : fibInt (n + 2) * fibInt (n + 1) + (fibInt (n + 2) * fibInt n - neg1Pow (n + 1)) -
        fibInt (n + 2) * fibInt (n + 2) = -neg1Pow (n + 1) := by
      have h2 : fibInt (n + 2) = fibInt (n + 1) + fibInt n := fibInt_rec n
      rw [h2]
      grind
    calc
      fibInt ((n + 1) + 2) * fibInt (n + 1) - fibInt ((n + 1) + 1) * fibInt ((n + 1) + 1)
          = fibInt (n + 3) * fibInt (n + 1) - fibInt (n + 2) * fibInt (n + 2) := rfl
      _ = (fibInt (n + 2) + fibInt (n + 1)) * fibInt (n + 1) - fibInt (n + 2) * fibInt (n + 2) := by rw [h3]
      _ = (fibInt (n + 2) * fibInt (n + 1) + fibInt (n + 1) * fibInt (n + 1)) - fibInt (n + 2) * fibInt (n + 2) := by rw [hexpand]
      _ = fibInt (n + 2) * fibInt (n + 1) + (fibInt (n + 2) * fibInt n - neg1Pow (n + 1)) - fibInt (n + 2) * fibInt (n + 2) := by rw [hsq]
      _ = -neg1Pow (n + 1) := hcancel
      _ = neg1Pow ((n + 1) + 1) := rfl

theorem fibInt_add (m n : Nat) :
    fibInt (m + n + 1) = fibInt (m + 1) * fibInt (n + 1) + fibInt m * fibInt n := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    match n with
    | 0 => simp [fibInt_zero, fibInt_one]
    | 1 =>
      have h : fibInt (m + 1 + 1) = fibInt (m + 1) + fibInt m := by
        rw [show m + 1 + 1 = m + 2 from rfl, fibInt_rec m]
      calc
        fibInt (m + 1 + 1) = fibInt (m + 1) + fibInt m := h
        _ = fibInt (m + 1) * 1 + fibInt m * 1 := by simp
        _ = fibInt (m + 1) * fibInt 2 + fibInt m * fibInt 1 := by
          simp [fibInt_one, fibInt_rec 0, fibInt_zero]
    | n + 2 =>
      have ih0 := ih n (by omega) m
      have ih1 := ih (n + 1) (by omega) m
      have step : fibInt (m + (n + 2) + 1) = fibInt (m + (n + 1) + 1) + fibInt (m + n + 1) := by
        have e1 : m + (n + 2) + 1 = (m + n + 1) + 2 := by omega
        have e2 : m + (n + 1) + 1 = (m + n + 1) + 1 := by omega
        rw [e1, fibInt_rec (m + n + 1), e2]
      have fn : fibInt ((n + 2) + 1) = fibInt (n + 2) + fibInt (n + 1) := fibInt_rec (n + 1)
      calc
        fibInt (m + (n + 2) + 1) = fibInt (m + (n + 1) + 1) + fibInt (m + n + 1) := step
        _ = (fibInt (m + 1) * fibInt ((n + 1) + 1) + fibInt m * fibInt (n + 1)) +
            (fibInt (m + 1) * fibInt (n + 1) + fibInt m * fibInt n) := by rw [ih1, ih0]
        _ = fibInt (m + 1) * (fibInt ((n + 1) + 1) + fibInt (n + 1)) +
            fibInt m * (fibInt (n + 1) + fibInt n) := by
          rw [Int.mul_add, Int.mul_add]
          grind
        _ = fibInt (m + 1) * fibInt ((n + 2) + 1) + fibInt m * fibInt (n + 2) := by rw [fn, fibInt_rec n]

/-! ### The `d(s, ell)` decomposition functions -/

def d1 : Nat → Int
  | 0 => 1
  | _ + 1 => 0

theorem d1_zero : d1 0 = 1 := rfl
theorem d1_succ (s : Nat) : d1 (s + 1) = 0 := rfl

def d2 : Nat → Int
  | 0 => 1
  | 1 => 0
  | s + 2 => d2 s

theorem d2_zero : d2 0 = 1 := rfl
theorem d2_one : d2 1 = 0 := rfl
theorem d2_rec (s : Nat) : d2 (s + 2) = d2 s := rfl

theorem d2_alt (s : Nat) : d2 (s + 1) = 1 - d2 s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    match s with
    | 0 => simp [d2_zero, d2_one]
    | 1 => simp [d2_one, d2_rec 0, d2_zero]
    | s + 2 =>
      have h1 : d2 (s + 2 + 1) = d2 (s + 1) := by
        rw [show s + 2 + 1 = (s + 1) + 2 by omega, d2_rec (s + 1)]
      have h2 : d2 (s + 2) = d2 s := d2_rec s
      rw [h1, h2]
      have ihs := ih s (by omega)
      omega

def d3 : Nat → Int
  | 0 => 1
  | 1 => 0
  | s + 2 => d3 (s + 1) + d3 s

theorem d3_zero : d3 0 = 1 := rfl
theorem d3_one : d3 1 = 0 := rfl
theorem d3_rec (s : Nat) : d3 (s + 2) = d3 (s + 1) + d3 s := rfl

def fibExt : Nat → Int
  | 0 => 1
  | n + 1 => fibInt n

theorem fibExt_zero : fibExt 0 = 1 := rfl
theorem fibExt_succ (n : Nat) : fibExt (n + 1) = fibInt n := rfl

theorem fibExt_rec (n : Nat) : fibExt (n + 2) = fibExt (n + 1) + fibExt n := by
  rw [fibExt_succ, fibExt_succ]
  match n with
  | 0 => simp [fibExt_zero, fibInt_zero, fibInt_one]
  | m + 1 =>
    rw [fibExt_succ]
    exact fibInt_rec m

theorem d3_eq_fibExt (s : Nat) : d3 s = fibExt s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    match s with
    | 0 => rw [d3_zero, fibExt_zero]
    | 1 => rw [d3_one, fibExt_succ, fibInt_zero]
    | s + 2 =>
      rw [d3_rec, fibExt_rec, ih (s + 1) (by omega), ih s (by omega)]

/-! ### Binomial sums of `d(s, ell)` -/

def binomSum (m : Nat) (d : Nat → Int) : Int :=
  sumRange (fun s => (choose m s : Int) * d s) (m + 1)

theorem sumRange_choose_d1_eq_one (m k : Nat) (hk : 0 < k) :
    sumRange (fun s => (choose m s : Int) * d1 s) k = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sumRange_succ]
    by_cases hk' : k = 0
    · subst hk'
      simp [sumRange, choose_zero_right, d1_zero]
    · have hd1 : d1 k = 0 := by
        cases k with
        | zero => contradiction
        | succ k' => exact d1_succ k'
      rw [hd1, Int.mul_zero, Int.add_zero]
      exact ih (by omega)

theorem binomSum_d1 (m : Nat) : binomSum m d1 = 1 := by
  rw [binomSum]
  apply sumRange_choose_d1_eq_one m (m + 1)
  omega

/-! ### Riordan numbers and concrete witnesses -/

def riordan : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * (2 * riordan (n + 1) + 3 * riordan n) / (n + 3)

theorem riordan_0 : riordan 0 = 1 := rfl
theorem riordan_1 : riordan 1 = 0 := rfl
theorem riordan_2 : riordan 2 = 1 := by decide
theorem riordan_3 : riordan 3 = 1 := by decide
theorem riordan_4 : riordan 4 = 3 := by decide
theorem riordan_5 : riordan 5 = 6 := by decide
theorem riordan_6 : riordan 6 = 15 := by decide
theorem riordan_7 : riordan 7 = 36 := by decide
theorem riordan_8 : riordan 8 = 91 := by decide

theorem riordan_rec_2 : (2 + 1) * riordan 2 = (2 - 1) * (2 * riordan 1 + 3 * riordan 0) := by decide
theorem riordan_rec_3 : (3 + 1) * riordan 3 = (3 - 1) * (2 * riordan 2 + 3 * riordan 1) := by decide
theorem riordan_rec_4 : (4 + 1) * riordan 4 = (4 - 1) * (2 * riordan 3 + 3 * riordan 2) := by decide
theorem riordan_rec_5 : (5 + 1) * riordan 5 = (5 - 1) * (2 * riordan 4 + 3 * riordan 3) := by decide
theorem riordan_rec_6 : (6 + 1) * riordan 6 = (6 - 1) * (2 * riordan 5 + 3 * riordan 4) := by decide
theorem riordan_rec_7 : (7 + 1) * riordan 7 = (7 - 1) * (2 * riordan 6 + 3 * riordan 5) := by decide
theorem riordan_rec_8 : (8 + 1) * riordan 8 = (8 - 1) * (2 * riordan 7 + 3 * riordan 6) := by decide

/-! ### Concrete `d(s, ell)` and `D(m, ell)` witnesses -/

def d4 : Nat → Int
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 5
  | 6 => 11
  | 7 => 21
  | 8 => 43
  | _ => 0

theorem d4_0 : d4 0 = 1 := rfl
theorem d4_1 : d4 1 = 0 := rfl
theorem d4_2 : d4 2 = 1 := rfl
theorem d4_3 : d4 3 = 1 := rfl
theorem d4_4 : d4 4 = 3 := rfl
theorem d4_5 : d4 5 = 5 := rfl
theorem d4_6 : d4 6 = 11 := rfl
theorem d4_7 : d4 7 = 21 := rfl
theorem d4_8 : d4 8 = 43 := rfl

theorem D_1_3 : binomSum 1 d3 = 1 := by decide
theorem D_2_3 : binomSum 2 d3 = 2 := by decide
theorem D_3_3 : binomSum 3 d3 = 5 := by decide
theorem D_4_3 : binomSum 4 d3 = 13 := by decide
theorem D_5_3 : binomSum 5 d3 = 34 := by decide
theorem D_6_3 : binomSum 6 d3 = 89 := by decide
theorem D_7_3 : binomSum 7 d3 = 233 := by decide
theorem D_8_3 : binomSum 8 d3 = 610 := by decide

theorem fib_15_eq_610 : fib 15 = 610 := by decide
theorem D_8_3_eq_fib_15 : binomSum 8 d3 = (fib 15 : Int) := by decide

theorem D_1_4 : binomSum 1 d4 = 1 := by decide
theorem D_2_4 : binomSum 2 d4 = 2 := by decide
theorem D_3_4 : binomSum 3 d4 = 5 := by decide
theorem D_4_4 : binomSum 4 d4 = 14 := by decide
theorem D_5_4 : binomSum 5 d4 = 41 := by decide
theorem D_6_4 : binomSum 6 d4 = 122 := by decide
theorem D_7_4 : binomSum 7 d4 = 365 := by decide
theorem D_8_4 : binomSum 8 d4 = 1094 := by decide

theorem D_1_2 : binomSum 1 d2 = 1 := by decide
theorem D_2_2 : binomSum 2 d2 = 2 := by decide
theorem D_3_2 : binomSum 3 d2 = 4 := by decide
theorem D_4_2 : binomSum 4 d2 = 8 := by decide
theorem D_5_2 : binomSum 5 d2 = 16 := by decide
theorem D_6_2 : binomSum 6 d2 = 32 := by decide
theorem D_7_2 : binomSum 7 d2 = 64 := by decide
theorem D_8_2 : binomSum 8 d2 = 128 := by decide

theorem D_1_1 : binomSum 1 d1 = 1 := by decide
theorem D_2_1 : binomSum 2 d1 = 1 := by decide
theorem D_3_1 : binomSum 3 d1 = 1 := by decide
theorem D_8_1 : binomSum 8 d1 = 1 := by decide

/-! ## Section 2: Leibniz pigeonhole and balanced pair-difference laws -/

def productDeriv : List (Int × Int) → Nat → Int
  | [], 0 => 1
  | [], _ + 1 => 0
  | (_, b) :: fs, 0 => b * productDeriv fs 0
  | (a, b) :: fs, k + 1 => b * productDeriv fs (k + 1) + ((k + 1 : Nat) : Int) * a * productDeriv fs k

theorem productDeriv_nil_zero : productDeriv [] 0 = 1 := rfl
theorem productDeriv_nil_succ (k : Nat) : productDeriv [] (k + 1) = 0 := rfl

theorem productDeriv_single_second (a b : Int) : productDeriv [(a, b)] 2 = 0 := by
  simp [productDeriv]

theorem productDeriv_single_third (a b : Int) : productDeriv [(a, b)] 3 = 0 := by
  simp [productDeriv]

theorem productDeriv_eq_zero_of_length_lt (fs : List (Int × Int)) (k : Nat)
    (h : fs.length < k) : productDeriv fs k = 0 := by
  induction fs generalizing k with
  | nil =>
    cases k with
    | zero => omega
    | succ k => rfl
  | cons f fs ih =>
    rcases f with ⟨a, b⟩
    cases k with
    | zero => omega
    | succ k =>
      simp [productDeriv]
      have hlen : fs.length < k + 1 := by
        have htotal : ((a, b) :: fs).length = fs.length + 1 := by simp
        omega
      have hlen' : fs.length < k := by
        have htotal : ((a, b) :: fs).length = fs.length + 1 := by simp
        omega
      rw [ih (k + 1) hlen, ih k hlen']
      simp

theorem productDeriv_two_second (a1 b1 a2 b2 : Int) :
    productDeriv [(a1, b1), (a2, b2)] 2 = 2 * a1 * a2 := by
  simp [productDeriv]

theorem productDeriv_two_third (a1 b1 a2 b2 : Int) :
    productDeriv [(a1, b1), (a2, b2)] 3 = 0 := by
  apply productDeriv_eq_zero_of_length_lt
  simp

theorem productDeriv_three_fourth (a1 b1 a2 b2 a3 b3 : Int) :
    productDeriv [(a1, b1), (a2, b2), (a3, b3)] 4 = 0 := by
  apply productDeriv_eq_zero_of_length_lt
  simp

/-! ### Balanced pair-difference functionals (universal algebraic laws) -/

theorem pairDiff_antisymm (a b : Int) : (a - b) + (b - a) = 0 := by
  grind

theorem pairDiff_const (c : Int) : (c - c) = 0 := by
  grind

theorem pairDiff_sum_split (x0 x1 x2 x3 : Int) :
    (x0 - x1) + (x2 - x3) = (x0 + x2) - (x1 + x3) := by
  grind

theorem pairDiff_codim1 (x0 x1 x2 x3 : Int)
    (h1 : x0 - x1 = 0) (h2 : x2 - x3 = 0) (hsum : x0 + x1 + x2 + x3 = 0) :
    x2 = -x0 ∧ x3 = -x1 := by
  have hx1 : x1 = x0 := by omega
  have hx3 : x3 = x2 := by omega
  rw [hx1, hx3] at hsum
  rw [hx1, hx3]
  have h : 2 * x0 + 2 * x2 = 0 := by omega
  have hx2 : x2 = -x0 := by omega
  have hx3' : x2 = -x0 := hx2
  exact And.intro hx2 hx3'

theorem pairDiff_linear_independent (c1 c2 : Int)
    (h : ∀ x0 x1 x2 x3 : Int, c1 * (x0 - x1) + c2 * (x2 - x3) = 0) :
    c1 = 0 ∧ c2 = 0 := by
  have h1 := h 1 0 0 0
  have h2 := h 0 0 1 0
  simp at h1 h2
  have hc1 : c1 = 0 := by omega
  have hc2 : c2 = 0 := by omega
  exact And.intro hc1 hc2

/-! ## Section 3: (Z/2)^m pair-swap character orthogonality and projectors -/

def listXor : List Bool → List Bool → List Bool
  | [], [] => []
  | t1 :: ts1, t2 :: ts2 => (t1 ^^ t2) :: listXor ts1 ts2
  | _, _ => []

def chiList : List Bool → List Bool → Int
  | [], [] => 1
  | a :: as, t :: ts => (if t && !a then -1 else 1) * chiList as ts
  | _, _ => 0

theorem chiList_nil_nil : chiList [] [] = 1 := rfl

theorem chiBit_mul (a t1 t2 : Bool) :
    (if (t1 ^^ t2) && !a then (-1 : Int) else 1) =
    (if t1 && !a then (-1 : Int) else 1) * (if t2 && !a then (-1 : Int) else 1) := by
  by_cases ha : a
  · simp [ha]
  · by_cases ht1 : t1
    · by_cases ht2 : t2
      · simp [ha, ht1, ht2]
      · simp [ha, ht1, ht2]
    · by_cases ht2 : t2
      · simp [ha, ht1, ht2]
      · simp [ha, ht1, ht2]

theorem chiList_mul (A T1 T2 : List Bool) (h1 : A.length = T1.length) (h2 : A.length = T2.length) :
    chiList A (listXor T1 T2) = chiList A T1 * chiList A T2 := by
  induction A generalizing T1 T2 with
  | nil =>
    cases T1 with
    | nil =>
      cases T2 with
      | nil => simp [chiList, listXor]
      | cons t2 ts2 => simp at h2
    | cons t1 ts1 => simp at h1
  | cons a as ih =>
    cases T1 with
    | nil => simp at h1
    | cons t1 ts1 =>
      cases T2 with
      | nil => simp at h2
      | cons t2 ts2 =>
        have hlen1 : as.length = ts1.length := by
          simp at h1; omega
        have hlen2 : as.length = ts2.length := by
          simp at h2; omega
        rw [listXor, chiList, chiList, chiList]
        rw [ih ts1 ts2 hlen1 hlen2]
        rw [chiBit_mul a t1 t2]
        grind

def groupSumList (m : Nat) (f : List Bool → Int) : Int :=
  match m with
  | 0 => f []
  | m + 1 => groupSumList m (fun tail => f (false :: tail)) +
             groupSumList m (fun tail => f (true :: tail))

theorem groupSumList_zero (f : List Bool → Int) : groupSumList 0 f = f [] := rfl

theorem groupSumList_succ (m : Nat) (f : List Bool → Int) :
    groupSumList (m + 1) f = groupSumList m (fun tail => f (false :: tail)) +
                         groupSumList m (fun tail => f (true :: tail)) := rfl

theorem groupSumList_const_mul (m : Nat) (c : Int) (f : List Bool → Int) :
    groupSumList m (fun T => c * f T) = c * groupSumList m f := by
  induction m generalizing f with
  | zero => simp [groupSumList]
  | succ m ih =>
    rw [groupSumList_succ, groupSumList_succ]
    rw [ih (fun tail => f (false :: tail)), ih (fun tail => f (true :: tail))]
    grind

theorem chiList_false (a : Bool) (as tail : List Bool) :
    chiList (a :: as) (false :: tail) = chiList as tail := by
  simp [chiList]

theorem chiList_true (a : Bool) (as tail : List Bool) :
    chiList (a :: as) (true :: tail) = (if a then 1 else -1) * chiList as tail := by
  simp [chiList]
  by_cases ha : a <;> simp [ha]

theorem chiList_orthogonality (m : Nat) (A B : List Bool) (hA : A.length = m) (hB : B.length = m) :
    groupSumList m (fun T => chiList A T * chiList B T) =
    if A = B then (2 ^ m : Int) else 0 := by
  induction m generalizing A B with
  | zero =>
    have hA0 : A = [] := by
      cases A with
      | nil => rfl
      | cons h t => simp at hA
    have hB0 : B = [] := by
      cases B with
      | nil => rfl
      | cons h t => simp at hB
    subst hA0; subst hB0
    simp [groupSumList, chiList]
  | succ m ih =>
    cases A with
    | nil => simp at hA
    | cons a as =>
      cases B with
      | nil => simp at hB
      | cons b bs =>
        have hlen_as : as.length = m := by simp at hA; omega
        have hlen_bs : bs.length = m := by simp at hB; omega
        rw [groupSumList_succ]
        have hfalse : groupSumList m (fun tail => chiList (a :: as) (false :: tail) *
            chiList (b :: bs) (false :: tail)) =
            groupSumList m (fun tail => chiList as tail * chiList bs tail) := by
          refine congrArg (groupSumList m) (funext fun tail => ?_)
          simp [chiList_false]
        have htrue : groupSumList m (fun tail => chiList (a :: as) (true :: tail) *
            chiList (b :: bs) (true :: tail)) =
            ((if a then 1 else -1) * (if b then 1 else -1)) *
            groupSumList m (fun tail => chiList as tail * chiList bs tail) := by
          calc
            groupSumList m (fun tail => chiList (a :: as) (true :: tail) * chiList (b :: bs) (true :: tail))
                = groupSumList m (fun tail => ((if a then 1 else -1) * chiList as tail) *
                    ((if b then 1 else -1) * chiList bs tail)) := by
              refine congrArg (groupSumList m) (funext fun tail => ?_)
              simp [chiList_true]
            _ = groupSumList m (fun tail => ((if a then 1 else -1) * (if b then 1 else -1)) *
                    (chiList as tail * chiList bs tail)) := by
              refine congrArg (groupSumList m) (funext fun tail => ?_)
              grind
            _ = ((if a then 1 else -1) * (if b then 1 else -1)) *
                groupSumList m (fun tail => chiList as tail * chiList bs tail) := by
              rw [groupSumList_const_mul]
        rw [hfalse, htrue]
        rw [ih as bs hlen_as hlen_bs]
        by_cases hab : a = b
        · subst hab
          by_cases hEQ : as = bs
          · subst hEQ
            have hsq : (if a then (1 : Int) else -1) * (if a then (1 : Int) else -1) = 1 := by
              by_cases ha : a <;> simp [ha]
            simp [hsq]
            rw [Int.pow_succ]
            grind
          · have hsq : (if a then (1 : Int) else -1) * (if a then (1 : Int) else -1) = 1 := by
              by_cases ha : a <;> simp [ha]
            simp [hsq, hEQ]
        · have hNE : a :: as ≠ b :: bs := by
            simp [hab]
          simp [hNE]
          by_cases hEQ : as = bs
          · subst hEQ
            have hfactor : (if a then (1 : Int) else -1) * (if b then (1 : Int) else -1) = -1 := by
              by_cases ha : a
              · by_cases hb : b
                · exfalso; exact hab (by simp [ha, hb])
                · simp [ha, hb]
              · by_cases hb : b
                · simp [ha, hb]
                · exfalso; exact hab (by simp [ha, hb])
            simp [hfactor]
            grind
          · simp [hEQ]

theorem chiList_sum_over_T (m : Nat) (A : List Bool) (hA : A.length = m) :
    groupSumList m (fun T => chiList A T) = if A = List.replicate m true then (2 ^ m : Int) else 0 := by
  induction m generalizing A with
  | zero =>
    have hA0 : A = [] := by
      cases A with
      | nil => rfl
      | cons h t => simp at hA
    subst hA0; simp [groupSumList, chiList, List.replicate]
  | succ m ih =>
    cases A with
    | nil => simp at hA
    | cons a as =>
      have hlen_as : as.length = m := by simp at hA; omega
      rw [groupSumList_succ]
      have hfalse : groupSumList m (fun tail => chiList (a :: as) (false :: tail)) =
          groupSumList m (fun tail => chiList as tail) := by
        refine congrArg (groupSumList m) (funext fun tail => ?_)
        simp [chiList_false]
      have htrue : groupSumList m (fun tail => chiList (a :: as) (true :: tail)) =
          (if a then 1 else -1) * groupSumList m (fun tail => chiList as tail) := by
        calc
          groupSumList m (fun tail => chiList (a :: as) (true :: tail))
              = groupSumList m (fun tail => (if a then 1 else -1) * chiList as tail) := by
            refine congrArg (groupSumList m) (funext fun tail => ?_)
            simp [chiList_true]
          _ = (if a then 1 else -1) * groupSumList m (fun tail => chiList as tail) := by
            rw [groupSumList_const_mul]
      rw [hfalse, htrue]
      rw [ih as hlen_as]
      by_cases ha : a
      · -- a = true
        simp [ha]
        by_cases hEQ : as = List.replicate m true
        · subst hEQ
          simp [List.replicate]
          rw [Int.pow_succ]
          grind
        · have hrep : ¬ (true :: as = List.replicate (m + 1) true) := by
            simp [List.replicate, hEQ]
          simp [hrep, hEQ]
      · -- a = false
        simp [ha]
        have hrep : ¬ (false :: as = List.replicate (m + 1) true) := by
          simp [List.replicate]
        simp [hrep]
        by_cases hEQ : as = List.replicate m true
        · subst hEQ
          simp
          grind
        · simp [hEQ]

/-! ## Section 4: Cleared-denominator residue-cancellation identities -/

theorem residue_n2 (a b : Int) : (b - a) + (a - b) = 0 := by
  grind

/-- Degree-lowering for n=3, k=1: a*(b-c) + b*(c-a) + c*(a-b) = 0. -/
theorem residue_n3 (a b c : Int) :
    a * (b - c) + b * (c - a) + c * (a - b) = 0 := by
  grind

/-- Degree-lowering for n=3, k=0 (constant): k*(b-c) + k*(c-a) + k*(a-b) = 0. -/
theorem residue_degree_lowering_const (a b c k : Int) :
    k * (b - c) + k * (c - a) + k * (a - b) = 0 := by
  grind

/-- Degree-lowering for n=3, k=1 (linear): same as residue_n3. -/
theorem residue_degree_lowering_linear (a b c : Int) :
    a * (b - c) + b * (c - a) + c * (a - b) = 0 := by
  grind

/-- Vandermonde cleared form for n=3, k=0: (c-b) + (a-c) + (b-a) = 0. -/
theorem residue_n3_vandermonde (a b c : Int) :
    (c - b) + (a - c) + (b - a) = 0 := by
  grind

/-- Degree-lowering for n=4, k=1: cleared-denominator Vandermonde sum vanishes. -/
theorem residue_n4_linear (a b c d : Int) :
    a * (b - c) * (d - b) * (d - c) + b * (c - a) * (d - a) * (d - c) +
    c * (a - b) * (d - a) * (d - b) + d * (b - a) * (c - a) * (c - b) = 0 := by
  grind

end TenslotBookproofRiordan
