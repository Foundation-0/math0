/-!
# The coefficient `coeff A B k`

`coeff A B k` is the coefficient of `x^k` in `(1 - x)^A (1 + x)^B`, written exactly
as the signed binomial convolution used in the formal statement of the conjecture.
`choose` has the same defining equations as Mathlib's `Nat.choose`.
-/

namespace KrawtchoukZero

/-- Binomial coefficients by Pascal's rule (the defining equations of `Nat.choose`). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- `sumTo n f = f 0 + f 1 + ... + f (n - 1)`. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

/-- The signed binomial convolution
`∑_{j=0}^{k} (-1)^j C(A,j) C(B,k-j)`, the coefficient of `x^k` in `(1-x)^A (1+x)^B`. -/
def coeff (A B k : Nat) : Int :=
  sumTo (k + 1) fun j => (-1 : Int) ^ j * (choose A j : Int) * (choose B (k - j) : Int)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem sumTo_succ (n : Nat) (f : Nat → Int) : sumTo (n + 1) f = sumTo n f + f n := rfl

theorem sumTo_congr (n : Nat) (f g : Nat → Int) (h : ∀ j, j < n → f j = g j) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)),
      h n (Nat.lt_succ_self n)]

theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun j => f j + g j) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]
    rw [Int.add_assoc, Int.add_assoc, Int.add_left_comm (f n)]

theorem sumTo_neg (n : Nat) (f : Nat → Int) :
    sumTo n (fun j => -f j) = -sumTo n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo_succ, sumTo_succ, ih, Int.neg_add]

theorem sumTo_zero_fun (n : Nat) (f : Nat → Int) (h : ∀ j, j < n → f j = 0) :
    sumTo n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]
    rfl

/-- Peel off the first term. -/
theorem sumTo_succ_shift (n : Nat) (f : Nat → Int) :
    sumTo (n + 1) f = f 0 + sumTo n (fun i => f (i + 1)) := by
  induction n with
  | zero => show (0 : Int) + f 0 = f 0 + 0; rw [Int.zero_add, Int.add_zero]
  | succ n ih => rw [sumTo_succ, ih, sumTo_succ, Int.add_assoc]

end KrawtchoukZero
