import KrawtchoukZero.Basic
/-!
# Pascal recurrences for `coeff`

Multiplying by `1 + x` or `1 - x` gives
`coeff A (B+1) (k+1) = coeff A B (k+1) + coeff A B k` and
`coeff (A+1) B (k+1) = coeff A B (k+1) - coeff A B k`, proved here directly
from the convolution sum.
-/

namespace KrawtchoukZero

theorem coeff_zero (A B : Nat) : coeff A B 0 = 1 := by
  show sumTo 0 _ + (-1 : Int) ^ 0 * (choose A 0 : Int) * (choose B (0 - 0) : Int) = 1
  rw [choose_zero_right, Nat.sub_self, choose_zero_right]
  rfl

theorem coeff_zero_zero_succ (k : Nat) : coeff 0 0 (k + 1) = 0 := by
  apply sumTo_zero_fun
  intro j hj
  cases j with
  | zero => rw [Nat.sub_zero, choose_zero_succ]; rfl
  | succ j => rw [choose_zero_succ, Int.natCast_zero, Int.mul_zero, Int.zero_mul]

theorem coeff_succ_right (A B k : Nat) :
    coeff A (B + 1) (k + 1) = coeff A B (k + 1) + coeff A B k := by
  unfold coeff
  -- split the last term of the left sum
  rw [sumTo_succ (k + 1)]
  rw [sumTo_succ (k + 1) (fun j => (-1 : Int) ^ j * (choose A j : Int) * (choose B (k + 1 - j) : Int))]
  have hlast : (-1 : Int) ^ (k + 1) * (choose A (k + 1) : Int) * (choose (B + 1) (k + 1 - (k + 1)) : Int)
      = (-1 : Int) ^ (k + 1) * (choose A (k + 1) : Int) * (choose B (k + 1 - (k + 1)) : Int) := by
    rw [Nat.sub_self, choose_zero_right, choose_zero_right]
  rw [hlast]
  have hbody : sumTo (k + 1) (fun j => (-1 : Int) ^ j * (choose A j : Int) * (choose (B + 1) (k + 1 - j) : Int))
      = sumTo (k + 1) (fun j => (-1 : Int) ^ j * (choose A j : Int) * (choose B (k + 1 - j) : Int))
        + sumTo (k + 1) (fun j => (-1 : Int) ^ j * (choose A j : Int) * (choose B (k - j) : Int)) := by
    rw [← sumTo_add]
    apply sumTo_congr
    intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ hj
    rw [Nat.succ_sub hjk, choose_succ_succ, Int.natCast_add, Int.mul_add, Int.add_comm]
  rw [hbody, Int.add_right_comm]

theorem coeff_succ_left (A B k : Nat) :
    coeff (A + 1) B (k + 1) = coeff A B (k + 1) - coeff A B k := by
  unfold coeff
  rw [sumTo_succ_shift (k + 1), sumTo_succ_shift (k + 1)
    (fun j => (-1 : Int) ^ j * (choose A j : Int) * (choose B (k + 1 - j) : Int))]
  have h0 : (-1 : Int) ^ 0 * (choose (A + 1) 0 : Int) * (choose B (k + 1 - 0) : Int)
      = (-1 : Int) ^ 0 * (choose A 0 : Int) * (choose B (k + 1 - 0) : Int) := by
    rw [choose_zero_right, choose_zero_right]
  rw [h0]
  have hbody : sumTo (k + 1) (fun i => (-1 : Int) ^ (i + 1) * (choose (A + 1) (i + 1) : Int) * (choose B (k + 1 - (i + 1)) : Int))
      = sumTo (k + 1) (fun i => (-1 : Int) ^ (i + 1) * (choose A (i + 1) : Int) * (choose B (k + 1 - (i + 1)) : Int))
        + -sumTo (k + 1) (fun j => (-1 : Int) ^ j * (choose A j : Int) * (choose B (k - j) : Int)) := by
    rw [← sumTo_neg, ← sumTo_add]
    apply sumTo_congr
    intro i _
    rw [choose_succ_succ, Int.natCast_add, Nat.add_sub_add_right, Int.pow_succ]
    rw [Int.mul_neg_one, Int.mul_add, Int.add_mul, Int.add_comm]
    simp only [Int.neg_mul]
  rw [hbody, Int.sub_eq_add_neg, Int.add_assoc]

end KrawtchoukZero
