import AbelianWalsh.Walsh
import AbelianWalsh.Transport

/-
Numbering the vectors of `V k` by `0, ..., 2^k - 1`, and moving sums between the two indexings.
-/

namespace AbelianWalsh

/-- The vector with number `i`, inverse to `toNat` below `2^k`. -/
def vec : (k : Nat) → Nat → V k
  | 0, _ => ()
  | k + 1, i => cons (decide (i % 2 = 1)) (vec k (i / 2))

theorem toNat_lt {k : Nat} (x : V k) : toNat x < 2 ^ k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih =>
    have h1 := ih (tail x)
    have h2 := Bool.toNat_le (head x)
    show (head x).toNat + 2 * toNat (tail x) < 2 ^ (k + 1)
    rw [Nat.pow_succ]; omega

theorem vec_toNat {k : Nat} (x : V k) : vec k (toNat x) = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : toNat x = (head x).toNat + 2 * toNat (tail x) := rfl
    have h2 := Bool.toNat_le (head x)
    have h3 : toNat x / 2 = toNat (tail x) := by omega
    have h4 : decide (toNat x % 2 = 1) = head x := by
      cases h : head x
      · rw [h] at e
        exact decide_eq_false (by rw [e]; show ¬(0 + 2 * toNat (tail x)) % 2 = 1; omega)
      · rw [h] at e
        exact decide_eq_true (by rw [e]; show (1 + 2 * toNat (tail x)) % 2 = 1; omega)
    show cons (decide (toNat x % 2 = 1)) (vec k (toNat x / 2)) = x
    rw [h3, h4, ih]; rfl

theorem toNat_vec {k i : Nat} (hi : i < 2 ^ k) : toNat (vec k i) = i := by
  induction k generalizing i with
  | zero => rw [Nat.pow_zero] at hi; show 0 = i; omega
  | succ k ih =>
    rw [Nat.pow_succ] at hi
    show (decide (i % 2 = 1)).toNat + 2 * toNat (vec k (i / 2)) = i
    rw [ih (by omega)]
    by_cases h : i % 2 = 1
    · rw [decide_eq_true h]; show 1 + 2 * (i / 2) = i; omega
    · rw [decide_eq_false h]; show 0 + 2 * (i / 2) = i; omega

theorem toNat_inj {k : Nat} {x y : V k} (h : toNat x = toNat y) : x = y := by
  rw [← vec_toNat x, h, vec_toNat]

theorem sumN_vec (k : Nat) (f : V k → Int) : sumN (2 ^ k) (fun i => f (vec k i)) = isum f := by
  induction k with
  | zero => show (0 : Int) + f () = f (); exact Int.zero_add _
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm, sumN_even_odd, sumN_add, isum_succ,
      ← ih (fun x => f (cons false x)), ← ih (fun x => f (cons true x))]
    congr 1
    · refine sumN_congr (fun i _ => ?_)
      show f (cons (decide (2 * i % 2 = 1)) (vec k (2 * i / 2))) = _
      rw [decide_eq_false (by omega), show 2 * i / 2 = i by omega]
    · refine sumN_congr (fun i _ => ?_)
      show f (cons (decide ((2 * i + 1) % 2 = 1)) (vec k ((2 * i + 1) / 2))) = _
      rw [decide_eq_true (by omega), show (2 * i + 1) / 2 = i by omega]

theorem sumN_isum {k : Nat} (n : Nat) (f : Nat → V k → Int) :
    sumN n (fun j => isum (fun x => f j x)) = isum (fun x => sumN n (fun j => f j x)) := by
  induction n with
  | zero => exact (isum_zero k).symm
  | succ n ih => simp only [sumN_succ, ih, isum_add]

end AbelianWalsh
