/-
Copyright 2026 The math0 Authors. Licensed under the Apache License, Version 2.0.
-/
import Init

namespace DazePiWall

/-- Pascal's recurrence, including the convention that entries outside a row vanish. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[simp] theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

private theorem choose_eq_zero_of_lt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose, ih k (by omega), ih (k + 1) (by omega), Nat.add_zero]

/-- Fibonacci numbers with F₀ = 0 and F₁ = 1. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | m + 2 => fib (m + 1) + fib m

private def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  ((List.range n).map f).sum

private theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f n := by
  simp [sumRange, List.range_succ, List.sum_append]

private theorem sumRange_shift (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  simp [sumRange, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.succ_eq_add_one]

private theorem sumRange_congr (n : Nat) (f g : Nat → Nat)
    (h : ∀ k < n, f k = g k) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, h n (by omega), ih (fun k hk => h k (by omega))]

private theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange_succ, ih]
    omega

private theorem sumRange_cutoff (n b : Nat) (f : Nat → Nat)
    (hb : b ≤ n) (h : ∀ k, b ≤ k → f k = 0) :
    sumRange n f = sumRange b f := by
  induction n with
  | zero => have : b = 0 := by omega
            subst b
            rfl
  | succ n ih =>
    by_cases e : b = n + 1
    · rw [e]
    · rw [sumRange_succ, h n (by omega), Nat.add_zero, ih (by omega)]

private def diagonalTerm (m k : Nat) : Nat := choose (m - k) k

private theorem diagonalTerm_zero (m k : Nat) (h : m / 2 < k) :
    diagonalTerm m k = 0 := choose_eq_zero_of_lt _ _ (by omega)

private theorem diagonalTerm_step (m k : Nat) :
    diagonalTerm (m + 2) (k + 1) =
      diagonalTerm m k + diagonalTerm (m + 1) (k + 1) := by
  by_cases hk : k ≤ m
  · unfold diagonalTerm
    rw [show m + 2 - (k + 1) = m - k + 1 by omega,
      show m + 1 - (k + 1) = m - k by omega]
    rfl
  · rw [diagonalTerm_zero _ _ (by omega), diagonalTerm_zero m k (by omega),
      diagonalTerm_zero (m + 1) (k + 1) (by omega)]

private def extendedDiagonal (m : Nat) : Nat :=
  sumRange (m + 1) (diagonalTerm m)

private theorem extendedDiagonal_step (m : Nat) :
    extendedDiagonal (m + 2) = extendedDiagonal (m + 1) + extendedDiagonal m := by
  unfold extendedDiagonal
  rw [sumRange_shift (m + 2) (diagonalTerm (m + 2))]
  have hshift := sumRange_shift (m + 1) (diagonalTerm (m + 1))
  have h := sumRange_congr (m + 2)
    (fun k => diagonalTerm (m + 2) (k + 1))
    (fun k => diagonalTerm m k + diagonalTerm (m + 1) (k + 1))
    (fun k _ => diagonalTerm_step m k)
  rw [h, sumRange_add, sumRange_succ (m + 1) (diagonalTerm m),
    sumRange_succ (m + 1) (fun k => diagonalTerm (m + 1) (k + 1)),
    diagonalTerm_zero m (m + 1) (by omega),
    diagonalTerm_zero (m + 1) (m + 2) (by omega)]
  have hz : ∀ i, diagonalTerm i 0 = 1 := by intro i; simp [diagonalTerm]
  rw [hz] at hshift ⊢
  omega

private theorem extendedDiagonal_eq_fib : ∀ m, extendedDiagonal m = fib (m + 1)
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [extendedDiagonal_step, extendedDiagonal_eq_fib (m + 1), extendedDiagonal_eq_fib m]
    rfl

/-- The shallow Pascal diagonal, with exactly the index range 0 ≤ k ≤ ⌊m/2⌋. -/
theorem shallowDiagonal_eq_fib (m : Nat) :
    ((List.range (m / 2 + 1)).map (fun k => choose (m - k) k)).sum = fib (m + 1) := by
  change sumRange (m / 2 + 1) (diagonalTerm m) = _
  rw [← sumRange_cutoff (m + 1) (m / 2 + 1) (diagonalTerm m) (by omega)
    (fun k hk => diagonalTerm_zero m k (by omega))]
  exact extendedDiagonal_eq_fib m

private def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

private theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem choose_diag (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, choose_eq_zero_of_lt n (n+1) (by omega)]

private theorem choose_factorial (n k : Nat) (hk : k ≤ n) :
    choose n k * (factorial k * factorial (n - k)) = factorial n := by
  induction n generalizing k with
  | zero => have : k = 0 := by omega
            subst k
            rfl
  | succ n ih =>
    cases k with
    | zero => simp [factorial]
    | succ k =>
      by_cases heq : k = n
      · subst k
        rw [choose_diag]
        simp [factorial]
      · have hkn : k < n := by omega
        have h₀ := ih k (by omega)
        have h₁ := ih (k+1) (by omega)
        have hs : n - k = (n - (k+1)) + 1 := by omega
        rw [hs, factorial] at h₀
        rw [factorial] at h₁
        rw [choose, factorial, show n + 1 - (k + 1) = n - k by omega, hs, factorial, factorial]
        -- The Pascal terms carry respectively k+1 and n-k copies of n!.
        have hf : k + 1 + (n - (k + 1) + 1) = n + 1 := by omega
        calc
          _ = (k + 1) * (choose n k * (factorial k *
                 ((n - (k + 1) + 1) * factorial (n - (k + 1))))) +
               (n - (k + 1) + 1) * (choose n (k + 1) *
                 (((k + 1) * factorial k) * factorial (n - (k + 1)))) := by
                    rw [Nat.add_mul]
                    ac_rfl
          _ = factorial (n+1) := by
            rw [h₀, h₁, ← Nat.add_mul, hf, factorial]

/-- Central binomial coefficients are positive, so their reciprocals are defined. -/
theorem centralChoose_pos (m : Nat) : 0 < choose (2*m) m := by
  have h := choose_factorial (2*m) m (by omega)
  by_cases he : choose (2*m) m = 0
  · rw [he, Nat.zero_mul] at h
    exact False.elim (Nat.ne_of_gt (factorial_pos (2*m)) h.symm)
  · omega

/-- Adjacent central binomials, with the denominator cleared. -/
theorem centralChoose_step (m : Nat) :
    (m + 1) * choose (2*(m+1)) (m+1) = (4*m + 2) * choose (2*m) m := by
  have h₀ := choose_factorial (2*m) m (by omega)
  have h₁ := choose_factorial (2*(m+1)) (m+1) (by omega)
  rw [show 2*m - m = m by omega] at h₀
  rw [show 2*(m+1) - (m+1) = m+1 by omega,
    show 2*(m+1) = 2*m+1+1 by omega] at h₁
  rw [factorial, factorial, factorial] at h₁
  have hp : 0 < (m + 1) * (factorial m * factorial m) := Nat.mul_pos (Nat.succ_pos m)
    (Nat.mul_pos (factorial_pos m) (factorial_pos m))
  apply Nat.eq_of_mul_eq_mul_right hp
  calc
    _ = choose (2*m+1+1) (m+1) * (((m+1)*factorial m)*((m+1)*factorial m)) := by
      rw [show 2*(m+1) = 2*m+1+1 by omega]
      ac_rfl
    _ = (2*m+1+1) * ((2*m+1) * factorial (2*m)) := h₁
    _ = ((4*m+2)*choose (2*m) m) * ((m+1)*(factorial m*factorial m)) := by
      rw [← h₀, show 2*m+1+1 = 2*(m+1) by omega,
        show 4*m+2 = 2*(2*m+1) by omega]
      ac_rfl

end DazePiWall
