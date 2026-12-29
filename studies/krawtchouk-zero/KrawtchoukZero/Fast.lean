import KrawtchoukZero.Pascal
/-!
# Fast exact evaluation

`row A B` is the coefficient list of `(1 - x)^A (1 + x)^B`, built by repeated
multiplication by `1 ± x`. `coeff_eq_entry` proves `coeff A B k = entry (row A B) k` for
every `k`, so concrete values of `coeff` can be checked by the kernel in linear
passes instead of evaluating the convolution sum.
-/

namespace KrawtchoukZero

/-- Entry `k` of a list, `0` past the end. -/
def entry : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => entry xs k

/-- Multiply by `1 + s x`, with `p` the previous entry. -/
def mulAux (s p : Int) : List Int → List Int
  | [] => [s * p]
  | x :: xs => (x + s * p) :: mulAux s x xs

/-- Coefficients of `(1 + x)^B`. -/
def row0 : Nat → List Int
  | 0 => [1]
  | B + 1 => mulAux 1 0 (row0 B)

/-- Coefficients of `(1 - x)^A (1 + x)^B`. -/
def row (A B : Nat) : List Int :=
  match A with
  | 0 => row0 B
  | A + 1 => mulAux (-1) 0 (row A B)

theorem entry_mulAux_zero (s p : Int) (l : List Int) : entry (mulAux s p l) 0 = entry l 0 + s * p := by
  cases l with
  | nil => show s * p = 0 + s * p; rw [Int.zero_add]
  | cons x xs => rfl

theorem entry_mulAux_succ (s : Int) (l : List Int) :
    ∀ (p : Int) (k : Nat), entry (mulAux s p l) (k + 1) = entry l (k + 1) + s * entry l k := by
  induction l with
  | nil => intro p k; show (0 : Int) = 0 + s * 0; rw [Int.mul_zero, Int.zero_add]
  | cons x xs ih =>
    intro p k
    cases k with
    | zero => show entry (mulAux s x xs) 0 = entry xs 0 + s * x; exact entry_mulAux_zero s x xs
    | succ k => show entry (mulAux s x xs) (k + 1) = entry xs (k + 1) + s * entry xs k; exact ih x k

theorem entry_row_zero (A B : Nat) : entry (row A B) 0 = 1 := by
  induction A with
  | zero =>
    induction B with
    | zero => rfl
    | succ B ih => show entry (mulAux 1 0 (row0 B)) 0 = 1; rw [entry_mulAux_zero]; exact (congrArg (· + 1 * 0) ih).trans rfl
  | succ A ih => show entry (mulAux (-1) 0 (row A B)) 0 = 1; rw [entry_mulAux_zero, ih]; rfl

/-- The fast evaluator computes `coeff`. -/
theorem coeff_eq_entry (A B k : Nat) : coeff A B k = entry (row A B) k := by
  induction A generalizing k with
  | zero =>
    induction B generalizing k with
    | zero =>
      cases k with
      | zero => rfl
      | succ k => rw [coeff_zero_zero_succ]; cases k <;> rfl
    | succ B ih =>
      cases k with
      | zero => rw [coeff_zero, entry_row_zero]
      | succ k =>
        show _ = entry (mulAux 1 0 (row0 B)) (k + 1)
        rw [entry_mulAux_succ, coeff_succ_right, ih, ih, Int.one_mul]; rfl
  | succ A ih =>
    cases k with
    | zero => rw [coeff_zero, entry_row_zero]
    | succ k =>
      show _ = entry (mulAux (-1) 0 (row A B)) (k + 1)
      rw [entry_mulAux_succ, coeff_succ_left, ih, ih, Int.neg_one_mul, Int.sub_eq_add_neg]

end KrawtchoukZero
