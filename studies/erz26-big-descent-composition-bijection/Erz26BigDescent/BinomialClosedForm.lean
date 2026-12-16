import Erz26BigDescent.Recurrence
namespace Erz26

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n (k+1) + choose n k

-- Store the upper argument plus one to allow negative upper indices.
def slot : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, k => choose n k

-- A single sum along m+j=h, starting at (0,h).
def diagonal (f : Nat → Nat → Nat) : Nat → Nat
  | 0 => f 0 0
  | h+1 => f 0 (h+1) + diagonal (fun m => f (m+1)) h

def dropN : Nat → Nat → Nat
  | n, 0 => n
  | n, j+1 => dropN n j |>.pred

theorem drop_step (n j : Nat) : dropN n (j+1) = dropN (n-1) j := by
  induction j with
  | zero => cases n <;> rfl
  | succ j ih => exact congrArg Nat.pred ih

def series (r N h k : Nat) :=
  diagonal (fun m j => choose (r+m) j * slot (dropN N m) k) h

theorem head_term (r N h k : Nat) :
    series r N (h+1) k = choose r (h+1) * slot N k + series (r+1) (N-1) h k := by
  unfold series
  rw [diagonal]
  have eqn (f g : Nat → Nat → Nat) (e : ∀ m j, f m j = g m j) (i : Nat) :
      diagonal f i = diagonal g i := by
    induction i generalizing f g with
    | zero => exact e 0 0
    | succ i ih =>
      rw [diagonal, diagonal.eq_2 g, e]
      exact congrArg (_ + ·) (ih _ _ (fun m => e (m+1)))
  apply congrArg (choose r (h+1) * slot N k + ·)
  apply eqn
  intro m j
  rw [Nat.succ_add, drop_step]
  rfl

theorem empty_series (r h k : Nat) : series r 0 h k = 0 := by
  induction h generalizing r with
  | zero => rfl
  | succ h ih =>
    rw [head_term, slot, Nat.mul_zero, Nat.zero_add]
    exact ih _

theorem first_shift (N h k : Nat) :
    series 0 N (h+1) k = series 1 (N-1) h k := by
  rw [head_term, choose, Nat.zero_mul, Nat.zero_add]

theorem pascal_top (r N h k : Nat) :
    series (r+1) N (h+1) k = series r N (h+1) k + series r N h k := by
  induction h generalizing r N with
  | zero =>
    rw [head_term, head_term r, choose.eq_3, dist]
    change _ + _ + (1 * slot (N-1) k) = _ + (1 * slot (N-1) k) + choose r 0 * slot N k
    rw [Nat.add_assoc, Nat.add_comm (choose r 0 * _), ← Nat.add_assoc]
  | succ h ih =>
    rw [head_term, head_term r N, head_term r N h, ih, choose.eq_3, dist,
        Nat.add_assoc, Nat.add_left_comm (choose r (h+1) * _), ← Nat.add_assoc]

theorem pascal_slot (r N h k : Nat) :
    series r (N+1) h (k+1) = series r N h (k+1) + series r N h k := by
  induction h generalizing r N with
  | zero =>
    cases N with
    | zero => rfl
    | succ N => unfold series; rw [diagonal, diagonal, diagonal, choose.eq_1]; exact Nat.mul_add 1 (choose N (k+1)) (choose N k)
  | succ h ih =>
    rw [head_term, head_term r N h (k+1), head_term r N h k]
    cases N with
    | zero => rw [empty_series, empty_series]; rfl
    | succ N =>
      rw [show N+1+1-1 = N+1 from rfl, show N+1-1 = N from rfl]
      rw [slot, slot, slot, choose.eq_3, Nat.mul_add, ih (r+1) N,
          Nat.add_assoc, Nat.add_left_comm (choose r (h+1) * choose N k), ← Nat.add_assoc]

def eSum (n k : Nat) := series 0 n k k
def dSum (n k : Nat) := series 1 (n-1) k k
def bSum (n k : Nat) := series 1 n (k+1) k

theorem sum_split (n k : Nat) : bSum n k = eSum n k + dSum n k := by
  unfold bSum eSum dSum
  rw [pascal_top 0, first_shift, Nat.add_comm]

theorem sum_E_step (i k : Nat) :
    eSum (i+2) (k+1) = eSum (i+1) (k+1) + dSum (i+1) k := by
  unfold eSum dSum
  rw [pascal_slot, first_shift (i+1) k k]

theorem sum_D_step (i k : Nat) :
    dSum (i+3) (k+1) = dSum (i+2) (k+1) + bSum (i+1) k :=
  pascal_slot 1 (i+1) (k+1) k

theorem small_series (r h k : Nat) : series r 1 h (k+1) = 0 := by
  cases h with
  | zero => rfl
  | succ h => rw [head_term, empty_series]; rfl

theorem closed_ED (i k : Nat) :
    E (i+1) k = eSum (i+1) k ∧ D (i+1) k = dSum (i+1) k ∧
    D (i+2) k = dSum (i+2) k := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ k => exact ⟨(small_series _ _ _).symm, (empty_series _ _ _).symm,
        (small_series _ _ _).symm⟩
  | succ i ih =>
    refine ⟨?_, (ih k).2.2, ?_⟩
    · rw [step_E, (ih k).1]
      cases k with
      | zero => cases i <;> rfl
      | succ k => rw [t, (ih k).2.1, sum_E_step]
    · rw [step_D, (ih k).2.2]
      cases k with
      | zero => cases i <;> rfl
      | succ k => rw [t, split_B, (ih k).1, (ih k).2.1, sum_D_step, sum_split]

theorem closed_B (i k : Nat) : B (i+1) k = bSum (i+1) k := by
  rw [split_B, (closed_ED i k).1, (closed_ED i k).2.1, sum_split]

-- Reading the same diagonal from the other end gives the j formula.
theorem diagonal_last (f : Nat → Nat → Nat) (h : Nat) :
    diagonal f (h+1) = diagonal (fun m j => f m (j+1)) h + f (h+1) 0 := by
  induction h generalizing f with
  | zero => rfl
  | succ h ih =>
    rw [diagonal, ih, diagonal.eq_2 (fun m j => f m (j+1)), ← Nat.add_assoc (f 0 _)]

theorem reverse_sum (f : Nat → Nat → Nat) (h : Nat) :
    diagonal f h = diagonal (fun j m => f m j) h := by
  induction h generalizing f with
  | zero => rfl
  | succ h ih =>
    rw [diagonal_last, diagonal.eq_2 (fun j m => f m j), ih, Nat.add_comm]

theorem closed_B_j (i k : Nat) :
    B (i+1) k = diagonal (fun j m => choose (1+m) j * slot (dropN (i+1) m) k) (k+1) :=
  (closed_B i k).trans (reverse_sum _ _)

theorem closed_E_j (i k : Nat) :
    E (i+1) k = diagonal (fun j m => choose (0+m) j * slot (dropN (i+1) m) k) k :=
  (closed_ED i k).1.trans (reverse_sum _ _)

-- Two initial zeroes keep Pascal's rule valid across the lower edge.
def u (n : Nat) : Nat → Nat
  | 0 | 1 => 0
  | i+2 => choose n i

theorem padded_pascal (n i : Nat) : u (n+1) (i+1) = u n i + u n (i+1) := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => cases n <;> rfl
    | succ i => exact Nat.add_comm _ _

theorem rectangle (a b c d e f g h : Nat)
    (ac : a*c ≤ e*g) (ad : a*d ≤ e*h) (bc : b*c ≤ f*g) (bd : b*d ≤ f*h) :
    (a+b)*(c+d) ≤ (e+f)*(g+h) := by
  rw [dist, dist e, Nat.mul_add, Nat.mul_add b, Nat.mul_add e, Nat.mul_add f]
  exact Nat.add_le_add (Nat.add_le_add ac ad) (Nat.add_le_add bc bd)

theorem minor (n i j : Nat) (h : i ≤ j) :
    u n i * u n (j+1) ≤ u n (i+1) * u n j := by
  induction n generalizing i j with
  | zero =>
    cases i with
    | zero => rw [u, Nat.zero_mul]; exact Nat.zero_le _
    | succ i =>
      cases i with
      | zero => rw [u, Nat.zero_mul]; exact Nat.zero_le _
      | succ i =>
        cases j with
        | zero => cases h
        | succ j =>
          cases j with
          | zero => cases Nat.le_of_succ_le_succ h
          | succ j => exact Nat.zero_le _
  | succ n ih =>
    cases i with
    | zero => rw [u, Nat.zero_mul]; exact Nat.zero_le _
    | succ i =>
      cases j with
      | zero => cases h
      | succ j =>
        have l := Nat.le_of_succ_le_succ h
        have strict : i = j ∨ i+1 ≤ j := by
          cases l with
          | refl => exact .inl rfl
          | step hh => exact .inr (Nat.succ_le_succ hh)
        cases strict with
        | inl e => cases e; rw [Nat.mul_comm]; exact Nat.le_refl _
        | inr ge =>
          rw [padded_pascal, padded_pascal n (j+1), padded_pascal n (i+1), padded_pascal n j]
          apply rectangle
          · exact ih i j l
          · exact ih i (j+1) (Nat.le_trans l (Nat.le_succ _))
          · exact ih (i+1) j ge
          · exact ih _ _ h

theorem L1_binom_row_LC (n k : Nat) :
    choose n k * choose n (k+2) ≤ choose n (k+1) * choose n (k+1) :=
  minor n (k+2) (k+3) (Nat.le_succ _)

-- Centre m+1 in the upper index and q+1 in the lower index.
-- The two neighbours change the arguments in opposite directions.
theorem L2_fib_diagonal_LC (m q : Nat) :
    choose m (q+2) * choose (m+2) q ≤
    choose (m+1) (q+1) * choose (m+1) (q+1) := by
  change u m (q+4) * u (m+2) (q+2) ≤ u (m+1) (q+3) * u (m+1) (q+3)
  rw [Nat.mul_comm, padded_pascal (m+1), padded_pascal m (q+2),
      padded_pascal m q, padded_pascal m (q+1), dist, dist, dist,
      dist (u m (q+2)) (u m (q+3)), Nat.mul_add, Nat.mul_add (u m (q+3))]
  have a := minor m q (q+3) (Nat.le_add_right _ _)
  have b := minor m (q+1) (q+3) (Nat.le_add_right (q+1) 2)
  have c := minor m (q+2) (q+3) (Nat.le_succ _)
  have d := minor m (q+1) (q+2) (Nat.le_succ _)
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans a d) b)
    (Nat.add_le_add (by rw [Nat.mul_comm (u m (q+3))]; exact b) c)
