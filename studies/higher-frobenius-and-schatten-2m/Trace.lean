import Init

/-! Finite sums and the two-factor trace inequality, adapted from the curvature study (#231). -/

namespace Cycle

def sum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_zero (f : Nat → Int) : sum 0 f = 0 := rfl

theorem sum_succ (n : Nat) (f : Nat → Int) : sum (n + 1) f = sum n f + f n := rfl

theorem sum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sum_const_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum, ih]

theorem sum_const (n : Nat) (c : Int) : sum n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sum_add (n : Nat) (f g : Nat → Int) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih]
    omega

theorem sum_sub (n : Nat) (f g : Nat → Int) :
    sum n (fun i => f i - g i) = sum n f - sum n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih]
    omega

theorem sum_neg (n : Nat) (f : Nat → Int) :
    sum n (fun i => -f i) = -sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih]
    omega

theorem sum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sum n (fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih, Int.mul_add]

theorem sum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sum n (fun i => f i * c) = sum n f * c := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    simp only [sum, ih, Int.add_mul]

theorem sum_swap (m n : Nat) (f : Nat → Nat → Int) :
    sum m (fun i => sum n (fun j => f i j)) =
      sum n (fun j => sum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sum]
    exact (sum_const_zero n).symm
  | succ m ih =>
    simp only [sum, ih]
    rw [← sum_add]

theorem sum_le_sum {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sum n f ≤ sum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sum n f := by
  have := sum_le_sum h
  rwa [sum_const_zero] at this

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have h := Int.mul_nonneg hnx hnx
    grind

theorem sum_sq_nonneg (n : Nat) (f : Nat → Int) :
    0 ≤ sum n (fun i => f i * f i) :=
  sum_nonneg (fun i _ => sq_nonneg (f i))

abbrev Mat := Nat → Nat → Int

def matMul (k : Nat) (A B : Mat) : Mat :=
  fun i j => sum k (fun t => A i t * B t j)

def matTrans (A : Mat) : Mat :=
  fun i j => A j i

def matTrace (n : Nat) (A : Mat) : Int :=
  sum n (fun i => A i i)

def frobInner (m n : Nat) (A B : Mat) : Int :=
  sum m (fun i => sum n (fun j => A i j * B i j))

def frobNormSq (m n : Nat) (A : Mat) : Int :=
  frobInner m n A A

theorem frobNormSq_nonneg (m n : Nat) (A : Mat) : 0 ≤ frobNormSq m n A :=
  sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg (A i j)))

theorem lagrange (m n : Nat) (A B : Mat) :
      sum m (fun i => sum n (fun j =>
        sum m (fun u => sum n (fun v =>
          (A i j * B u v - A u v * B i j) * (A i j * B u v - A u v * B i j))))) =
      2 * (frobNormSq m n A * frobNormSq m n B - frobInner m n A B * frobInner m n A B) := by
    have hpt : ∀ i j u v,
        (A i j * B u v - A u v * B i j) * (A i j * B u v - A u v * B i j) =
          (A i j * A i j) * (B u v * B u v) + (B i j * B i j) * (A u v * A u v) -
          2 * ((A i j * B i j) * (A u v * B u v)) := fun i j u v => by grind
    have hs : sum m (fun i => sum n (fun j =>
        sum m (fun u => sum n (fun v =>
          (A i j * B u v - A u v * B i j) * (A i j * B u v - A u v * B i j))))) =
        sum m (fun i => sum n (fun j =>
          sum m (fun u => sum n (fun v =>
            (A i j * A i j) * (B u v * B u v) + (B i j * B i j) * (A u v * A u v) -
            2 * ((A i j * B i j) * (A u v * B u v)))))) :=
      sum_congr (fun i _ => sum_congr (fun j _ =>
        sum_congr (fun u _ => sum_congr (fun v _ => hpt i j u v))))
    rw [hs]
    have hfact : ∀ (P Q : Mat),
        sum m (fun i => sum n (fun j => sum m (fun u => sum n (fun v => P i j * Q u v)))) =
          (sum m (fun i => sum n (fun j => P i j))) *
          (sum m (fun u => sum n (fun v => Q u v))) := by
      intro P Q
      have h1 : ∀ i j, sum m (fun u => sum n (fun v => P i j * Q u v)) =
          P i j * sum m (fun u => sum n (fun v => Q u v)) := by
        intro i j
        rw [← sum_mul_left]
        apply sum_congr; intro u _
        rw [← sum_mul_left]
      simp only [h1, sum_mul_right]
    have hsplit : sum m (fun i => sum n (fun j =>
        sum m (fun u => sum n (fun v =>
          (A i j * A i j) * (B u v * B u v) + (B i j * B i j) * (A u v * A u v) -
          2 * ((A i j * B i j) * (A u v * B u v)))))) =
        sum m (fun i => sum n (fun j => sum m (fun u => sum n (fun v => (A i j * A i j) * (B u v * B u v))))) +
        sum m (fun i => sum n (fun j => sum m (fun u => sum n (fun v => (B i j * B i j) * (A u v * A u v))))) -
        2 * sum m (fun i => sum n (fun j => sum m (fun u => sum n (fun v => (A i j * B i j) * (A u v * B u v))))) := by
      have hA : ∀ i j u,
          sum n (fun v => (A i j * A i j) * (B u v * B u v) + (B i j * B i j) * (A u v * A u v) -
            2 * ((A i j * B i j) * (A u v * B u v))) =
          sum n (fun v => (A i j * A i j) * (B u v * B u v)) +
          sum n (fun v => (B i j * B i j) * (A u v * A u v)) -
          2 * sum n (fun v => (A i j * B i j) * (A u v * B u v)) := by
        intro i j u; rw [sum_sub, sum_add, sum_mul_left n 2]
      simp only [hA, sum_sub, sum_add, sum_mul_left]
    rw [hsplit, hfact, hfact, hfact]
    simp only [frobNormSq, frobInner]
    grind

theorem frob_cauchy_schwarz (m n : Nat) (A B : Mat) :
    frobInner m n A B * frobInner m n A B ≤ frobNormSq m n A * frobNormSq m n B := by
  have hnn : 0 ≤ sum m (fun i => sum n (fun j =>
      sum m (fun u => sum n (fun v =>
        (A i j * B u v - A u v * B i j) * (A i j * B u v - A u v * B i j))))) :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
      sum_nonneg (fun u _ => sum_nonneg (fun v _ => sq_nonneg _))))
  rw [lagrange] at hnn
  omega

theorem trace_mul_eq_frobInner_trans (m n : Nat) (A B : Mat) :
    matTrace m (matMul n A B) = frobInner m n A (matTrans B) := by
  simp only [matTrace, matMul, frobInner, matTrans]

theorem trace_mul_comm (m n : Nat) (A B : Mat) :
    matTrace m (matMul n A B) = matTrace n (matMul m B A) := by
  simp only [matTrace, matMul]
  rw [sum_swap m n]
  apply sum_congr; intro j _
  apply sum_congr; intro i _
  exact Int.mul_comm (A i j) (B j i)

theorem frobInner_trans (m n : Nat) (A B : Mat) :
    frobInner m n A B = frobInner n m (matTrans A) (matTrans B) := by
  simp only [frobInner, matTrans]
  exact sum_swap m n _

end Cycle
