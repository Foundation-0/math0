import Eim1Cert.Basic
/-!
# Certified digits of a base two logarithm

`log2 (a/b)` lies above `c/N` exactly when `2^c b^N < a^N`. The powers here are far too large
to write out. Repeated squaring with a fixed number of kept bits proves the comparison.
-/
namespace Eim1.Digits

/-- `c/N < log2 (a/b)`. -/
def LogAbove (a b c N : Nat) : Prop := 2 ^ c * b ^ N < a ^ N
/-- `log2 (a/b) < c/N`. -/
def LogBelow (a b c N : Nat) : Prop := a ^ N < 2 ^ c * b ^ N

/-- `n / 2^K * 2^e` is a lower bound for `(a/b)^m`. -/
def Lo (a b K m n e : Nat) : Prop := 2 ^ e * n * b ^ m ≤ a ^ m * 2 ^ K
/-- `n / 2^K * 2^e` is an upper bound for `(a/b)^m`. -/
def Hi (a b K m n e : Nat) : Prop := a ^ m * 2 ^ K ≤ 2 ^ e * n * b ^ m

theorem two_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)

theorem square (x y z : Nat) : x * y * z * (x * y * z) = x * x * (y * y) * (z * z) := by
  lin_int [] [x, y, z] []

theorem pow_two_mul (a m : Nat) : a ^ (m * 2) = a ^ m * a ^ m := by
  rw [Nat.pow_mul, Nat.pow_succ, Nat.pow_one]

theorem pow_lt {x y : Nat} (h : x < y) : 2 ^ x < 2 ^ y :=
  Nat.lt_of_lt_of_le (Nat.pow_lt_pow_succ (by decide)) (Nat.pow_le_pow_right (by decide) h)

theorem split_e (e t : Nat) : 2 ^ (e * 2 + t) = 2 ^ e * 2 ^ e * 2 ^ t := by
  rw [Nat.pow_add, pow_two_mul]

theorem lo_step {a b K m n e n' t : Nat} (h : Lo a b K m n e) (g : n' * 2 ^ (K + t) ≤ n * n) :
    Lo a b K (m * 2) n' (e * 2 + t) := by
  unfold Lo at *
  have s := Nat.mul_le_mul h h
  rw [square] at s
  have r : 2 ^ e * 2 ^ e * (n' * 2 ^ (K + t)) * (b ^ m * b ^ m) ≤ a ^ m * 2 ^ K * (a ^ m * 2 ^ K) :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g)) s
  rw [split_e, pow_two_mul, pow_two_mul]
  rw [Nat.pow_add] at r
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ K) _ (two_pos K)
  generalize 2 ^ K = k at *; generalize 2 ^ t = u at *; generalize 2 ^ e = v at *
  generalize a ^ m = A at *; generalize b ^ m = B at *
  lin_int [] [k, u, v, A, B, n'] [r]

theorem hi_step {a b K m n e n' t : Nat} (h : Hi a b K m n e) (g : n * n ≤ n' * 2 ^ (K + t)) :
    Hi a b K (m * 2) n' (e * 2 + t) := by
  unfold Hi at *
  have s := Nat.mul_le_mul h h
  rw [square (2 ^ e)] at s
  have r : a ^ m * 2 ^ K * (a ^ m * 2 ^ K) ≤ 2 ^ e * 2 ^ e * (n' * 2 ^ (K + t)) * (b ^ m * b ^ m) :=
    Nat.le_trans s (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g))
  rw [split_e, pow_two_mul, pow_two_mul]
  rw [Nat.pow_add] at r
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ K) _ (two_pos K)
  generalize 2 ^ K = k at *; generalize 2 ^ t = u at *; generalize 2 ^ e = v at *
  generalize a ^ m = A at *; generalize b ^ m = B at *
  lin_int [] [k, u, v, A, B, n'] [r]

/-- `j` squarings, rounding down. The state is the mantissa and the exponent. -/
def runLo (K : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | j + 1, s => runLo K j (bif Nat.ble (2 ^ (K + K + 1)) (s.1 * s.1)
      then (s.1 * s.1 / 2 ^ (K + 1), s.2 * 2 + 1) else (s.1 * s.1 / 2 ^ (K + 0), s.2 * 2 + 0))
/-- `j` squarings, rounding up. -/
def runHi (K : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | j + 1, s => runHi K j (bif Nat.ble (2 ^ (K + K + 1)) (s.1 * s.1)
      then (s.1 * s.1 / 2 ^ (K + 1) + 1, s.2 * 2 + 1) else (s.1 * s.1 / 2 ^ (K + 0) + 1, s.2 * 2 + 0))

theorem runLo_ok {a b K : Nat} : ∀ j m s, Lo a b K m s.1 s.2 → Lo a b K (m * 2 ^ j) (runLo K j s).1 (runLo K j s).2
  | 0, m, s, h => by rw [Nat.pow_zero, Nat.mul_one]; exact h
  | j + 1, m, s, h => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j), ← Nat.mul_assoc]
    apply runLo_ok j
    cases Nat.ble (2 ^ (K + K + 1)) (s.1 * s.1) with
    | true => exact lo_step h (Nat.div_mul_le_self _ _)
    | false => exact lo_step h (Nat.div_mul_le_self _ _)

theorem runHi_ok {a b K : Nat} : ∀ j m s, Hi a b K m s.1 s.2 → Hi a b K (m * 2 ^ j) (runHi K j s).1 (runHi K j s).2
  | 0, m, s, h => by rw [Nat.pow_zero, Nat.mul_one]; exact h
  | j + 1, m, s, h => by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j), ← Nat.mul_assoc]
    apply runHi_ok j
    have up (x k : Nat) : x ≤ (x / 2 ^ k + 1) * 2 ^ k := by
      rw [Nat.mul_comm]; exact Nat.le_of_lt (Nat.lt_mul_div_succ x (two_pos k))
    cases Nat.ble (2 ^ (K + K + 1)) (s.1 * s.1) with
    | true => exact hi_step h (up _ _)
    | false => exact hi_step h (up _ _)

/-- Turn a bound at the power `m` into one at the power `N`. -/
theorem above_of {a b e m c N : Nat} (hb : 0 < b) (h : 2 ^ e * b ^ m ≤ a ^ m) (g : c * m < e * N) :
    LogAbove a b c N := by
  unfold LogAbove
  apply Nat.lt_of_not_le; intro k
  have x := Nat.pow_le_pow_left h N
  have y := Nat.pow_le_pow_left k m
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at x
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm N m] at y
  have z := Nat.le_of_mul_le_mul_right (Nat.le_trans x y) (Nat.pow_pos hb)
  exact absurd (pow_lt g) (Nat.not_lt.mpr z)

theorem below_of {a b e m c N : Nat} (hb : 0 < b) (h : a ^ m ≤ 2 ^ e * b ^ m) (g : e * N < c * m) :
    LogBelow a b c N := by
  unfold LogBelow
  apply Nat.lt_of_not_le; intro k
  have x := Nat.pow_le_pow_left h N
  have y := Nat.pow_le_pow_left k m
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at x
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm N m] at y
  have z := Nat.le_of_mul_le_mul_right (Nat.le_trans y x) (Nat.pow_pos hb)
  exact absurd (pow_lt g) (Nat.not_lt.mpr z)

/-- The check for a lower bound. It starts from `a/b = 2^e0 * n / 2^K`, rounded down. -/
def checkAbove (a b c N K j e0 : Nat) : Bool :=
  let s := runLo K j (a * 2 ^ K / (b * 2 ^ e0), e0)
  Nat.ble 1 b && Nat.ble (2 ^ K) s.1 && Nat.blt (c * 2 ^ j) (s.2 * N)
/-- The check for an upper bound. -/
def checkBelow (a b c N K j e0 : Nat) : Bool :=
  let s := runHi K j (a * 2 ^ K / (b * 2 ^ e0) + 1, e0)
  Nat.ble 1 b && Nat.ble s.1 (2 * 2 ^ K) && Nat.blt ((s.2 + 1) * N) (c * 2 ^ j)

theorem and3 {x y z : Bool} (h : (x && y && z) = true) : x = true ∧ y = true ∧ z = true := by
  cases x <;> cases y <;> cases z <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h (by decide)

theorem above {a b c N : Nat} (K j e0 : Nat) (h : checkAbove a b c N K j e0 = true) : LogAbove a b c N := by
  obtain ⟨h1, h2, h3⟩ := and3 h
  have h1 : 0 < b := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 : c * 2 ^ j < _ := Nat.le_of_ble_eq_true h3
  have s : Lo a b K 1 (a * 2 ^ K / (b * 2 ^ e0)) e0 := by
    unfold Lo
    have := Nat.div_mul_le_self (a * 2 ^ K) (b * 2 ^ e0)
    rw [Nat.pow_one, Nat.pow_one]
    exact Nat.le_trans (Nat.le_of_eq (by rw [Nat.mul_comm (2 ^ e0), Nat.mul_assoc, Nat.mul_comm (2 ^ e0)])) this
  have r := runLo_ok j 1 (a * 2 ^ K / (b * 2 ^ e0), e0) s
  rw [Nat.one_mul] at r
  refine above_of h1 (m := 2 ^ j) ?_ h3
  unfold Lo at r
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ K) _ (two_pos K)
  refine Nat.le_trans ?_ r
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)

theorem below {a b c N : Nat} (K j e0 : Nat) (h : checkBelow a b c N K j e0 = true) : LogBelow a b c N := by
  obtain ⟨h1, h2, h3⟩ := and3 h
  have h1 : 0 < b := Nat.le_of_ble_eq_true h1
  have h2 := Nat.le_of_ble_eq_true h2
  have h3 : _ < c * 2 ^ j := Nat.le_of_ble_eq_true h3
  have s : Hi a b K 1 (a * 2 ^ K / (b * 2 ^ e0) + 1) e0 := by
    unfold Hi
    have := Nat.le_of_lt (Nat.lt_mul_div_succ (a * 2 ^ K) (Nat.mul_pos h1 (two_pos e0)))
    rw [Nat.pow_one, Nat.pow_one]
    exact Nat.le_trans this (Nat.le_of_eq (by
      generalize a * 2 ^ K / (b * 2 ^ e0) + 1 = x; generalize 2 ^ e0 = y; lin_int [] [b, x, y] []))
  have r := runHi_ok j 1 (a * 2 ^ K / (b * 2 ^ e0) + 1, e0) s
  rw [Nat.one_mul] at r
  refine below_of h1 (m := 2 ^ j) ?_ h3
  unfold Hi at r
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ K) _ (two_pos K)
  refine Nat.le_trans r ?_
  rw [Nat.pow_succ, Nat.mul_right_comm _ (b ^ _), Nat.mul_assoc (2 ^ _) 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)

/-- `log2 3` to fifteen places, as a test. -/
theorem log_three : LogAbove 3 1 1584962500721156 (10 ^ 15) ∧ LogBelow 3 1 1584962500721157 (10 ^ 15) :=
  ⟨above 128 60 1 (by decide +kernel), below 128 60 1 (by decide +kernel)⟩

end Eim1.Digits
