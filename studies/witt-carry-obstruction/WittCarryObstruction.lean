/-
  Pure `Init` formalisation of the integer Witt-carry cocycle, the truncated
  ghost-component rings `W₂(ℤ)` and `W₃(ℤ)` at `p = 2`, and the mod-`4` /
  mod-`p²` lifting obstructions and odd-prime incident dot-product witnesses.
-/

namespace WittCarryObstruction

/-! ## Binary excess and the Witt carry `S₂(x, y) = -xy` -/

/-- Signed binomial excess `(x + y)² - x² - y²`. -/
def binomExcess2 (x y : Int) : Int := (x + y) ^ 2 - x ^ 2 - y ^ 2

/-- Witt addition carry at `p = 2`: `S₂(x, y) = -xy`. -/
def wittCarry2 (x y : Int) : Int := -(x * y)

theorem binomExcess2_eq (x y : Int) : binomExcess2 x y = 2 * x * y := by
  unfold binomExcess2
  grind

theorem wittCarry2_spec (x y : Int) : wittCarry2 x y = -(x * y) := rfl

theorem binomExcess2_eq_neg_two_carry (x y : Int) :
    binomExcess2 x y = -(2 * wittCarry2 x y) := by
  unfold binomExcess2 wittCarry2
  grind

theorem wittCarry2_comm (x y : Int) : wittCarry2 x y = wittCarry2 y x := by
  unfold wittCarry2
  grind

theorem wittCarry2_zero_left (y : Int) : wittCarry2 0 y = 0 := by
  unfold wittCarry2
  grind

theorem wittCarry2_zero_right (x : Int) : wittCarry2 x 0 = 0 := by
  unfold wittCarry2
  grind

/-- The binary carry is a normalised 2-cocycle. -/
theorem wittCarry2_cocycle (x y z : Int) :
    wittCarry2 x y + wittCarry2 (x + y) z =
      wittCarry2 x (y + z) + wittCarry2 y z := by
  unfold wittCarry2
  grind

theorem binomExcess2_cocycle (x y z : Int) :
    binomExcess2 x y + binomExcess2 (x + y) z =
      binomExcess2 x (y + z) + binomExcess2 y z := by
  unfold binomExcess2
  grind

/-- Every binary excess is even: the carry lands in `ℤ`. -/
theorem binomExcess2_even (x y : Int) : 2 ∣ binomExcess2 x y := by
  unfold binomExcess2
  grind

theorem wittCarry2_diag (x : Int) : wittCarry2 x x = -(x ^ 2) := by
  unfold wittCarry2
  grind

/-- Both arguments odd ⇒ the excess is `2` mod `4`, so `4` does not divide it. -/
theorem odd_excess_sub_two_div4 (a b : Int) :
    4 ∣ binomExcess2 (2 * a + 1) (2 * b + 1) - 2 := by
  unfold binomExcess2
  grind

theorem not_four_dvd_two : ¬ (4 : Int) ∣ 2 := by
  intro h
  obtain ⟨k, hk⟩ := h
  have : (4 : Int) * k - 2 = 0 := by grind
  grind

theorem not_four_dvd_odd_excess (a b : Int) :
    ¬ 4 ∣ binomExcess2 (2 * a + 1) (2 * b + 1) := by
  intro h
  have h2 : 4 ∣ binomExcess2 (2 * a + 1) (2 * b + 1) - 2 := odd_excess_sub_two_div4 a b
  have : (4 : Int) ∣ 2 := by
    obtain ⟨k, hk⟩ := h
    obtain ⟨m, hm⟩ := h2
    refine ⟨k - m, ?_⟩
    grind
  exact not_four_dvd_two this

/-- Explicit witness: `S₂(1, 1)` blocks an additive square lift through `ℤ/4ℤ`. -/
theorem excess2_witness_mod4 : binomExcess2 1 1 = 2 ∧ ¬ 4 ∣ binomExcess2 1 1 := by
  constructor
  · unfold binomExcess2
    grind
  · simpa using not_four_dvd_odd_excess 0 0

/-! ## Cubic excess and `S₃(x, y) = -xy(x + y)` -/

/-- Cubic binomial excess `(x + y)³ - x³ - y³`. -/
def binomExcess3 (x y : Int) : Int := (x + y) ^ 3 - x ^ 3 - y ^ 3

/-- Positive cubic carry polynomial `xy(x + y)`, equal to the excess divided by `3`. -/
def cubicCarry3 (x y : Int) : Int := x * y * (x + y)

/-- Witt addition carry at `p = 3`. -/
def wittCarry3 (x y : Int) : Int := -(x * y * (x + y))

theorem binomExcess3_eq (x y : Int) : binomExcess3 x y = 3 * cubicCarry3 x y := by
  unfold binomExcess3 cubicCarry3
  grind

theorem cubicCarry3_comm (x y : Int) : cubicCarry3 x y = cubicCarry3 y x := by
  unfold cubicCarry3
  grind

theorem wittCarry3_eq_neg_cubic (x y : Int) : wittCarry3 x y = -cubicCarry3 x y := by
  unfold wittCarry3 cubicCarry3
  grind

theorem cubicCarry3_cocycle (x y z : Int) :
    cubicCarry3 x y + cubicCarry3 (x + y) z =
      cubicCarry3 x (y + z) + cubicCarry3 y z := by
  unfold cubicCarry3
  grind

theorem wittCarry3_cocycle (x y z : Int) :
    wittCarry3 x y + wittCarry3 (x + y) z =
      wittCarry3 x (y + z) + wittCarry3 y z := by
  unfold wittCarry3
  grind

theorem binomExcess3_div3 (x y : Int) : 3 ∣ binomExcess3 x y := by
  unfold binomExcess3
  grind

theorem excess3_witness : binomExcess3 1 1 = 6 := by
  unfold binomExcess3
  grind

theorem not_nine_dvd_six : ¬ (9 : Int) ∣ 6 := by
  intro h
  obtain ⟨k, hk⟩ := h
  grind

/-- `p = 3` carry at `(1, 1)` is divisible by `3` and not by `9 = 3²`. -/
theorem excess3_mod9_obstruction : 3 ∣ binomExcess3 1 1 ∧ ¬ 9 ∣ binomExcess3 1 1 := by
  constructor
  · exact binomExcess3_div3 1 1
  · rw [excess3_witness]
    exact not_nine_dvd_six

theorem carry3_witness_mod3 : wittCarry3 1 1 = -2 ∧ ¬ 3 ∣ wittCarry3 1 1 := by
  constructor
  · unfold wittCarry3
    grind
  · intro h
    unfold wittCarry3 at h
    grind

/-! ## Degree-`n` ghost gap, a 2-cocycle for every `n` -/

/-- `Φₙ(x, y) = (x + y)ⁿ - xⁿ - yⁿ`, the homogeneous ghost defect. -/
def ghostGap (n : Nat) (x y : Int) : Int := (x + y) ^ n - x ^ n - y ^ n

theorem zero_pow_succ (n : Nat) : (0 : Int) ^ (n + 1) = 0 := by
  grind

theorem ghostGap_zero_left (n : Nat) (y : Int) : ghostGap (n + 1) 0 y = 0 := by
  unfold ghostGap
  rw [zero_pow_succ]
  grind

theorem ghostGap_zero_right (n : Nat) (x : Int) : ghostGap (n + 1) x 0 = 0 := by
  unfold ghostGap
  rw [zero_pow_succ]
  grind

theorem ghostGap_comm (n : Nat) (x y : Int) : ghostGap n x y = ghostGap n y x := by
  unfold ghostGap
  grind

theorem ghostGap_left_split (n : Nat) (x y z : Int) :
    ghostGap n x y + ghostGap n (x + y) z =
      (x + y + z) ^ n - x ^ n - y ^ n - z ^ n := by
  unfold ghostGap
  omega

theorem ghostGap_right_split (n : Nat) (x y z : Int) :
    ghostGap n x (y + z) + ghostGap n y z =
      (x + y + z) ^ n - x ^ n - y ^ n - z ^ n := by
  unfold ghostGap
  have hassoc : (x + (y + z)) ^ n = (x + y + z) ^ n := by
    rw [Int.add_assoc]
  grind

/-- Associativity identity for the degree-`n` ghost polynomial, every `n`. -/
theorem ghostGap_cocycle (n : Nat) (x y z : Int) :
    ghostGap n x y + ghostGap n (x + y) z =
      ghostGap n x (y + z) + ghostGap n y z := by
  exact (ghostGap_left_split n x y z).trans (ghostGap_right_split n x y z).symm

theorem ghostGap_degree2 (x y : Int) : ghostGap 2 x y = binomExcess2 x y := rfl

theorem ghostGap_degree3 (x y : Int) : ghostGap 3 x y = binomExcess3 x y := rfl

/-- The binary carry is the coboundary of the integer polynomial `t(t - 1)`, up to the factor `2`. -/
theorem binomPoly2_coboundary (x y : Int) :
    (x + y) * (x + y - 1) - x * (x - 1) - y * (y - 1) = 2 * x * y := by
  grind

/-- Exact 2-adic statement: an odd-odd excess is `2` mod `4`, so its 2-valuation is exactly `1`. -/
theorem excess2_val_exact (a b : Int) :
    ∃ k : Int, binomExcess2 (2 * a + 1) (2 * b + 1) = 4 * k + 2 := by
  obtain ⟨k, hk⟩ := odd_excess_sub_two_div4 a b
  exact ⟨k, by grind⟩

/-! ## Quintic excess at `p = 5` -/

/-- `Φ₅(x, y) / 5 = xy(x + y)(x² + xy + y²)`. -/
def quinticCarry5 (x y : Int) : Int :=
  x * y * (x + y) * (x ^ 2 + x * y + y ^ 2)

theorem binomExcess5_eq (x y : Int) :
    (x + y) ^ 5 - x ^ 5 - y ^ 5 = 5 * quinticCarry5 x y := by
  unfold quinticCarry5
  grind

theorem excess5_div5 (x y : Int) : 5 ∣ (x + y) ^ 5 - x ^ 5 - y ^ 5 := by
  rw [binomExcess5_eq]
  exact ⟨quinticCarry5 x y, rfl⟩

theorem excess5_witness : (1 + 1) ^ 5 - (1 : Int) ^ 5 - 1 ^ 5 = 30 := by
  grind

theorem not_twentyfive_dvd_thirty : ¬ (25 : Int) ∣ 30 := by
  intro h
  obtain ⟨k, hk⟩ := h
  grind

theorem excess5_mod25_obstruction :
    5 ∣ (1 + 1) ^ 5 - (1 : Int) ^ 5 - 1 ^ 5 ∧
      ¬ 25 ∣ (1 + 1) ^ 5 - (1 : Int) ^ 5 - 1 ^ 5 := by
  rw [excess5_witness]
  constructor
  · exact ⟨6, by grind⟩
  · exact not_twentyfive_dvd_thirty

theorem excess7_witness : (2 : Int) ^ 7 - 2 = 126 := by
  grind

theorem excess7_mod49_obstruction : (7 : Int) ∣ 126 ∧ ¬ (49 : Int) ∣ 126 := by
  constructor
  · exact ⟨18, by grind⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    grind

/-! ## `W₂(ℤ)` at `p = 2` -/

structure W2 where
  x0 : Int
  x1 : Int

namespace W2

def zero : W2 := ⟨0, 0⟩
def one : W2 := ⟨1, 0⟩

def w0 (a : W2) : Int := a.x0
def w1 (a : W2) : Int := a.x0 ^ 2 + 2 * a.x1

def add (a b : W2) : W2 where
  x0 := a.x0 + b.x0
  x1 := a.x1 + b.x1 - a.x0 * b.x0

def mul (a b : W2) : W2 where
  x0 := a.x0 * b.x0
  x1 := a.x1 * b.x0 ^ 2 + b.x1 * a.x0 ^ 2 + 2 * a.x1 * b.x1

def neg (a : W2) : W2 where
  x0 := -a.x0
  x1 := -a.x1 - a.x0 ^ 2

theorem w0_add (a b : W2) : w0 (add a b) = w0 a + w0 b := by
  simp [w0, add]

theorem w1_add (a b : W2) : w1 (add a b) = w1 a + w1 b := by
  simp [w1, add]
  grind

theorem w0_mul (a b : W2) : w0 (mul a b) = w0 a * w0 b := by
  simp [w0, mul]

theorem w1_mul (a b : W2) : w1 (mul a b) = w1 a * w1 b := by
  simp [w1, mul]
  grind

theorem w0_neg (a : W2) : w0 (neg a) = -w0 a := by
  simp [w0, neg]

theorem w1_neg (a : W2) : w1 (neg a) = -w1 a := by
  simp [w1, neg]
  grind

theorem w0_zero : w0 zero = 0 := rfl
theorem w1_zero : w1 zero = 0 := by simp [w1, zero]
theorem w0_one : w0 one = 1 := rfl
theorem w1_one : w1 one = 1 := by simp [w1, one]

theorem ghost_inj (a b : W2) (h0 : w0 a = w0 b) (h1 : w1 a = w1 b) : a = b := by
  cases a with
  | mk a0 a1 =>
    cases b with
    | mk b0 b1 =>
      simp only [w0, w1] at h0 h1
      have hb0 : b0 = a0 := h0.symm
      subst hb0
      have h2 : 2 * a1 = 2 * b1 := by grind
      have hb1 : b1 = a1 := by omega
      subst hb1
      rfl

theorem add_comm (a b : W2) : add a b = add b a := by
  apply ghost_inj
  · simp [w0, add]; grind
  · rw [w1_add, w1_add]
    grind

theorem add_assoc (a b c : W2) : add (add a b) c = add a (add b c) := by
  apply ghost_inj
  · simp [w0, add]
    grind
  · rw [w1_add, w1_add, w1_add, w1_add]
    grind

theorem add_zero (a : W2) : add a zero = a := by
  cases a
  simp [add, zero]

theorem zero_add (a : W2) : add zero a = a := by
  cases a
  simp [add, zero]

theorem mul_comm (a b : W2) : mul a b = mul b a := by
  apply ghost_inj
  · simp [w0, mul]
    grind
  · rw [w1_mul, w1_mul]
    grind

theorem mul_assoc (a b c : W2) : mul (mul a b) c = mul a (mul b c) := by
  apply ghost_inj
  · simp [w0, mul]
    grind
  · rw [w1_mul, w1_mul, w1_mul, w1_mul]
    grind

theorem mul_one (a : W2) : mul a one = a := by
  cases a
  simp [mul, one]

theorem one_mul (a : W2) : mul one a = a := by
  cases a
  simp [mul, one]

theorem left_distrib (a b c : W2) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply ghost_inj
  · simp [w0, mul, add]
    grind
  · rw [w1_mul a (add b c), w1_add b c, w1_add (mul a b) (mul a c), w1_mul a b, w1_mul a c]
    grind

theorem right_distrib (a b c : W2) : mul (add a b) c = add (mul a c) (mul b c) := by
  apply ghost_inj
  · simp [w0, mul, add]
    grind
  · rw [w1_mul (add a b) c, w1_add a b, w1_add (mul a c) (mul b c), w1_mul a c, w1_mul b c]
    grind

theorem add_neg (a : W2) : add a (neg a) = zero := by
  apply ghost_inj
  · simp [w0, add, neg, zero]; grind
  · rw [w1_add, w1_neg, w1_zero]
    omega

end W2

/-! ## `W₃(ℤ)` at `p = 2` -/

/-- Cross term of the length-3 product, already divided by `4`. -/
def mulCross (a0 a1 b0 b1 : Int) : Int :=
  -(a0 ^ 2 * a1 * b0 ^ 2 * b1
      + 2 * a1 ^ 2 * b0 ^ 2 * b1
      + 2 * a0 ^ 2 * a1 * b1 ^ 2
      + a1 ^ 2 * b1 ^ 2)

theorem mulCross_spec (a0 a1 b0 b1 : Int) :
    4 * mulCross a0 a1 b0 b1 =
      (a0 ^ 4 + 2 * a1 ^ 2) * (b0 ^ 4 + 2 * b1 ^ 2)
        - (a0 * b0) ^ 4
        - 2 * (a1 * b0 ^ 2 + a0 ^ 2 * b1 + 2 * a1 * b1) ^ 2 := by
  unfold mulCross
  grind

structure W3 where
  x0 : Int
  x1 : Int
  x2 : Int

namespace W3

def zero : W3 := ⟨0, 0, 0⟩
def one : W3 := ⟨1, 0, 0⟩

def w0 (a : W3) : Int := a.x0
def w1 (a : W3) : Int := a.x0 ^ 2 + 2 * a.x1
def w2 (a : W3) : Int := a.x0 ^ 4 + 2 * a.x1 ^ 2 + 4 * a.x2

def add (a b : W3) : W3 where
  x0 := a.x0 + b.x0
  x1 := a.x1 + b.x1 - a.x0 * b.x0
  x2 := a.x2 + b.x2 - a.x1 * b.x1 + a.x0 * b.x0 * (a.x1 + b.x1)
    - a.x0 * b.x0 * (a.x0 + b.x0) ^ 2

def mul (a b : W3) : W3 where
  x0 := a.x0 * b.x0
  x1 := a.x1 * b.x0 ^ 2 + a.x0 ^ 2 * b.x1 + 2 * a.x1 * b.x1
  x2 := mulCross a.x0 a.x1 b.x0 b.x1
    + a.x2 * (b.x0 ^ 4 + 2 * b.x1 ^ 2)
    + b.x2 * (a.x0 ^ 4 + 2 * a.x1 ^ 2)
    + 4 * a.x2 * b.x2

def neg (a : W3) : W3 where
  x0 := -a.x0
  x1 := -a.x1 - a.x0 ^ 2
  x2 := -a.x2 - a.x1 ^ 2 - a.x0 ^ 4 - a.x0 ^ 2 * a.x1

theorem w0_add (a b : W3) : w0 (add a b) = w0 a + w0 b := by
  simp [w0, add]

theorem w1_add (a b : W3) : w1 (add a b) = w1 a + w1 b := by
  simp [w1, add]
  grind

theorem w2_add (a b : W3) : w2 (add a b) = w2 a + w2 b := by
  simp [w2, add]
  grind

theorem w0_mul (a b : W3) : w0 (mul a b) = w0 a * w0 b := by
  simp [w0, mul]

theorem w1_mul (a b : W3) : w1 (mul a b) = w1 a * w1 b := by
  simp [w1, mul]
  grind

theorem w2_mul (a b : W3) : w2 (mul a b) = w2 a * w2 b := by
  have h := mulCross_spec a.x0 a.x1 b.x0 b.x1
  simp [w2, mul] at *
  grind

theorem w0_neg (a : W3) : w0 (neg a) = -w0 a := by
  simp [w0, neg]

theorem w1_neg (a : W3) : w1 (neg a) = -w1 a := by
  simp [w1, neg]
  grind

theorem w2_neg (a : W3) : w2 (neg a) = -w2 a := by
  simp [w2, neg]
  grind

theorem w0_zero : w0 zero = 0 := rfl
theorem w1_zero : w1 zero = 0 := by simp [w1, zero]
theorem w2_zero : w2 zero = 0 := by simp [w2, zero]
theorem w0_one : w0 one = 1 := rfl
theorem w1_one : w1 one = 1 := by simp [w1, one]
theorem w2_one : w2 one = 1 := by simp [w2, one]

theorem ghost_inj (a b : W3) (h0 : w0 a = w0 b) (h1 : w1 a = w1 b) (h2 : w2 a = w2 b) :
    a = b := by
  cases a with
  | mk a0 a1 a2 =>
    cases b with
    | mk b0 b1 b2 =>
      simp only [w0, w1, w2] at h0 h1 h2
      have hb0 : b0 = a0 := h0.symm
      subst hb0
      have hx1 : 2 * a1 = 2 * b1 := by grind
      have hb1 : b1 = a1 := by omega
      subst hb1
      have hx2 : 4 * a2 = 4 * b2 := by grind
      have hb2 : b2 = a2 := by omega
      subst hb2
      rfl

theorem add_comm (a b : W3) : add a b = add b a := by
  apply ghost_inj
  · simp [w0, add]; grind
  · rw [w1_add, w1_add]; grind
  · rw [w2_add, w2_add]; grind

theorem add_assoc (a b c : W3) : add (add a b) c = add a (add b c) := by
  apply ghost_inj
  · simp [w0, add]; grind
  · rw [w1_add, w1_add, w1_add, w1_add]; grind
  · rw [w2_add, w2_add, w2_add, w2_add]; grind

theorem add_zero (a : W3) : add a zero = a := by
  cases a
  simp [add, zero]

theorem mul_comm (a b : W3) : mul a b = mul b a := by
  apply ghost_inj
  · simp [w0, mul]; grind
  · rw [w1_mul, w1_mul]; grind
  · rw [w2_mul, w2_mul]; grind

theorem mul_assoc (a b c : W3) : mul (mul a b) c = mul a (mul b c) := by
  apply ghost_inj
  · simp [w0, mul]; grind
  · rw [w1_mul, w1_mul, w1_mul, w1_mul]; grind
  · rw [w2_mul, w2_mul, w2_mul, w2_mul]; grind

theorem mul_one (a : W3) : mul a one = a := by
  cases a
  simp [mul, one, mulCross]

theorem left_distrib (a b c : W3) : mul a (add b c) = add (mul a b) (mul a c) := by
  apply ghost_inj
  · simp [w0, mul, add]; grind
  · rw [w1_mul a (add b c), w1_add b c, w1_add (mul a b) (mul a c), w1_mul a b, w1_mul a c]
    grind
  · rw [w2_mul a (add b c), w2_add b c, w2_add (mul a b) (mul a c), w2_mul a b, w2_mul a c]
    grind

theorem add_neg (a : W3) : add a (neg a) = zero := by
  apply ghost_inj
  · simp [w0, add, neg, zero]; grind
  · rw [w1_add, w1_neg, w1_zero]; omega
  · rw [w2_add, w2_neg, w2_zero]; omega

end W3

/-! ## Mod-`p²` section obstruction, rank defect, and lifting witnesses -/

/-- No additive section of reduction `ℤ/p²ℤ → ℤ/pℤ` exists for any integer `p ≥ 2`. -/
theorem no_additive_section (p : Nat) (hp : 2 ≤ p) :
    ¬ ∃ s : Int → Int,
      (∀ x, (p : Int) ∣ s x - x) ∧
      (∀ x, (p : Int) * p ∣ s (x + (p : Int)) - s x) ∧
      (∀ x y, (p : Int) * p ∣ s (x + y) - (s x + s y)) ∧
      ((p : Int) * p ∣ s 0) := by
  rintro ⟨s, hsec, hper, hadd, hz⟩
  let P : Int := (p : Int) * (p : Int)
  have claim : ∀ n : Nat, P ∣ s (n : Int) - (n : Int) * s 1 := by
    intro n
    induction n with
    | zero =>
      simpa using hz
    | succ n ih =>
      have hd := hadd (n : Int) 1
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      obtain ⟨k, hk⟩ := ih
      obtain ⟨m, hm⟩ := hd
      refine ⟨k + m, ?_⟩
      rw [hcast]
      grind
  have hs := claim p
  obtain ⟨k, hk⟩ := hs
  obtain ⟨t, ht⟩ := hz
  obtain ⟨u, hu⟩ := hper 0
  obtain ⟨a, ha⟩ := hsec 1
  have hdiv : P ∣ (p : Int) := by
    refine ⟨t + u - k - a, ?_⟩
    grind
  have hnot : ¬ P ∣ (p : Int) := by
    intro h
    obtain ⟨q, hq⟩ := h
    have hp0 : (0 : Int) ≤ (p : Int) := by omega
    have hfac : (p : Int) * ((p : Int) * q - 1) = 0 := by grind
    have hone : (p : Int) * q = 1 := by
      cases (Int.mul_eq_zero).mp hfac with
      | inl h0 => omega
      | inr h1 => grind
    by_cases hq1 : 1 ≤ q
    · have hbase : 0 ≤ (p : Int) * (q - 1) := Int.mul_nonneg hp0 (by omega)
      have heq : (p : Int) * q - (p : Int) = (p : Int) * (q - 1) := by grind
      have hle : (p : Int) ≤ (p : Int) * q := by grind
      omega
    · have hq0 : q ≤ 0 := by omega
      have hbase : 0 ≤ (p : Int) * (-q) := Int.mul_nonneg hp0 (by omega)
      have heq : -((p : Int) * q) = (p : Int) * (-q) := by grind
      have hle : (p : Int) * q ≤ 0 := by grind
      omega
  exact hnot hdiv

/-- A linear form killing the tangent image and pairing to `1` excludes the carry vector. -/
theorem carry_outside_tangent {ι : Type} (J : ι → Int) (Λ c : Int)
    (hkill : ∀ i, Λ * J i = 0) (hpair : Λ * c = 1) (i : ι) : J i ≠ c := by
  intro h
  have hk := hkill i
  grind

theorem rank_defect_one (n r : Nat) (h : r + 1 = n) : n - r = 1 := by
  omega

theorem odd_p_length (p : Nat) : 8 * p + 2 * (p + 1) = 10 * p + 2 := by
  omega

/-- The unique surviving odd-prime incident dot product in this witness family. -/
theorem odd_p_incident_dot (p : Int) :
    (0 : Int) * 1 + 1 * (-1) + 1 * (1 - p) = -p := by
  grind

theorem odd_p_pairing_eq (p : Int) : p * (-1) = -p := by
  grind

theorem not_dvd_neg_one (p : Int) (hp : 2 ≤ p) : ¬ p ∣ (-1 : Int) := by
  intro h
  obtain ⟨k, hk⟩ := h
  have hp0 : 0 ≤ p := by omega
  have hmul : p * (k + 1) = p - 1 := by grind
  by_cases ht : 1 ≤ k + 1
  · have hbase : 0 ≤ p * (k + 1 - 1) := Int.mul_nonneg hp0 (by omega)
    have heq : p * (k + 1) - p = p * (k + 1 - 1) := by grind
    have hle : p ≤ p * (k + 1) := by grind
    omega
  · have hle0 : k + 1 ≤ 0 := by omega
    have hbase : 0 ≤ p * (-(k + 1)) := Int.mul_nonneg hp0 (by omega)
    have heq : -(p * (k + 1)) = p * (-(k + 1)) := by grind
    have hnonpos : p * (k + 1) ≤ 0 := by grind
    omega

theorem carry_class_nonzero (p : Int) (hp : 2 ≤ p) : ¬ p ∣ (-1 : Int) :=
  not_dvd_neg_one p hp

theorem fano_ambient : 3 * 7 * 7 = 147 := by decide

theorem fano_rank_defect : 147 - 146 = 1 := by decide

theorem fano_defect_bound : 146 + 1 = 147 := by decide

theorem d4_jacobian_defect : 103 - 102 = 1 := by decide

theorem d4_defect_bound : 102 + 1 = 103 := by decide

/-- Sum of the two D₄ certificate rows is the residual `(0, 1)` over `ℤ/2ℤ`. -/
theorem d4_xor_residual :
    ((1 : Int) + 1, (0 : Int) + 1) = (2, 1) ∧ ¬ (2 : Int) ∣ 1 := by
  constructor
  · grind
  · intro h
    obtain ⟨k, hk⟩ := h
    grind

theorem seidel_trace_mod4 (m T : Int) :
    4 ∣ (4 * m + 3) * (4 * m + 2) * (4 * m + 1) - 12 * T - 2 := by
  grind

theorem seventyfive_cube : (75 : Int) * 74 * 73 = 405150 := by decide

theorem trace20475_mod4 : (20475 : Int) % 4 = 3 := by decide

theorem trace405150_mod4 : (405150 : Int) % 4 = 2 := by decide

theorem seidel_trace96_obstruction (T : Int) : (20475 : Int) ≠ 405150 - 12 * T := by
  intro h
  have hnum : (405150 : Int) - 20475 = 384675 := by decide
  have h12 : (12 : Int) * T = 384675 := by grind
  have h4 : (4 : Int) ∣ 384675 := by
    refine ⟨3 * T, ?_⟩
    grind
  have hmod0 : (384675 : Int) % 4 = 0 := (Int.dvd_iff_emod_eq_zero).mp h4
  have hmod3 : (384675 : Int) % 4 = 3 := by decide
  omega

theorem odd_sq_mod8 (m : Int) : 8 ∣ (2 * m + 1) ^ 2 - 1 := by
  have hexp : (2 * m + 1) ^ 2 - 1 = 4 * m * (m + 1) := by grind
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
  cases hmod with
  | inl h0 =>
    have hd : 2 ∣ m := (Int.dvd_iff_emod_eq_zero).mpr h0
    obtain ⟨k, hk⟩ := hd
    refine ⟨k * (m + 1), ?_⟩
    grind
  | inr h1 =>
    have hsucc : (m + 1) % 2 = 0 := by omega
    have hd : 2 ∣ m + 1 := (Int.dvd_iff_emod_eq_zero).mpr hsucc
    obtain ⟨k, hk⟩ := hd
    refine ⟨m * k, ?_⟩
    grind

/-- If every diagonal agrees with `c` mod `8` and `n² ≡ 1` mod `8`, then `c ≡ n · tr` mod `8`. -/
theorem diag_anchor_mod8 (n tr c : Int) (hn : 8 ∣ n ^ 2 - 1) (htr : 8 ∣ tr - n * c) :
    8 ∣ c - n * tr := by
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := htr
  refine ⟨-(c * a) - n * b, ?_⟩
  grind

theorem n75_mod4 : (75 : Int) = 4 * 18 + 3 := by decide

/-! ## Edge coefficient of `Φₙ`, exact valuation 1

The monomial `x y^{n-1}` in `(x + y)^n - x^n - y^n` has coefficient `n`.
For every integer `n ≥ 2`, `n²` does not divide that coefficient.
This is the binomial edge `C(n, 1) = n`. It does not pass through `2^n - 2`.
-/

/-- Remainder after removing `y^n` and the edge term `n x y^{n-1}`. -/
def edgeRem : Nat → Int → Int → Int
  | 0, _, _ => 0
  | 1, _, _ => 0
  | n + 2, x, y =>
    (y + x) * edgeRem (n + 1) x y + ((n + 1 : Nat) : Int) * y ^ n

theorem pow_succ_mul (a : Int) (n : Nat) : a ^ (n + 1) = a ^ n * a := by
  grind

theorem edge_expand (n : Nat) (x y : Int) :
    (x + y) ^ (n + 1) =
      y ^ (n + 1) + ((n + 1 : Nat) : Int) * x * y ^ n +
        x ^ 2 * edgeRem (n + 1) x y := by
  induction n with
  | zero =>
    unfold edgeRem
    grind
  | succ n ih =>
    have hmul : (x + y) ^ (n + 2) = (x + y) ^ (n + 1) * (x + y) :=
      pow_succ_mul (x + y) (n + 1)
    have hpoly :
        (y ^ (n + 1) + ((n + 1 : Nat) : Int) * x * y ^ n +
            x ^ 2 * edgeRem (n + 1) x y) * (x + y) =
          y ^ (n + 2) + ((n + 2 : Nat) : Int) * x * y ^ (n + 1) +
            x ^ 2 * edgeRem (n + 2) x y := by
      simp [edgeRem]
      grind
    rw [hmul, ih, hpoly]

theorem pow_factor_sq (x : Int) (n : Nat) : x ^ (n + 2) = x ^ 2 * x ^ n := by
  induction n with
  | zero => grind
  | succ n ih =>
    have h1 : x ^ (n + 3) = x ^ (n + 2) * x := pow_succ_mul x (n + 2)
    have h2 : x ^ (n + 1) * x = x ^ (n + 2) := (pow_succ_mul x (n + 1)).symm
    grind

/-- `[x^1 y^{n+1}] ((x+y)^{n+2} - x^{n+2} - y^{n+2}) = n+2`, and every other term has `x`-degree at least 2. -/
theorem phi_edge (n : Nat) (x y : Int) :
    (x + y) ^ (n + 2) - x ^ (n + 2) - y ^ (n + 2) =
      ((n + 2 : Nat) : Int) * x * y ^ (n + 1) +
        x ^ 2 * (edgeRem (n + 2) x y - x ^ n) := by
  have h := edge_expand (n + 1) x y
  have hx := pow_factor_sq x n
  grind

theorem index_not_square_dvd (n : Nat) (hn : 2 ≤ n) :
    ¬ ((n : Int) * n) ∣ (n : Int) := by
  intro h
  obtain ⟨q, hq⟩ := h
  have hfac : (n : Int) * ((n : Int) * q - 1) = 0 := by grind
  have hone : (n : Int) * q = 1 := by
    cases (Int.mul_eq_zero).mp hfac with
    | inl h0 => omega
    | inr h1 => grind
  have hn0 : (0 : Int) ≤ (n : Int) := by omega
  by_cases hq1 : 1 ≤ q
  · have hbase : 0 ≤ (n : Int) * (q - 1) := Int.mul_nonneg hn0 (by omega)
    have heq : (n : Int) * q - (n : Int) = (n : Int) * (q - 1) := by grind
    have hle : (n : Int) ≤ (n : Int) * q := by grind
    omega
  · have hq0 : q ≤ 0 := by omega
    have hbase : 0 ≤ (n : Int) * (-q) := Int.mul_nonneg hn0 (by omega)
    have heq : -((n : Int) * q) = (n : Int) * (-q) := by grind
    have hle : (n : Int) * q ≤ 0 := by grind
    omega

/-- Exact edge valuation: the coefficient is `n`, divisible by `n` once and not by `n²`. -/
theorem edge_valuation_exact (n : Nat) (hn : 2 ≤ n) (x y : Int) :
    (x + y) ^ n - x ^ n - y ^ n =
      (n : Int) * x * y ^ (n - 1) + x ^ 2 * (edgeRem n x y - x ^ (n - 2)) ∧
    (n : Int) ∣ (n : Int) ∧ ¬ ((n : Int) * n) ∣ (n : Int) := by
  have hn0 : n - 2 + 2 = n := by omega
  have hn1 : n - 1 + 1 = n := by omega
  have hphi := phi_edge (n - 2) x y
  have hpow : y ^ (n - 2 + 1) = y ^ (n - 1) := by grind
  constructor
  · grind
  · constructor
    · exact ⟨1, by grind⟩
    · exact index_not_square_dvd n hn

end WittCarryObstruction
