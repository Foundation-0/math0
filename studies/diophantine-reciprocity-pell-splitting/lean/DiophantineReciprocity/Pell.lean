import DiophantineReciprocity.ContinuedFractions

/-!
# Pell equations

Composition, the group of solutions, growth, the structure theorem for all solutions,
obstructions for the negative equation, and certified fundamental solutions.
-/

namespace DiophantineReciprocity

theorem int_mul_eq_one {a b : Int} (h : a * b = 1) : (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) := by
  have h1 : a.natAbs * b.natAbs = 1 := by rw [← Int.natAbs_mul, h]; rfl
  have h2 : a.natAbs = 1 := Nat.dvd_one.mp ⟨_, h1.symm⟩
  have h3 : a = 1 ∨ a = -1 := by omega
  rcases h3 with h3 | h3 <;> rw [h3] at h <;> omega

/-- The value `x² - d y²`. -/
def pellNorm (d x y : Int) : Int := x * x - d * (y * y)

/-- **Brahmagupta-Bhaskara composition.** -/
theorem brahmagupta (d x₁ y₁ x₂ y₂ : Int) :
    pellNorm d (x₁ * x₂ + d * y₁ * y₂) (x₁ * y₂ + y₁ * x₂) =
      pellNorm d x₁ y₁ * pellNorm d x₂ y₂ := by
  simp only [pellNorm]; grind

/-- The same law with the conjugate of the second factor. -/
theorem brahmagupta_conj (d x₁ y₁ x₂ y₂ : Int) :
    pellNorm d (x₁ * x₂ - d * y₁ * y₂) (y₁ * x₂ - x₁ * y₂) =
      pellNorm d x₁ y₁ * pellNorm d x₂ y₂ := by
  simp only [pellNorm]; grind

/-! ## The group of solutions of `x² - d y² = 1` -/

/-- A solution of the positive Pell equation. -/
structure PellUnit (d : Int) where
  x : Int
  y : Int
  norm_eq : pellNorm d x y = 1

theorem PellUnit.eq_of {d : Int} {u v : PellUnit d} (h1 : u.x = v.x) (h2 : u.y = v.y) :
    u = v := by
  cases u; cases v; simp only at h1 h2; subst h1; subst h2; rfl

/-- The trivial solution `(1, 0)`. -/
def PellUnit.one (d : Int) : PellUnit d := ⟨1, 0, by simp [pellNorm]⟩

/-- Composition of solutions. -/
def PellUnit.mul {d : Int} (u v : PellUnit d) : PellUnit d :=
  ⟨u.x * v.x + d * u.y * v.y, u.x * v.y + u.y * v.x, by
    rw [brahmagupta, u.norm_eq, v.norm_eq]; rfl⟩

/-- The inverse `(x, -y)`. -/
def PellUnit.inv {d : Int} (u : PellUnit d) : PellUnit d :=
  ⟨u.x, -u.y, by have := u.norm_eq; simp only [pellNorm] at *; grind⟩

theorem PellUnit.mul_assoc {d : Int} (u v w : PellUnit d) :
    (u.mul v).mul w = u.mul (v.mul w) := by
  apply PellUnit.eq_of <;> simp only [PellUnit.mul] <;> grind

theorem PellUnit.mul_comm {d : Int} (u v : PellUnit d) : u.mul v = v.mul u := by
  apply PellUnit.eq_of <;> simp only [PellUnit.mul] <;> grind

theorem PellUnit.one_mul {d : Int} (u : PellUnit d) : (PellUnit.one d).mul u = u := by
  apply PellUnit.eq_of <;> simp only [PellUnit.mul, PellUnit.one] <;> grind

theorem PellUnit.mul_inv {d : Int} (u : PellUnit d) : u.mul u.inv = PellUnit.one d := by
  have h := u.norm_eq
  apply PellUnit.eq_of <;> simp only [PellUnit.mul, PellUnit.inv, PellUnit.one, pellNorm] at * <;>
    grind

/-! ## Powers, squaring and growth -/

/-- The `n`-th power of `(x₁, y₁)` under composition. -/
def pellPow (d x₁ y₁ : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => (x₁ * (pellPow d x₁ y₁ n).1 + d * y₁ * (pellPow d x₁ y₁ n).2,
      x₁ * (pellPow d x₁ y₁ n).2 + y₁ * (pellPow d x₁ y₁ n).1)

theorem pellPow_norm (d x₁ y₁ : Int) (n : Nat) :
    pellNorm d (pellPow d x₁ y₁ n).1 (pellPow d x₁ y₁ n).2 = pellNorm d x₁ y₁ ^ n := by
  induction n with
  | zero => simp [pellPow, pellNorm]
  | succ n ih => rw [pellPow, brahmagupta, ih, Int.pow_succ, Int.mul_comm]

/-- Closure under powers. -/
theorem pellPow_solution {d x₁ y₁ : Int} (h : pellNorm d x₁ y₁ = 1) (n : Nat) :
    pellNorm d (pellPow d x₁ y₁ n).1 (pellPow d x₁ y₁ n).2 = 1 := by
  rw [pellPow_norm, h, Int.one_pow]

/-- Powers of a negative solution alternate between the two equations. -/
theorem pellPow_negative {d u v : Int} (h : pellNorm d u v = -1) (n : Nat) :
    pellNorm d (pellPow d u v n).1 (pellPow d u v n).2 = (-1) ^ n := by
  rw [pellPow_norm, h]

/-- **Squaring** sends `x² - d y² = -1` to `x² - d y² = 1`. -/
theorem negative_square {d u v : Int} (h : pellNorm d u v = -1) :
    pellNorm d (u * u + d * (v * v)) (2 * (u * v)) = 1 := by
  have h1 := brahmagupta d u v u v
  rw [h, show (-1 : Int) * -1 = 1 from rfl] at h1
  rw [← h1]; congr 1 <;> grind

theorem pell_step_growth {d x₁ y₁ x y : Int} (hd : 0 < d) (hx : 1 < x₁) (hy : 0 < y₁)
    (h1 : 1 ≤ x) (h2 : 0 ≤ y) : x < x₁ * x + d * y₁ * y ∧ y < x₁ * y + y₁ * x := by
  have h3 := Int.mul_le_mul_of_nonneg_right (show 2 ≤ x₁ by omega) (show 0 ≤ x by omega)
  have h4 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x₁ by omega) h2
  have h5 := Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hy)) h2
  have h6 := Int.mul_pos hy (show 0 < x by omega)
  omega

/-- **Strict growth**: both coordinates increase with the exponent. -/
theorem pellPow_growth {d x₁ y₁ : Int} (hd : 0 < d) (hx : 1 < x₁) (hy : 0 < y₁) (n : Nat) :
    1 ≤ (pellPow d x₁ y₁ n).1 ∧ 0 ≤ (pellPow d x₁ y₁ n).2 ∧
      (pellPow d x₁ y₁ n).1 < (pellPow d x₁ y₁ (n + 1)).1 ∧
      (pellPow d x₁ y₁ n).2 < (pellPow d x₁ y₁ (n + 1)).2 := by
  induction n with
  | zero => exact ⟨Int.le_refl 1, Int.le_refl 0, pell_step_growth hd hx hy
      (Int.le_refl 1) (Int.le_refl 0)⟩
  | succ n ih =>
    have h1 : 1 ≤ (pellPow d x₁ y₁ (n + 1)).1 := by omega
    have h2 : 0 ≤ (pellPow d x₁ y₁ (n + 1)).2 := by omega
    exact ⟨h1, h2, pell_step_growth hd hx hy h1 h2⟩

/-- The `y` coordinate of the `n`-th power is at least `n`. -/
theorem pellPow_lower {d x₁ y₁ : Int} (hd : 0 < d) (hx : 1 < x₁) (hy : 0 < y₁) (n : Nat) :
    (n : Int) ≤ (pellPow d x₁ y₁ n).2 := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih => have := (pellPow_growth hd hx hy n).2.2.2; omega

/-- **Infinitely many solutions** arise from any one solution with `x₁ > 1`, `y₁ > 0`. -/
theorem pell_infinite {d x₁ y₁ : Int} (hd : 0 < d) (hx : 1 < x₁) (hy : 0 < y₁)
    (h : pellNorm d x₁ y₁ = 1) (B : Nat) :
    ∃ x y : Int, (B : Int) < x ∧ (B : Int) < y ∧ pellNorm d x y = 1 := by
  refine ⟨_, _, ?_, ?_, pellPow_solution h (B + 1)⟩
  · have hx' : ∀ n : Nat, (n : Int) < (pellPow d x₁ y₁ n).1 := fun n => by
      induction n with
      | zero => simp [pellPow]
      | succ n ih => have := (pellPow_growth hd hx hy n).2.2.1; omega
    have := hx' (B + 1); omega
  · have := pellPow_lower hd hx hy (B + 1); omega

/-- Different exponents give different solutions. -/
theorem pellPow_strictMono {d x₁ y₁ : Int} (hd : 0 < d) (hx : 1 < x₁) (hy : 0 < y₁)
    {m n : Nat} (h : m < n) : (pellPow d x₁ y₁ m).2 < (pellPow d x₁ y₁ n).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h1 := (pellPow_growth hd hx hy n).2.2.2
    by_cases h2 : m = n
    · subst h2; exact h1
    · have := ih (by omega); omega

/-! ## Square discriminants -/

/-- When `d = m²` with `m ≠ 0`, the only solutions are `(±1, 0)`. -/
theorem pell_square_trivial {m x y : Int} (hm : m ≠ 0) (h : pellNorm (m * m) x y = 1) :
    y = 0 ∧ (x = 1 ∨ x = -1) := by
  have h1 : (x - m * y) * (x + m * y) = 1 := by simp only [pellNorm] at h; grind
  have h2 : m * y = 0 := by
    rcases int_mul_eq_one h1 with h3 | h3 <;> omega
  have hy : y = 0 := (Int.mul_eq_zero.mp h2).resolve_left hm
  subst hy
  refine ⟨rfl, ?_⟩
  rw [Int.mul_zero] at h1
  rcases int_mul_eq_one h1 with h3 | h3 <;> omega

/-- The hypothesis `m ≠ 0` is needed: for `d = 0` every `y` gives a solution. -/
theorem pell_zero (y : Int) : pellNorm (0 * 0) 1 y = 1 := by simp [pellNorm]

/-! ## Universal obstructions for the negative equation -/

/-- **Obstruction 1**: no solution when `4 ∣ d`. -/
theorem no_negative_pell_of_four_dvd {d : Int} (hd : 4 ∣ d) (x y : Int) :
    pellNorm d x y ≠ -1 := by
  intro h
  obtain ⟨c, hc⟩ := hd
  have h1 := sq_mod_four x
  have h2 : pellNorm d x y = x * x - 4 * (c * (y * y)) := by
    simp only [pellNorm, hc, Int.mul_assoc]
  omega

/-- **Obstruction 2**: no solution when a prime `q ≡ 3 (mod 4)` divides `d`. The proof reads
`x² ≡ -1 (mod q)` and applies the first supplementary law. -/
theorem no_negative_pell_of_prime {q : Nat} (hq : Prime q) (h3 : q % 4 = 3) {d : Int}
    (hd : (q : Int) ∣ d) (x y : Int) : pellNorm d x y ≠ -1 := by
  intro h
  obtain ⟨c, hc⟩ := hd
  have h1 : Cong q (x * x) (-1) := ⟨c * (y * y), by
    simp only [pellNorm, hc] at h; grind⟩
  have := (neg_one_square_iff hq (by omega)).mp ⟨x, h1⟩
  omega

/-- No solution for a perfect square `d = m²` other than `d = 1`. -/
theorem no_negative_pell_of_square {m x y : Int} (h : pellNorm (m * m) x y = -1) :
    m * m = 1 := by
  have h1 : (m * y - x) * (m * y + x) = 1 := by simp only [pellNorm] at h; grind
  have h2 : m * y = 1 ∨ m * y = -1 := by
    rcases int_mul_eq_one h1 with h3 | h3 <;> omega
  rcases h2 with h2 | h2
  · rcases int_mul_eq_one h2 with h3 | h3 <;> rw [h3.1] <;> rfl
  · have h4 : m * (-y) = 1 := by rw [Int.mul_neg, h2]; rfl
    rcases int_mul_eq_one h4 with h3 | h3 <;> rw [h3.1] <;> rfl

/-! ## The structure of all solutions -/

theorem lt_of_sq_lt {a b : Int} (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_cases h1 : a < b
  · exact h1
  · have := Int.mul_self_le_mul_self hb (show b ≤ a by omega); omega

theorem le_of_sq_le {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases h1 : a ≤ b
  · exact h1
  · have := Int.mul_self_lt_mul_self hb (show b < a by omega); omega

/-- `(x₁, y₁)` is a solution with `x₁ > 0`, `y₁ > 0` and no solution has `0 < y < y₁`. -/
def Fundamental (d x₁ y₁ : Int) : Prop :=
  0 < x₁ ∧ 0 < y₁ ∧ pellNorm d x₁ y₁ = 1 ∧
    ∀ x y, 0 < y → y < y₁ → pellNorm d x y ≠ 1

/-- The same notion for the negative equation. -/
def FundamentalNeg (d u v : Int) : Prop :=
  0 < u ∧ 0 < v ∧ pellNorm d u v = -1 ∧ ∀ x y, 0 < y → y < v → pellNorm d x y ≠ -1

theorem fundamental_x {d x₁ y₁ : Int} (hd : 0 < d) (h : Fundamental d x₁ y₁) : 1 < x₁ := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have h4 := Int.mul_pos hd (Int.mul_pos h2 h2)
  by_cases h5 : x₁ = 1
  · subst h5; simp only [pellNorm] at h3; omega
  · omega

/-- **Structure theorem**: every solution with `x > 0`, `y ≥ 0` is a power of the fundamental
solution. -/
theorem solutions_are_powers {d x₁ y₁ : Int} (hd : 0 < d) (h : Fundamental d x₁ y₁)
    (k : Nat) (x y : Int) (hk : y ≤ k) (hx : 0 < x) (hy : 0 ≤ y) (hxy : pellNorm d x y = 1) :
    ∃ n, pellPow d x₁ y₁ n = (x, y) := by
  have hx1 := fundamental_x hd h
  obtain ⟨-, hy1, hn1, hmin⟩ := h
  have hzero : ∀ x : Int, 0 < x → pellNorm d x 0 = 1 → x = 1 := by
    intro x hx h
    simp only [pellNorm, Int.mul_zero, Int.sub_zero] at h
    rcases int_mul_eq_one h with h1 | h1 <;> omega
  induction k generalizing x y with
  | zero =>
    have hy0 : y = 0 := by omega
    subst hy0
    exact ⟨0, by rw [hzero x hx hxy]; rfl⟩
  | succ k ih =>
    by_cases hy0 : y = 0
    · subst hy0; exact ⟨0, by rw [hzero x hx hxy]; rfl⟩
    · have hge : y₁ ≤ y := by
        by_cases h1 : y₁ ≤ y
        · exact h1
        · exact absurd hxy (hmin x y (by omega) (by omega))
      -- divide by the fundamental solution
      have hconj := brahmagupta_conj d x y x₁ y₁
      rw [hxy, hn1, Int.mul_one] at hconj
      have hprod := Int.mul_pos hd (Int.mul_pos (show 0 < y by omega) hy1)
      have hX : 0 < x * x₁ - d * y * y₁ := by
        have : d * y * y₁ < x * x₁ := by
          refine lt_of_sq_lt (Int.mul_nonneg (by omega) (by omega)) ?_
          have e1 := Int.mul_pos hd (Int.mul_pos (show 0 < y by omega) (show 0 < y by omega))
          have e2 := Int.mul_pos hd (Int.mul_pos hy1 hy1)
          have e3 : (x * x₁) * (x * x₁) = (1 + d * (y * y)) * (1 + d * (y₁ * y₁)) := by
            simp only [pellNorm] at hxy hn1; grind
          have e4 : (d * y * y₁) * (d * y * y₁) = (d * (y * y)) * (d * (y₁ * y₁)) := by grind
          rw [e3, e4]; grind
        omega
      have hY : 0 ≤ y * x₁ - x * y₁ := by
        have : x * y₁ ≤ y * x₁ := by
          refine le_of_sq_le (Int.mul_nonneg (by omega) (by omega)) ?_
          have e1 : (y * x₁) * (y * x₁) - (x * y₁) * (x * y₁) = y * y - y₁ * y₁ := by
            simp only [pellNorm] at hxy hn1; grind
          have := Int.mul_self_le_mul_self (Int.le_of_lt hy1) hge
          omega
        omega
      obtain ⟨X, hXd⟩ : ∃ X, X = x * x₁ - d * y * y₁ := ⟨_, rfl⟩
      obtain ⟨Y, hYd⟩ : ∃ Y, Y = y * x₁ - x * y₁ := ⟨_, rfl⟩
      rw [← hXd, ← hYd] at hconj
      rw [← hXd] at hX; rw [← hYd] at hY
      have ex : x = x₁ * X + d * y₁ * Y := by
        rw [hXd, hYd]; simp only [pellNorm] at hn1; grind
      have ey : y = x₁ * Y + y₁ * X := by
        rw [hXd, hYd]; simp only [pellNorm] at hn1; grind
      have hlt : Y < y := by
        have h1 := Int.mul_pos hy1 hX
        have h2 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ x₁ by omega) hY
        omega
      obtain ⟨n, hn⟩ := ih X Y (by omega) hX hY hconj
      exact ⟨n + 1, by rw [pellPow, hn]; simp only; rw [← ex, ← ey]⟩

/-- **Squaring the least negative solution gives the least positive solution.** -/
theorem fundamental_of_negative {d u v : Int} (hd : 1 < d) (h : FundamentalNeg d u v) :
    Fundamental d (u * u + d * (v * v)) (2 * (u * v)) := by
  obtain ⟨hu, hv, hn, hmin⟩ := h
  have hvv := Int.mul_pos hv hv
  have huu := Int.mul_pos hu hu
  have hdv := Int.mul_pos (show 0 < d by omega) hvv
  have hsq := negative_square hn
  refine ⟨by omega, by have := Int.mul_pos hu hv; omega, hsq, ?_⟩
  intro x' y hy hlt hxy'
  -- replace x' by its absolute value
  obtain ⟨x, hx, hxy⟩ : ∃ x : Int, 0 ≤ x ∧ pellNorm d x y = 1 :=
    ⟨x'.natAbs, by omega, by
      simp only [pellNorm] at hxy' ⊢; rw [Int.natAbs_mul_self']; exact hxy'⟩
  have hyy := Int.mul_pos hy hy
  have hdy := Int.mul_pos (show 0 < d by omega) hyy
  have hx1 : 1 < x := by
    by_cases h1 : x = 0
    · subst h1; simp only [pellNorm] at hxy; omega
    · by_cases h2 : x = 1
      · subst h2; simp only [pellNorm] at hxy; omega
      · omega
  have huv : u * u = d * (v * v) - 1 := by simp only [pellNorm] at hn; omega
  have hxx : x * x = d * (y * y) + 1 := by simp only [pellNorm] at hxy; omega
  -- `x < 2 d v² - 1`
  have hxlt : x < 2 * (d * (v * v)) - 1 := by
    refine lt_of_sq_lt (by omega) ?_
    have h1 : (2 * (d * (v * v)) - 1) * (2 * (d * (v * v)) - 1) =
        d * ((2 * (u * v)) * (2 * (u * v))) + 1 := by
      have : (u * v) * (u * v) = (d * (v * v) - 1) * (v * v) := by rw [← huv]; grind
      grind
    have h2 := Int.mul_self_lt_mul_self (Int.le_of_lt hy) hlt
    have h3 := Int.mul_lt_mul_of_pos_left h2 (show 0 < d by omega)
    omega
  have hneg : pellNorm d (x * u - d * y * v) (y * u - x * v) = -1 := by
    rw [brahmagupta_conj, hxy, hn]; rfl
  -- `|y u - x v| < v`
  have hup : y * u < (x + 1) * v := by
    refine lt_of_sq_lt (Int.mul_nonneg (by omega) (by omega)) ?_
    refine Int.lt_of_mul_lt_mul_left (a := d) ?_ (by omega)
    have e1 : d * ((y * u) * (y * u)) = (x + 1) * ((x - 1) * (d * (v * v) - 1)) := by
      rw [← huv]; grind
    have e2 : d * (((x + 1) * v) * ((x + 1) * v)) = (x + 1) * ((x + 1) * (d * (v * v))) := by
      grind
    rw [e1, e2]
    refine Int.mul_lt_mul_of_pos_left ?_ (by omega)
    grind
  have hdown : (x - 1) * v < y * u := by
    refine lt_of_sq_lt (Int.mul_nonneg (by omega) (by omega)) ?_
    refine Int.lt_of_mul_lt_mul_left (a := d) ?_ (by omega)
    have e1 : d * ((y * u) * (y * u)) = (x - 1) * ((x + 1) * (d * (v * v) - 1)) := by
      rw [← huv]; grind
    have e2 : d * (((x - 1) * v) * ((x - 1) * v)) = (x - 1) * ((x - 1) * (d * (v * v))) := by
      grind
    rw [e1, e2]
    refine Int.mul_lt_mul_of_pos_left ?_ (by omega)
    grind
  have hb : y * u - x * v < v ∧ -(y * u - x * v) < v := by
    rw [Int.add_mul] at hup; rw [Int.sub_mul] at hdown; omega
  generalize y * u - x * v = Y at hneg hb
  generalize x * u - d * y * v = X at hneg
  by_cases h0 : Y = 0
  · subst h0
    have := int_sq_nonneg X
    simp only [pellNorm] at hneg; omega
  · by_cases h1 : 0 < Y
    · exact hmin X Y h1 hb.1 hneg
    · exact hmin X (-Y) (by omega) hb.2 (by
        simp only [pellNorm, Int.neg_mul_neg] at hneg ⊢; exact hneg)

/-- Powers of the square are the even powers. -/
theorem pellPow_square (d u v : Int) (n : Nat) :
    pellPow d (u * u + d * (v * v)) (2 * (u * v)) n = pellPow d u v (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [pellPow, ih]
    congr 1 <;> grind

/-- **Structure of the negative equation**: its positive solutions are the odd powers of the
least one. -/
theorem negative_solutions_are_odd_powers {d u v x y : Int} (hd : 1 < d)
    (h : FundamentalNeg d u v) (hx : 0 < x) (hy : 0 < y) (hxy : pellNorm d x y = -1) :
    ∃ n, pellPow d u v (2 * n + 1) = (x, y) := by
  have hf := fundamental_of_negative hd h
  obtain ⟨hu, hv, hn, -⟩ := h
  have h1 := Int.mul_pos hu hx
  have h2 := Int.mul_pos (Int.mul_pos (show 0 < d by omega) hv) hy
  have h3 := Int.mul_pos hu hy
  have h4 := Int.mul_pos hv hx
  have h5 : pellNorm d (u * x + d * v * y) (u * y + v * x) = 1 := by
    rw [brahmagupta, hn, hxy]; rfl
  obtain ⟨n, hpow⟩ := solutions_are_powers (by omega) hf (u * y + v * x).toNat _ _
    (by omega) (by omega) (by omega) h5
  rw [pellPow_square] at hpow
  match n, hpow with
  | 0, hpow =>
    exfalso
    have := congrArg Prod.snd hpow
    simp only [pellPow] at this; omega
  | n + 1, hpow =>
    refine ⟨n, ?_⟩
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, pellPow] at hpow
    generalize pellPow d u v (2 * n + 1) = z at hpow ⊢
    obtain ⟨a, b⟩ := z
    have e1 : u * a + d * v * b = u * x + d * v * y := congrArg Prod.fst hpow
    have e2 : u * b + v * a = u * y + v * x := congrArg Prod.snd hpow
    -- multiply by the conjugate `(u, -v)`, whose norm is `-1`
    have e3 : a * pellNorm d u v = x * pellNorm d u v := by
      have l : ∀ s t : Int, s * pellNorm d u v =
          u * (u * s + d * v * t) - d * v * (u * t + v * s) := by
        intro s t; simp only [pellNorm]; grind
      rw [l a b, l x y, e1, e2]
    have e4 : b * pellNorm d u v = y * pellNorm d u v := by
      have l : ∀ s t : Int, t * pellNorm d u v =
          u * (u * t + v * s) - v * (u * s + d * v * t) := by
        intro s t; simp only [pellNorm]; grind
      rw [l a b, l x y, e1, e2]
    rw [hn] at e3 e4
    congr 1 <;> omega

/-- A solvable negative equation has a least solution. -/
theorem exists_fundamentalNeg {d x y : Int} (hd : 1 < d) (h : pellNorm d x y = -1) :
    ∃ u v, FundamentalNeg d u v := by
  have hy : y ≠ 0 := by
    intro h0; subst h0
    have := int_sq_nonneg x
    simp only [pellNorm] at h; omega
  obtain ⟨n, ⟨hn0, z, hz⟩, hleast⟩ := exists_least
    (P := fun n : Nat => 0 < n ∧ ∃ z : Int, pellNorm d z n = -1)
    ⟨y.natAbs, by omega, x, by simp only [pellNorm] at h ⊢; rw [Int.natAbs_mul_self']; exact h⟩
  have hz0 : z ≠ 0 := by
    intro h0; subst h0
    have h1 := Int.mul_pos (show (0 : Int) < n by omega) (show (0 : Int) < n by omega)
    have h2 := Int.mul_lt_mul_of_pos_right hd h1
    simp only [pellNorm] at hz; omega
  refine ⟨z.natAbs, n, by omega, by omega, ?_, ?_⟩
  · simp only [pellNorm] at hz ⊢; rw [Int.natAbs_mul_self']; exact hz
  · intro a b hb1 hb2 hab
    refine hleast b.toNat (by omega) ⟨by omega, a, ?_⟩
    rw [Int.toNat_of_nonneg (by omega)]; exact hab

/-! ## A kernel scan for minimality -/

/-- Checks that `t` lies strictly between two consecutive squares. -/
def betweenSquares (m t : Nat) : Bool := decide (m * m < t) && decide (t < (m + 1) * (m + 1))

theorem not_square_of_between {m t : Nat} (h : betweenSquares m t = true) (x : Int) :
    x * x ≠ (t : Int) := by
  simp only [betweenSquares, Bool.and_eq_true, decide_eq_true_eq] at h
  intro hx
  have h1 : x.natAbs * x.natAbs = t := by
    have := Int.natAbs_mul_self' x; omega
  have h2 : m < x.natAbs := by
    by_cases h2 : m < x.natAbs
    · exact h2
    · have := Nat.mul_le_mul (show x.natAbs ≤ m by omega) (show x.natAbs ≤ m by omega); omega
  have := Nat.mul_le_mul (show m + 1 ≤ x.natAbs by omega) (show m + 1 ≤ x.natAbs by omega)
  omega

/-- Advances `m` by at most `fuel` while `(m+1)² ≤ t`. -/
def advance (t : Nat) : Nat → Nat → Nat
  | 0, m => m
  | fuel + 1, m => if (m + 1) * (m + 1) ≤ t then advance t fuel (m + 1) else m

/-- Checks that `f y` is not a square for `y = y₀, ..., y₀ + n - 1`, moving a running root. -/
def scan (f : Nat → Nat) (fuel : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, y, m =>
    let m' := advance (f y) fuel m
    betweenSquares m' (f y) && scan f fuel n (y + 1) m'

theorem scan_spec {f : Nat → Nat} {fuel : Nat} (n y m : Nat) (h : scan f fuel n y m = true) :
    ∀ z, y ≤ z → z < y + n → ∀ x : Int, x * x ≠ (f z : Int) := by
  induction n generalizing y m with
  | zero => intro z h1 h2; omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    intro z h1 h2
    by_cases hz : z = y
    · subst hz; exact not_square_of_between h.1
    · exact ih _ _ h.2 z (by omega) (by omega)

/-- Certificate of a fundamental solution of the positive equation. -/
def checkFundamental (d x y : Nat) : Bool :=
  decide (0 < x) && decide (0 < y) && decide (x * x = d * (y * y) + 1) &&
    scan (fun z => d * (z * z) + 1) (d + 1) (y - 1) 1 0

/-- Certificate of a fundamental solution of the negative equation. -/
def checkFundamentalNeg (d x y : Nat) : Bool :=
  decide (0 < x) && decide (0 < y) && decide (x * x + 1 = d * (y * y)) &&
    scan (fun z => d * (z * z) - 1) (d + 1) (y - 1) 1 0

theorem checkFundamental_sound {d x y : Nat} (h : checkFundamental d x y = true) :
    Fundamental d x y := by
  simp only [checkFundamental, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have : ((x * x : Nat) : Int) = ((d * (y * y) + 1 : Nat) : Int) := by rw [h3]
    simp only [Int.natCast_mul, Int.natCast_add] at this
    simp only [pellNorm]; omega
  · intro a b hb1 hb2 hab
    refine scan_spec _ _ _ h4 b.toNat (by omega) (by omega) a ?_
    simp only [Int.natCast_mul, Int.natCast_add, Int.toNat_of_nonneg (Int.le_of_lt hb1)]
    simp only [pellNorm] at hab; omega

theorem checkFundamentalNeg_sound {d x y : Nat} (h : checkFundamentalNeg d x y = true) :
    FundamentalNeg d x y := by
  simp only [checkFundamentalNeg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have : ((x * x + 1 : Nat) : Int) = ((d * (y * y) : Nat) : Int) := by rw [h3]
    simp only [Int.natCast_mul, Int.natCast_add] at this
    simp only [pellNorm]; omega
  · intro a b hb1 hb2 hab
    refine scan_spec _ _ _ h4 b.toNat (by omega) (by omega) a ?_
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0; omega
      · exact h0
    have hb : 0 < d * (b.toNat * b.toNat) :=
      Nat.mul_pos hd (Nat.mul_pos (by omega) (by omega))
    have e : ((d * (b.toNat * b.toNat) - 1 : Nat) : Int) = d * (b * b) - 1 := by
      have e1 : ((d * (b.toNat * b.toNat) : Nat) : Int) = d * (b * b) := by
        simp only [Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt hb1)]
      omega
    rw [e]; simp only [pellNorm] at hab; omega

/-! ## Certified fundamental solutions -/

theorem neg_2 : FundamentalNeg 2 1 1 := checkFundamentalNeg_sound (d := 2) (by decide +kernel)
theorem neg_5 : FundamentalNeg 5 2 1 := checkFundamentalNeg_sound (d := 5) (by decide +kernel)
theorem neg_10 : FundamentalNeg 10 3 1 := checkFundamentalNeg_sound (d := 10) (by decide +kernel)
theorem neg_13 : FundamentalNeg 13 18 5 := checkFundamentalNeg_sound (d := 13) (by decide +kernel)
theorem neg_17 : FundamentalNeg 17 4 1 := checkFundamentalNeg_sound (d := 17) (by decide +kernel)
theorem neg_29 : FundamentalNeg 29 70 13 := checkFundamentalNeg_sound (d := 29) (by decide +kernel)
theorem neg_41 : FundamentalNeg 41 32 5 := checkFundamentalNeg_sound (d := 41) (by decide +kernel)
theorem neg_53 : FundamentalNeg 53 182 25 :=
  checkFundamentalNeg_sound (d := 53) (by decide +kernel)

/-- `29718² - 61 · 3805² = -1`, and no smaller positive `y` works. -/
theorem neg_61 : FundamentalNeg 61 29718 3805 :=
  checkFundamentalNeg_sound (d := 61) (by decide +kernel)

theorem pos_2 : Fundamental 2 3 2 := fundamental_of_negative (by decide) neg_2
theorem pos_3 : Fundamental 3 2 1 := checkFundamental_sound (d := 3) (by decide +kernel)
theorem pos_5 : Fundamental 5 9 4 := fundamental_of_negative (by decide) neg_5
theorem pos_6 : Fundamental 6 5 2 := checkFundamental_sound (d := 6) (by decide +kernel)
theorem pos_7 : Fundamental 7 8 3 := checkFundamental_sound (d := 7) (by decide +kernel)
theorem pos_10 : Fundamental 10 19 6 := fundamental_of_negative (by decide) neg_10
theorem pos_11 : Fundamental 11 10 3 := checkFundamental_sound (d := 11) (by decide +kernel)
theorem pos_13 : Fundamental 13 649 180 := fundamental_of_negative (by decide) neg_13
theorem pos_14 : Fundamental 14 15 4 := checkFundamental_sound (d := 14) (by decide +kernel)
theorem pos_17 : Fundamental 17 33 8 := fundamental_of_negative (by decide) neg_17
theorem pos_19 : Fundamental 19 170 39 := checkFundamental_sound (d := 19) (by decide +kernel)
theorem pos_21 : Fundamental 21 55 12 := checkFundamental_sound (d := 21) (by decide +kernel)
theorem pos_29 : Fundamental 29 9801 1820 := fundamental_of_negative (by decide) neg_29
theorem pos_34 : Fundamental 34 35 6 := checkFundamental_sound (d := 34) (by decide +kernel)
theorem pos_41 : Fundamental 41 2049 320 := fundamental_of_negative (by decide) neg_41
theorem pos_46 : Fundamental 46 24335 3588 :=
  checkFundamental_sound (d := 46) (by decide +kernel)
theorem pos_53 : Fundamental 53 66249 9100 := fundamental_of_negative (by decide) neg_53

/-- `1766319049² - 61 · 226153980² = 1`, and no smaller positive `y` works. The proof squares
the negative solution and never searches up to `y`. -/
theorem pos_61 : Fundamental 61 1766319049 226153980 :=
  fundamental_of_negative (by decide) neg_61

/-- All positive solutions for `d = 61` are powers of the certified one. -/
theorem solutions_61 (x y : Int) (hx : 0 < x) (hy : 0 ≤ y) (h : pellNorm 61 x y = 1) :
    ∃ n, pellPow 61 1766319049 226153980 n = (x, y) :=
  solutions_are_powers (by decide) pos_61 y.toNat x y (by omega) hx hy h

/-! ## The two obstructions are not the whole story -/

/-- `d = 34 = 2 · 17` passes both obstruction tests, yet `x² - 34 y² = -1` has no solution. -/
theorem no_negative_pell_34 (x y : Int) : pellNorm 34 x y ≠ -1 := by
  intro h
  obtain ⟨u, v, huv⟩ := exists_fundamentalNeg (by decide) h
  have h1 := fundamental_of_negative (by decide) huv
  obtain ⟨hu, hv, hn, -⟩ := huv
  have h2 : 2 * (u * v) = 6 := by
    have h3 : ¬ 6 < 2 * (u * v) := fun hlt => h1.2.2.2 35 6 (by decide) hlt (by decide)
    have h4 : ¬ 2 * (u * v) < 6 := fun hlt => pos_34.2.2.2 _ _ h1.2.1 hlt h1.2.2.1
    omega
  have hv3 : v ≤ 3 := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (show 0 ≤ v by omega); omega
  have hu3 : u ≤ 3 := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ v by omega) (show 0 ≤ u by omega); omega
  have hvc : v = 1 ∨ v = 2 ∨ v = 3 := by omega
  have huc : u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases hvc with rfl | rfl | rfl <;> rcases huc with rfl | rfl | rfl <;>
    exact absurd hn (by decide)

theorem not_four_dvd_34 : ¬ (4 : Int) ∣ 34 := by decide

theorem no_three_mod_four_prime_34 (q : Nat) (hq : Prime q) (h : q ∣ 34) : q % 4 ≠ 3 := by
  have hle := Nat.le_of_dvd (by decide) h
  have hall : ∀ q, q < 35 → q ∣ 34 → q % 4 ≠ 3 := by decide
  have := hq.pos
  exact hall q (by omega) h

/-! ## Infinite families -/

theorem family_sq_add_one (n : Int) : pellNorm (n * n + 1) n 1 = -1 := by
  simp only [pellNorm]; omega

theorem family_sq_sub_one (n : Int) : pellNorm (n * n - 1) n 1 = 1 := by
  simp only [pellNorm]; omega

theorem family_sq_add_two (n : Int) : pellNorm (n * n + 2) (n * n + 1) n = 1 := by
  simp only [pellNorm]; grind

theorem family_sq_sub_two (n : Int) : pellNorm (n * n - 2) (n * n - 1) n = 1 := by
  simp only [pellNorm]; grind

theorem family_pronic (n : Int) : pellNorm (n * n + n) (2 * n + 1) 2 = 1 := by
  simp only [pellNorm]; grind

/-! ## The bridge to continued fractions -/

/-- The convergent after `k + 1` periods of `√d` is the `(k+1)`-st power of the first one. -/
theorem periods_are_powers {d a₀ : Int} {w : List Int} (h : SqrtPeriod d a₀ w) (k : Nat) :
    pellPow d (periodNumer a₀ w) (periodDenom a₀ w) (k + 1) =
      ((mat (periods a₀ w k)).a, (mat (periods a₀ w k)).c) := by
  induction k with
  | zero =>
    simp only [pellPow, periods]
    rw [show (mat (a₀ :: w)).a = periodNumer a₀ w from rfl,
      show (mat (a₀ :: w)).c = periodDenom a₀ w from rfl]
    simp
  | succ k ih =>
    rw [pellPow, ih, periods_succ h]
    simp only [M2.mul]
    congr 1; grind

/-- The period convergent solves the equation with sign `(-1)^(period length)`. -/
theorem period_pell {d a₀ : Int} {w : List Int} (h : SqrtPeriod d a₀ w) :
    pellNorm d (periodNumer a₀ w) (periodDenom a₀ w) = (-1) ^ (w.length + 1) :=
  palindrome_pell h

theorem mat_positive {w : List Int} (h : ∀ t ∈ w, 1 ≤ t) : 1 ≤ (mat w).a ∧ 0 ≤ (mat w).c := by
  induction w with
  | nil => exact ⟨Int.le_refl 1, Int.le_refl 0⟩
  | cons t w ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (by simp [hx])
    have h3 := Int.mul_le_mul_of_nonneg_right (h t (by simp)) (show 0 ≤ (mat w).a by omega)
    simp only [mat, M2.mul, step]; omega

/-- **Solvability below 200**: every nonsquare `d < 200` has a solution with `y > 0`. -/
theorem pell_solvable_below_200 {d : Nat} (hd : d < 200) (hn : isqrt d d * isqrt d d ≠ d) :
    ∃ x y : Int, 0 < y ∧ pellNorm d x y = 1 := by
  have h := List.all_eq_true.mp periodCheck_below_200 d (List.mem_range.mpr hd)
  simp only [periodCheck, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h.resolve_left hn
  have h3 := (mat_positive (w := sqrtInterior d) fun t ht => by
    simpa using List.all_eq_true.mp h2 t ht).1
  have h4 : periodDenom (isqrt d d) (sqrtInterior d) = (mat (sqrtInterior d)).a := by
    simp only [periodDenom, mat, M2.mul, step]; omega
  have h5 := period_pell h1
  rw [← h4] at h3
  generalize periodNumer (isqrt d d) (sqrtInterior d) = x at h5
  generalize periodDenom (isqrt d d) (sqrtInterior d) = y at h5 h3
  rcases neg_one_pow_cases ((sqrtInterior d).length + 1) with h6 | h6 <;> rw [h6] at h5
  · exact ⟨x, y, by omega, h5⟩
  · refine ⟨x * x + d * (y * y), 2 * ((x.natAbs : Int) * y), ?_, ?_⟩
    · have hx : x ≠ 0 := by
        intro h0
        subst h0
        have h7 : (d : Int) * (y * y) = 1 := by simp only [pellNorm] at h5; omega
        rcases int_mul_eq_one h7 with h8 | h8
        · have h9 : d = 1 := by omega
          subst h9; exact hn (by decide)
        · omega
      have := Int.mul_pos (show (0 : Int) < x.natAbs by omega) (show 0 < y by omega)
      omega
    · have h7 : pellNorm d (x.natAbs : Int) y = -1 := by
        simp only [pellNorm] at h5 ⊢; rw [Int.natAbs_mul_self']; exact h5
      have h8 := negative_square h7
      rw [Int.natAbs_mul_self'] at h8; exact h8

/-- The period of `√61` has odd length `11` and yields the negative solution. -/
theorem period_61 : SqrtPeriod 61 7 [1, 4, 3, 1, 2, 2, 1, 3, 4, 1] ∧
    periodNumer 7 [1, 4, 3, 1, 2, 2, 1, 3, 4, 1] = 29718 ∧
    periodDenom 7 [1, 4, 3, 1, 2, 2, 1, 3, 4, 1] = 3805 := by decide +kernel

end DiophantineReciprocity
