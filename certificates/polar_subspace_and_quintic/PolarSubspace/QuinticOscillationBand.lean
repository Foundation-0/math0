import PolarSubspace.Sum

/-!
# A quintic map with an invariant band

`f(x) = 3.4445 x - 4.7750 x³ + 2.0315 x⁵` on the rationals, studied without derivatives.

* `f` maps `[17/25, 57/50]` strictly into itself.
* On `[868/1000, 869/1000]` the slope between any two points is below `-3/2`. The sign of `f(x) - x`
  changes there exactly once. The crossing point is irrational: zero is the only rational fixed point.
* No rational orbit settles in that bracket, and no orbit in the band settles at one.
* From `13/10` on, every orbit grows without bound.
-/

namespace PolarSubspace

/-- The quintic map. -/
def f (x : Rat) : Rat := 34445 / 10000 * x - 47750 / 10000 * x ^ 3 + 20315 / 10000 * x ^ 5

/-- `n` applications of a map. -/
def iter (g : Rat → Rat) : Nat → Rat → Rat
  | 0, x => x
  | n + 1, x => g (iter g n x)

theorem iter_add (g : Rat → Rat) (m : Nat) (x : Rat) :
    ∀ n, iter g (m + n) x = iter g n (iter g m x)
  | 0 => rfl
  | n + 1 => by
      show g (iter g (m + n) x) = g (iter g n (iter g m x))
      rw [iter_add g m x n]

theorem mul_le_mul {a b c d : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 := Rat.mul_nonneg (show 0 ≤ b - a by grind) hc
  have h2 := Rat.mul_nonneg (show 0 ≤ b by grind) (show 0 ≤ d - c by grind)
  grind

theorem pow_nonneg {x : Rat} (h : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by grind
  | n + 1 => by rw [Rat.pow_succ]; exact Rat.mul_nonneg (pow_nonneg h n) h

/-- One is not a fixed point. -/
theorem f_one : f 1 = 701 / 1000 ∧ f 1 ≠ 1 := by
  have : f 1 = 701 / 1000 := by unfold f; grind
  exact ⟨this, by rw [this]; grind⟩

/-! ## Slopes -/

/-- The slope `(f y - f x) / (y - x)` as a polynomial. -/
def slope (x y : Rat) : Rat :=
  34445 / 10000 - 47750 / 10000 * (x * x + x * y + y * y) +
    20315 / 10000 * (x * x * (x * x) + x * x * (x * y) + x * y * (x * y) + x * y * (y * y) +
      y * y * (y * y))

theorem f_sub (x y : Rat) : f y - f x = (y - x) * slope x y := by unfold f slope; grind

theorem slope_le {l u x y : Rat} (hl : 0 ≤ l) (hx : l ≤ x ∧ x ≤ u) (hy : l ≤ y ∧ y ≤ u) :
    slope x y ≤ 34445 / 10000 - 3 * (47750 / 10000) * (l * l) +
      5 * (20315 / 10000) * (u * u * (u * u)) := by
  have p : ∀ {a b : Rat}, l ≤ a ∧ a ≤ u → l ≤ b ∧ b ≤ u →
      l * l ≤ a * b ∧ 0 ≤ a * b ∧ a * b ≤ u * u := fun ha hb =>
    ⟨mul_le_mul hl ha.1 hl hb.1, Rat.mul_nonneg (by grind) (by grind),
      mul_le_mul (by grind) ha.2 (by grind) hb.2⟩
  have xx := p hx hx; have xy := p hx hy; have yy := p hy hy
  have q1 := mul_le_mul xx.2.1 xx.2.2 xx.2.1 xx.2.2
  have q2 := mul_le_mul xx.2.1 xx.2.2 xy.2.1 xy.2.2
  have q3 := mul_le_mul xy.2.1 xy.2.2 xy.2.1 xy.2.2
  have q4 := mul_le_mul xy.2.1 xy.2.2 yy.2.1 yy.2.2
  have q5 := mul_le_mul yy.2.1 yy.2.2 yy.2.1 yy.2.2
  have h1 := xx.1; have h2 := xy.1; have h3 := yy.1
  unfold slope
  generalize x * x * (x * x) = a1 at *
  generalize x * x * (x * y) = a2 at *
  generalize x * y * (x * y) = a3 at *
  generalize x * y * (y * y) = a4 at *
  generalize y * y * (y * y) = a5 at *
  generalize u * u * (u * u) = b1 at *
  generalize x * x = c1 at *
  generalize x * y = c2 at *
  generalize y * y = c3 at *
  generalize l * l = c4 at *
  grind

/-- The narrow bracket around the crossing point. -/
def InBracket (x : Rat) : Prop := 868 / 1000 ≤ x ∧ x ≤ 869 / 1000

/-- On the narrow bracket every slope is below `-3/2`. -/
theorem slope_lt {x y : Rat} (hx : InBracket x) (hy : InBracket y) : slope x y < -3 / 2 := by
  have := slope_le (by grind) hx hy
  grind

theorem slope_div {x y : Rat} (h : x ≠ y) : (f y - f x) / (y - x) = slope x y := by
  have h1 : y - x ≠ 0 := by grind
  rw [f_sub]; grind

/-- The same as a quotient of differences. -/
theorem quotient_lt {x y : Rat} (hx : InBracket x) (hy : InBracket y) (h : x ≠ y) :
    (f y - f x) / (y - x) < -3 / 2 := by rw [slope_div h]; exact slope_lt hx hy

/-- On the wider interval `[86/100, 87/100]` every slope is below `-13/10`. -/
theorem quotient_lt_wide {x y : Rat} (hx : 86 / 100 ≤ x ∧ x ≤ 87 / 100)
    (hy : 86 / 100 ≤ y ∧ y ≤ 87 / 100) (h : x ≠ y) : (f y - f x) / (y - x) < -13 / 10 := by
  rw [slope_div h]
  have := slope_le (by grind) hx hy
  grind

/-- Two points of the bracket are pushed apart by a factor of at least `3/2`. -/
theorem repels {x y : Rat} (hx : InBracket x) (hy : InBracket y) :
    3 / 2 * (y - x).abs ≤ (f y - f x).abs := by
  have hs := slope_lt hx hy
  have ab : ∀ z : Rat, (0 ≤ z ∧ z.abs = z) ∨ (z < 0 ∧ z.abs = -z) := fun z => by
    unfold Rat.abs; split <;> grind
  rw [f_sub]
  rcases ab (y - x) with h | h
  · have h1 := Rat.mul_nonneg h.1 (show 0 ≤ -3 / 2 - slope x y by grind)
    rcases ab ((y - x) * slope x y) with h2 | h2 <;> rw [h.2, h2.2] <;> grind
  · have h1 := Rat.mul_nonneg (show 0 ≤ -(y - x) by grind) (show 0 ≤ -3 / 2 - slope x y by grind)
    rcases ab ((y - x) * slope x y) with h2 | h2 <;> rw [h.2, h2.2] <;> grind

/-! ## The crossing point -/

/-- `f(x) - x` is positive at the left end of the bracket and negative at the right end. -/
theorem sign_change : 0 < f (868 / 1000) - 868 / 1000 ∧ f (869 / 1000) - 869 / 1000 < 0 := by
  unfold f; constructor <;> grind

/-- `f(x) - x` is strictly decreasing on the bracket, so it changes sign once. -/
theorem gap_decreasing {x y : Rat} (hx : InBracket x) (hy : InBracket y) (h : x < y) :
    f y - y < f x - x := by
  have h1 := f_sub x y
  have h2 := Rat.mul_pos (show 0 < y - x by grind) (show 0 < -(slope x y) by
    have := slope_lt hx hy; grind)
  grind

/-- At most one fixed point in the bracket. Over the rationals there is none, see `fixed_iff`. The
useful content is `gap_decreasing` with `crossing_located`. -/
theorem fixed_unique {x y : Rat} (hx : InBracket x) (hy : InBracket y) (fx : f x = x)
    (fy : f y = y) : x = y := by
  apply Classical.byContradiction; intro h
  rcases (show x < y ∨ y < x by grind) with h | h
  · have := gap_decreasing hx hy h; grind
  · have := gap_decreasing hy hx h; grind

/-- The crossing point is located to any accuracy: for every `n` there is a rational interval of
length `1/(1000 · 2ⁿ)` inside the bracket with a sign change. -/
theorem crossing_located : ∀ n : Nat, ∃ a b : Rat, 868 / 1000 ≤ a ∧ b ≤ 869 / 1000 ∧
    (b - a) * 2 ^ n = 1 / 1000 ∧ 0 < f a - a ∧ f b - b ≤ 0
  | 0 => ⟨868 / 1000, 869 / 1000, by grind, by grind, by grind, sign_change.1,
      Rat.le_of_lt sign_change.2⟩
  | n + 1 => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := crossing_located n
      have hlt : a < b := by
        apply Classical.byContradiction; intro hn
        have h6 := Rat.mul_nonneg (show 0 ≤ a - b by grind)
          (pow_nonneg (show (0 : Rat) ≤ 2 by grind) n)
        have h7 : (a - b) * 2 ^ n = -((b - a) * 2 ^ n) := by
          generalize (2 : Rat) ^ n = T; grind
        rw [h7, h3] at h6; grind
      by_cases h : 0 < f ((a + b) / 2) - (a + b) / 2
      · exact ⟨(a + b) / 2, b, by grind, h2, by rw [Rat.pow_succ]; grind, h, h5⟩
      · exact ⟨a, (a + b) / 2, h1, by grind, by rw [Rat.pow_succ]; grind, h4, by grind⟩

theorem odd_of_mul_self {k : Int} (h : k * k % 2 = 0) : k % 2 = 0 := by
  rcases Int.emod_two_eq k with h0 | h0
  · exact h0
  · rw [Int.mul_emod, h0] at h; simp at h

/-- Twice an odd integer is not the square of a rational number. -/
theorem not_square {N : Int} (hN : N % 2 = 1) (q : Rat) : q * q ≠ 2 * (N : Rat) := by
  intro h
  have hd : (q.den : Rat) ≠ 0 := natCast_ne_zero q.den_nz
  have hq : q * (q.den : Rat) = (q.num : Rat) := by
    have h1 := Rat.num_divInt_den q
    rw [Rat.divInt_eq_div] at h1
    have h2 : (((q.den : Nat) : Int) : Rat) = (q.den : Rat) := Rat.intCast_natCast _
    rw [h2] at h1
    generalize (q.den : Rat) = d at *
    generalize (q.num : Rat) = m at *
    rw [← h1]; grind
  have e : (q.num : Rat) * q.num = 2 * N * ((q.den : Rat) * q.den) := by
    rw [← hq, ← h]; grind
  have e' : q.num * q.num = 2 * N * ((q.den : Int) * q.den) := by exact_mod_cast e
  have hc := q.reduced
  generalize hm : q.num = m at *
  generalize hk : q.den = d at *
  have h1 : m % 2 = 0 := odd_of_mul_self (by rw [e', Int.mul_assoc]; omega)
  obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
  have e2 : 2 * (k * k) = N * ((d : Int) * d) := by
    have : 2 * (2 * (k * k)) = 2 * (N * ((d : Int) * d)) := by
      rw [hk] at e'; grind
    omega
  have h2 : (d : Int) % 2 = 0 := by
    apply odd_of_mul_self
    have h3 : N * ((d : Int) * d) % 2 = 0 := by omega
    rw [Int.mul_emod, hN] at h3
    omega
  have := Nat.dvd_gcd (show 2 ∣ m.natAbs by omega) (show 2 ∣ d by omega)
  rw [Nat.Coprime] at hc; rw [hc] at this; omega

/-- Zero is the only rational fixed point of `f`. The crossing point in the bracket is therefore
irrational. -/
theorem fixed_iff (x : Rat) : f x = x ↔ x = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hx
    -- with `u = x²` the equation is `c u² + b u + a - 1 = 0`, whose discriminant is not a square
    have h1 : x * (20315 / 10000 * (x * x * (x * x)) - 47750 / 10000 * (x * x) +
        24445 / 10000) = 0 := by unfold f at h; grind
    rcases Rat.mul_eq_zero.mp h1 with h2 | h2
    · exact hx h2
    · have h3 := not_square (N := 1468309) rfl (4063 * (x * x) - 4775)
      rw [show ((1468309 : Int) : Rat) = 1468309 from rfl] at h3
      grind
  · intro h; subst h; unfold f; grind

/-! ## The invariant band -/

/-- Lower bound, valid for all `x ≥ 13/20`. The proof is one identity with nonnegative terms. -/
theorem band_lower {x : Rat} (hx : 13 / 20 ≤ x) : 17 / 25 < f x := by
  have key : f x - 17 / 25 =
      3 * ((x - 21 / 20 - 147697 / 384000000) * (x - 21 / 20 - 147697 / 384000000)) +
      90005933436191 / 49152000000000000 +
      (x - 21 / 20) * (x - 21 / 20) * (27447 / 8000000 + 4026043 / 400000 * (x - 13 / 20) +
        329103 / 40000 * (x - 13 / 20) ^ 2 + 4063 / 2000 * (x - 13 / 20) ^ 3) := by
    unfold f; grind
  have hu : 0 ≤ x - 13 / 20 := by grind
  have h1 := sq_nonneg (x - 21 / 20 - 147697 / 384000000)
  have h2 := pow_nonneg hu 2
  have h3 := pow_nonneg hu 3
  have h4 := Rat.mul_nonneg (sq_nonneg (x - 21 / 20)) (show 0 ≤ 27447 / 8000000 +
    4026043 / 400000 * (x - 13 / 20) + 329103 / 40000 * (x - 13 / 20) ^ 2 +
    4063 / 2000 * (x - 13 / 20) ^ 3 by grind)
  grind

/-- Upper bound on the band. The six coefficients are the Bernstein coefficients of
`57/50 - f` on `[17/25, 57/50]`. -/
theorem band_upper {x : Rat} (h1 : 17 / 25 ≤ x) (h2 : x ≤ 57 / 50) : f x < 57 / 50 := by
  have hp : 0 ≤ x - 17 / 25 := by grind
  have hq : 0 ≤ 57 / 50 - x := by grind
  have key : (23 / 50) ^ 5 * (57 / 50 - f x) =
      36974567 / 9765625000 * (57 / 50 - x) ^ 5 +
      5 * (1884420607 / 19531250000) * ((x - 17 / 25) * (57 / 50 - x) ^ 4) +
      10 * (10161507697 / 39062500000) * ((x - 17 / 25) ^ 2 * (57 / 50 - x) ^ 3) +
      10 * (8784899053 / 19531250000) * ((x - 17 / 25) ^ 3 * (57 / 50 - x) ^ 2) +
      5 * (174572004929 / 312500000000) * ((x - 17 / 25) ^ 4 * (57 / 50 - x)) +
      235101797409 / 625000000000 * (x - 17 / 25) ^ 5 := by unfold f; grind
  have a0 := pow_nonneg hq 5
  have a1 := Rat.mul_nonneg hp (pow_nonneg hq 4)
  have a2 := Rat.mul_nonneg (pow_nonneg hp 2) (pow_nonneg hq 3)
  have a3 := Rat.mul_nonneg (pow_nonneg hp 3) (pow_nonneg hq 2)
  have a4 := Rat.mul_nonneg (pow_nonneg hp 4) hq
  have a5 := pow_nonneg hp 5
  by_cases h : x = 17 / 25
  · subst h; unfold f; grind
  · have p1 : 0 < x - 17 / 25 := by grind
    have p2 := Rat.mul_pos p1 p1
    have p3 := Rat.mul_pos (Rat.mul_pos p2 p2) p1
    have p5 : 0 < (x - 17 / 25) ^ 5 := by grind
    generalize (57 / 50 - x) ^ 5 = b0 at *
    generalize (x - 17 / 25) * (57 / 50 - x) ^ 4 = b1 at *
    generalize (x - 17 / 25) ^ 2 * (57 / 50 - x) ^ 3 = b2 at *
    generalize (x - 17 / 25) ^ 3 * (57 / 50 - x) ^ 2 = b3 at *
    generalize (x - 17 / 25) ^ 4 * (57 / 50 - x) = b4 at *
    generalize (x - 17 / 25) ^ 5 = b5 at *
    grind

/-- The band `[17/25, 57/50]`. -/
def InBand (x : Rat) : Prop := 17 / 25 ≤ x ∧ x ≤ 57 / 50

/-- `f` maps the closed band into its interior. -/
theorem band_invariant {x : Rat} (h : InBand x) : 17 / 25 < f x ∧ f x < 57 / 50 :=
  ⟨band_lower (by have := h.1; grind), band_upper h.1 h.2⟩

/-- Every orbit that starts in the band stays there. -/
theorem band_orbit {x : Rat} (h : InBand x) : ∀ n, InBand (iter f n x)
  | 0 => h
  | n + 1 => by
      have := band_invariant (band_orbit h n)
      exact ⟨Rat.le_of_lt this.1, Rat.le_of_lt this.2⟩

/-- Points within `1/10` of one are sent below `9/10`. -/
theorem away_from_one {x : Rat} (h1 : 9 / 10 ≤ x) (h2 : x ≤ 11 / 10) : f x < 9 / 10 := by
  have hp : 0 ≤ x - 9 / 10 := by grind
  have hq : 0 ≤ 11 / 10 - x := by grind
  have key : (1 / 5) ^ 5 * (9 / 10 - f x) =
      16268913 / 200000000 * (11 / 10 - x) ^ 5 +
      5 * (28224227 / 200000000) * ((x - 9 / 10) * (11 / 10 - x) ^ 4) +
      10 * (38645833 / 200000000) * ((x - 9 / 10) ^ 2 * (11 / 10 - x) ^ 3) +
      10 * (45664907 / 200000000) * ((x - 9 / 10) ^ 3 * (11 / 10 - x) ^ 2) +
      5 * (46827553 / 200000000) * ((x - 9 / 10) ^ 4 * (11 / 10 - x)) +
      38964787 / 200000000 * (x - 9 / 10) ^ 5 := by unfold f; grind
  have a0 := pow_nonneg hq 5
  have a1 := Rat.mul_nonneg hp (pow_nonneg hq 4)
  have a2 := Rat.mul_nonneg (pow_nonneg hp 2) (pow_nonneg hq 3)
  have a3 := Rat.mul_nonneg (pow_nonneg hp 3) (pow_nonneg hq 2)
  have a4 := Rat.mul_nonneg (pow_nonneg hp 4) hq
  by_cases h : x = 9 / 10
  · subst h; unfold f; grind
  · have p1 : 0 < x - 9 / 10 := by grind
    have p2 := Rat.mul_pos p1 p1
    have p3 := Rat.mul_pos (Rat.mul_pos p2 p2) p1
    have p5 : 0 < (x - 9 / 10) ^ 5 := by grind
    generalize (11 / 10 - x) ^ 5 = b0 at *
    generalize (x - 9 / 10) * (11 / 10 - x) ^ 4 = b1 at *
    generalize (x - 9 / 10) ^ 2 * (11 / 10 - x) ^ 3 = b2 at *
    generalize (x - 9 / 10) ^ 3 * (11 / 10 - x) ^ 2 = b3 at *
    generalize (x - 9 / 10) ^ 4 * (11 / 10 - x) = b4 at *
    generalize (x - 9 / 10) ^ 5 = b5 at *
    grind

/-- No orbit settles at one: of any two consecutive points, at least one is at distance `1/10` or
more from one. This needs no assumption on the starting point. -/
theorem never_settles_at_one (x : Rat) (n : Nat) :
    1 / 10 ≤ (iter f n x - 1).abs ∨ 1 / 10 ≤ (iter f (n + 1) x - 1).abs := by
  have ab : ∀ z : Rat, (0 ≤ z ∧ z.abs = z) ∨ (z < 0 ∧ z.abs = -z) := fun z => by
    unfold Rat.abs; split <;> grind
  by_cases h : 9 / 10 ≤ iter f n x ∧ iter f n x ≤ 11 / 10
  · right
    have h1 := away_from_one h.1 h.2
    show 1 / 10 ≤ (f (iter f n x) - 1).abs
    rcases ab (f (iter f n x) - 1) with h2 | h2 <;> rw [h2.2] <;> grind
  · left
    rcases ab (iter f n x - 1) with h2 | h2 <;> rw [h2.2] <;> grind

theorem pow_ge (n : Nat) : 1 + (n : Rat) / 2 ≤ (3 / 2 : Rat) ^ n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
      have hn : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
      have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
      rw [Rat.pow_succ, hc]; grind

/-- Every rational number is below some natural number. -/
theorem exists_nat_gt (M : Rat) : ∃ n : Nat, M < n := by
  refine ⟨(M.ceil + 1).toNat, ?_⟩
  have h1 : M ≤ (M.ceil : Rat) := Rat.le_ceil
  have h2 : (M.ceil : Int) < ((M.ceil + 1).toNat : Int) := by omega
  have h3 : (M.ceil : Rat) < (((M.ceil + 1).toNat : Int) : Rat) := by exact_mod_cast h2
  have h4 : (((M.ceil + 1).toNat : Int) : Rat) = ((M.ceil + 1).toNat : Rat) :=
    Rat.intCast_natCast _
  rw [h4] at h3; grind

/-- No rational orbit settles in the bracket: after any time `m` there is a later time at which the
orbit is outside. -/
theorem leaves_bracket (x : Rat) (m : Nat) : ∃ n, m ≤ n ∧ ¬InBracket (iter f n x) := by
  apply Classical.byContradiction; intro hno
  have hin : ∀ n, InBracket (iter f n (iter f m x)) := by
    intro n
    rw [← iter_add]
    apply Classical.byContradiction; intro h
    exact hno ⟨m + n, by omega, h⟩
  generalize iter f m x = y at hin
  have grow : ∀ n : Nat, (3 / 2 : Rat) ^ n * (f y - y).abs ≤
      (iter f (n + 1) y - iter f n y).abs := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
        have h := repels (hin n) (hin (n + 1))
        have e : iter f (n + 1 + 1) y - iter f (n + 1) y = f (iter f (n + 1) y) - f (iter f n y) := rfl
        rw [e, Rat.pow_succ]; grind
  have ab : ∀ z : Rat, (0 ≤ z ∧ z.abs = z) ∨ (z < 0 ∧ z.abs = -z) := fun z => by
    unfold Rat.abs; split <;> grind
  have hy : f y ≠ y := by
    intro h
    have h1 := (fixed_iff y).mp h
    have h2 := (hin 0).1
    simp only [iter] at h2; grind
  have hpos : 0 < (f y - y).abs := by rcases ab (f y - y) with h | h <;> grind
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (f y - y).abs)
  have h1 := grow N
  have h2 := mul_le_mul (show 0 ≤ 1 + (N : Rat) / 2 by
    have : (0 : Rat) ≤ N := by exact_mod_cast Nat.zero_le N
    grind) (pow_ge N) (Rat.le_of_lt hpos) (show (f y - y).abs ≤ (f y - y).abs by grind)
  have h3 : 2 < (N : Rat) * (f y - y).abs := by
    have e : 2 / (f y - y).abs * (f y - y).abs = 2 := by grind
    have := Rat.mul_pos (show 0 < (N : Rat) - 2 / (f y - y).abs by grind) hpos
    grind
  have h4 := hin N; have h5 := hin (N + 1)
  have h6 : (iter f (N + 1) y - iter f N y).abs ≤ 1 / 1000 := by
    have a := h4.1; have b := h4.2; have c := h5.1; have d := h5.2
    rcases ab (iter f (N + 1) y - iter f N y) with h | h <;> rw [h.2] <;> grind
  generalize (f y - y).abs = d at *
  grind

/-! ## Escape -/

/-- From `13/10` on, each step adds more than `1/5`. All six coefficients are positive. -/
theorem escape_step {x : Rat} (hx : 13 / 10 ≤ x) : x + 1 / 5 < f x := by
  have hu : 0 ≤ x - 13 / 10 := by grind
  have key : f x - x = 45998459 / 200000000 + 28984343 / 4000000 * (x - 13 / 10) +
      5201911 / 200000 * (x - 13 / 10) ^ 2 + 591147 / 20000 * (x - 13 / 10) ^ 3 +
      52819 / 4000 * (x - 13 / 10) ^ 4 + 4063 / 2000 * (x - 13 / 10) ^ 5 := by unfold f; grind
  have h2 := pow_nonneg hu 2; have h3 := pow_nonneg hu 3
  have h4 := pow_nonneg hu 4; have h5 := pow_nonneg hu 5
  grind

theorem escape_gt {x : Rat} (hx : 13 / 10 ≤ x) : x < f x := by have := escape_step hx; grind

theorem escape_orbit {x : Rat} (hx : 13 / 10 ≤ x) : ∀ n : Nat, x + (n : Rat) / 5 ≤ iter f n x
  | 0 => by simp [iter]; grind
  | n + 1 => by
      have ih := escape_orbit hx n
      have hn : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
      have h := escape_step (show 13 / 10 ≤ iter f n x by grind)
      have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
      show x + ((n + 1 : Nat) : Rat) / 5 ≤ f (iter f n x)
      rw [hc]; grind

/-- From `13/10` on, every orbit is strictly increasing and exceeds every bound. -/
theorem escape_unbounded {x : Rat} (hx : 13 / 10 ≤ x) :
    (∀ n, iter f n x < iter f (n + 1) x) ∧ ∀ M : Rat, ∃ n, M < iter f n x := by
  constructor
  · intro n
    have h := escape_orbit hx n
    have hn : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
    exact escape_gt (by grind)
  · intro M
    obtain ⟨n, hn⟩ := exists_nat_gt (5 * M)
    exact ⟨n, by have := escape_orbit hx n; grind⟩

end PolarSubspace
