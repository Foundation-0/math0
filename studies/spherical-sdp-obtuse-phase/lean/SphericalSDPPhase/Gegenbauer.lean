/-!
# Normalized Gegenbauer polynomials, sphere moments and Laplace envelopes over `Rat`

Everything here is exact rational algebra on top of `Init`.  `gegenbauerP D j` is the zonal
polynomial of degree `j` on the unit sphere of `R^D`, normalized by `P_j(1) = 1`.
`sphereMoment D m` is the number `E[Z^(2m)]` for a coordinate `Z` of a uniform point of
`S^(D-2)`; here it is *defined* by its rational recurrence.

`Laplace4 / Laplace6 / Laplace8` state the envelope bounds that follow from Laplace's integral
`P_j(x) = E[(x + i sqrt(1-x^2) Z)^j]`.  That integral is analytic input: the bounds are named
propositions, used only as explicit hypotheses, and are never asserted as axioms.
-/

namespace SphericalSDP

/-! ## Small ordered-field toolkit -/

theorem ne_of_pos {a : Rat} (h : 0 < a) : a ≠ 0 := by grind

theorem sq_nonneg (a : Rat) : 0 ≤ a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rcases Rat.le_total (a := 0) (b := a) with h0 | h0
  · rw [h]; exact Rat.mul_nonneg h0 h0
  · have h1 : a ^ 2 = (-a) * (-a) := by grind
    rw [h1]; exact Rat.mul_nonneg (by grind) (by grind)

theorem eq_zero_of_sq_eq_zero {a : Rat} (h : a ^ 2 = 0) : a = 0 := by
  have h1 : a * a = 0 := by grind
  rcases Rat.mul_eq_zero.mp h1 with h2 | h2 <;> exact h2

theorem div_eq_of_eq_mul {a b c : Rat} (hc : c ≠ 0) (h : a = b * c) : a / c = b := by
  rw [h]; exact Rat.mul_div_cancel hc

theorem mul_div_self {a c : Rat} (hc : c ≠ 0) : c * (a / c) = a := by
  rw [Rat.mul_comm]; exact Rat.div_mul_cancel hc

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  refine Rat.mul_nonneg ha ?_
  rcases Rat.le_iff_lt_or_eq.mp hb with h | h
  · exact Rat.le_of_lt (Rat.inv_pos.mpr h)
  · rw [← h, Rat.inv_zero]; exact Rat.le_refl

theorem div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem div_neg_of_neg {a b : Rat} (ha : a < 0) (hb : 0 < b) : a / b < 0 := by
  have h := div_pos (a := -a) (b := b) (by grind) hb
  have h2 : -a / b = -(a / b) := by grind
  grind

theorem nonneg_of_mul_nonneg {a c : Rat} (hc : 0 < c) (h : 0 ≤ c * a) : 0 ≤ a :=
  Rat.le_of_mul_le_mul_left (c := c) (by grind) hc

theorem mul_le_mul_nonneg {a b c e : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (h1 : a ≤ b) (h2 : c ≤ e) :
    a * c ≤ b * e :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc)
    (Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_trans ha h1))

/-- Closes goals `0 ≤ p` for `p` built from nonnegative atoms by `+`, `*`, `^` and numerals. -/
macro "nonneg" : tactic =>
  `(tactic| repeat' first
    | with_reducible assumption
    | with_reducible exact sq_nonneg _
    | with_reducible apply Rat.add_nonneg
    | with_reducible apply Rat.mul_nonneg
    | with_reducible apply Rat.pow_nonneg
    | with_reducible decide)

theorem cast_le {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := Rat.natCast_le_natCast.mpr h

theorem abs_le_iff {x b : Rat} : x.abs ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · rw [Rat.abs_of_nonneg h]; grind
  · rw [Rat.abs_of_nonpos h]; grind

theorem sq_le_of_abs_le {x b : Rat} (h : x.abs ≤ b) : x ^ 2 ≤ b ^ 2 := by
  have h1 := abs_le_iff.mp h
  have h2 : 0 ≤ (b - x) * (b + x) := Rat.mul_nonneg (by grind) (by grind)
  grind

/-! ## Gegenbauer polynomials -/

/-- Normalized Gegenbauer polynomial of degree `j` for the unit sphere in `R^D`. -/
def gegenbauerP (D : Nat) : (j : Nat) → (x : Rat) → Rat
  | 0, _ => 1
  | 1, x => x
  | n + 2, x =>
    if D = 2 then 2 * x * gegenbauerP D (n + 1) x - gegenbauerP D n x
    else ((2 * ((n : Rat) + 1) + D - 2) * x * gegenbauerP D (n + 1) x
            - ((n : Rat) + 1) * gegenbauerP D n x) / (((n : Rat) + 1) + D - 2)

theorem gegenbauer_zero (D : Nat) (x : Rat) : gegenbauerP D 0 x = 1 := rfl

theorem gegenbauer_one (D : Nat) (x : Rat) : gegenbauerP D 1 x = x := rfl

/-- Chebyshev recurrence for `D = 2`. -/
theorem gegenbauer_chebyshev (n : Nat) (x : Rat) :
    gegenbauerP 2 (n + 2) x = 2 * x * gegenbauerP 2 (n + 1) x - gegenbauerP 2 n x := by
  simp [gegenbauerP]

/-- One cleared recurrence valid for every `D ≥ 2`, the Chebyshev case included. -/
theorem gegenbauer_rec {D : Nat} (hD : 2 ≤ D) (n : Nat) (x : Rat) :
    ((n : Rat) + D - 1) * gegenbauerP D (n + 2) x
      = (2 * (n : Rat) + D) * x * gegenbauerP D (n + 1) x
        - ((n : Rat) + 1) * gegenbauerP D n x := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
  by_cases h : D = 2
  · subst h
    rw [gegenbauer_chebyshev]
    have : ((2 : Nat) : Rat) = 2 := rfl
    grind
  · have hc : ((n : Rat) + 1) + D - 2 ≠ 0 := by grind
    have h1 := mul_div_self (a := (2 * ((n : Rat) + 1) + D - 2) * x * gegenbauerP D (n + 1) x
            - ((n : Rat) + 1) * gegenbauerP D n x) hc
    rw [gegenbauerP, ite_eq_right h]
    grind

theorem gegenbauer_two {D : Nat} (hD : 2 ≤ D) (x : Rat) :
    gegenbauerP D 2 x = ((D : Rat) * x ^ 2 - 1) / ((D : Rat) - 1) := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have h := gegenbauer_rec hD 0 x
  rw [gegenbauer_zero, gegenbauer_one] at h
  have h0 : ((0 : Nat) : Rat) = 0 := rfl
  rw [h0] at h
  exact (div_eq_of_eq_mul (by grind) (by grind)).symm

theorem gegenbauer_three {D : Nat} (hD : 2 ≤ D) (x : Rat) :
    gegenbauerP D 3 x = (((D : Rat) + 2) * x ^ 3 - 3 * x) / ((D : Rat) - 1) := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have h2 := gegenbauer_rec hD 0 x
  have h := gegenbauer_rec hD 1 x
  rw [gegenbauer_zero, gegenbauer_one] at h2
  rw [gegenbauer_one] at h
  have h0 : ((0 : Nat) : Rat) = 0 := rfl
  have h1 : ((1 : Nat) : Rat) = 1 := rfl
  rw [h0] at h2
  rw [h1] at h
  refine (div_eq_of_eq_mul (by grind) ?_).symm
  generalize gegenbauerP D (1 + 2) x = p3 at *
  generalize gegenbauerP D (1 + 1) x = p2 at *
  have h3 : (D : Rat) * (((D : Rat) + 2) * x ^ 3 - 3 * x - p3 * ((D : Rat) - 1)) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h3 with h4 | h4 <;> grind

theorem gegenbauer_at_one {D : Nat} (hD : 2 ≤ D) :
    ∀ j, gegenbauerP D j 1 = 1 ∧ gegenbauerP D (j + 1) 1 = 1 := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  intro j
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hn : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have h := gegenbauer_rec hD n 1
    rw [ih.1, ih.2] at h
    have h1 : ((n : Rat) + D - 1) * (gegenbauerP D (n + 2) 1 - 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp h1 with h2 | h2 <;> grind

/-- Parity: `P_(2i)` is even and `P_(2i+1)` is odd. -/
theorem gegenbauer_parity {D : Nat} (hD : 2 ≤ D) (x : Rat) :
    ∀ i, gegenbauerP D (2 * i) (-x) = gegenbauerP D (2 * i) x
      ∧ gegenbauerP D (2 * i + 1) (-x) = -gegenbauerP D (2 * i + 1) x := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  intro i
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hn : (0 : Rat) ≤ ((2 * n : Nat) : Rat) := Rat.natCast_nonneg
    have hn1 : (0 : Rat) ≤ ((2 * n + 1 : Nat) : Rat) := Rat.natCast_nonneg
    have e1 : gegenbauerP D (2 * n + 2) (-x) = gegenbauerP D (2 * n + 2) x := by
      have a := gegenbauer_rec hD (2 * n) x
      have b := gegenbauer_rec hD (2 * n) (-x)
      rw [ih.1, ih.2] at b
      generalize ((2 * n : Nat) : Rat) = c at *
      have h : (c + D - 1) * (gegenbauerP D (2 * n + 2) (-x) - gegenbauerP D (2 * n + 2) x) = 0 := by
        grind
      rcases Rat.mul_eq_zero.mp h with h2 | h2 <;> grind
    refine ⟨e1, ?_⟩
    have a := gegenbauer_rec hD (2 * n + 1) x
    have b := gegenbauer_rec hD (2 * n + 1) (-x)
    rw [e1, ih.2] at b
    generalize ((2 * n + 1 : Nat) : Rat) = c at *
    have h : (c + D - 1) * (gegenbauerP D (2 * n + 1 + 2) (-x)
        + gegenbauerP D (2 * n + 1 + 2) x) = 0 := by grind
    have h3 : gegenbauerP D (2 * n + 1 + 2) (-x) + gegenbauerP D (2 * n + 1 + 2) x = 0 := by
      rcases Rat.mul_eq_zero.mp h with h2 | h2 <;> grind
    show gegenbauerP D (2 * n + 1 + 2) (-x) = -gegenbauerP D (2 * n + 1 + 2) x
    grind

theorem gegenbauer_neg_one_even {D : Nat} (hD : 2 ≤ D) (i : Nat) :
    gegenbauerP D (2 * i) (-1) = 1 := by
  rw [(gegenbauer_parity hD 1 i).1, (gegenbauer_at_one hD _).1]

theorem gegenbauer_neg_one_odd {D : Nat} (hD : 2 ≤ D) (i : Nat) :
    gegenbauerP D (2 * i + 1) (-1) = -1 := by
  rw [(gegenbauer_parity hD 1 i).2, (gegenbauer_at_one hD _).1]

theorem gegenbauer_zero_odd {D : Nat} (hD : 2 ≤ D) (i : Nat) :
    gegenbauerP D (2 * i + 1) 0 = 0 := by
  have h := (gegenbauer_parity hD 0 i).2
  have h0 : -(0 : Rat) = 0 := rfl
  rw [h0] at h
  grind

/-! ## Sphere moments -/

/-- `E[Z^(2m)]` for a coordinate of a uniform point on `S^(D-2)`, by its rational recurrence. -/
def sphereMoment (D : Nat) : (m : Nat) → Rat
  | 0 => 1
  | m + 1 => (2 * (m : Rat) + 1) / ((D : Rat) - 1 + 2 * (m : Rat)) * sphereMoment D m

theorem sphereMoment_zero (D : Nat) : sphereMoment D 0 = 1 := rfl

theorem sphereMoment_step {D : Nat} (hD : 2 ≤ D) (m : Nat) :
    ((D : Rat) - 1 + 2 * m) * sphereMoment D (m + 1) = (2 * (m : Rat) + 1) * sphereMoment D m := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have hm : (0 : Rat) ≤ m := Rat.natCast_nonneg
  have h := mul_div_self (a := 2 * (m : Rat) + 1) (c := (D : Rat) - 1 + 2 * m) (by grind)
  rw [sphereMoment, ← Rat.mul_assoc, h]

/-- Integration by parts on the sphere, as an exact rational identity between moments. -/
theorem sphereMoment_ibp {D : Nat} (hD : 2 ≤ D) (m : Nat) :
    ((D : Rat) - 2) * sphereMoment D (m + 1)
      = (2 * (m : Rat) + 1) * (sphereMoment D m - sphereMoment D (m + 1)) := by
  have h := sphereMoment_step hD m
  grind

theorem sphereMoment_pos {D : Nat} (hD : 2 ≤ D) (m : Nat) : 0 < sphereMoment D m := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  induction m with
  | zero => rw [sphereMoment_zero]; decide
  | succ n ih =>
    have hm : (0 : Rat) ≤ n := Rat.natCast_nonneg
    exact Rat.mul_pos (div_pos (by grind) (by grind)) ih

theorem sphereMoment_antitone {D : Nat} (hD : 2 ≤ D) (m : Nat) :
    sphereMoment D (m + 1) ≤ sphereMoment D m := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have hm : (0 : Rat) ≤ m := Rat.natCast_nonneg
  have h := sphereMoment_ibp hD m
  have h1 : 0 ≤ ((D : Rat) - 2) * sphereMoment D (m + 1) :=
    Rat.mul_nonneg (by grind) (Rat.le_of_lt (sphereMoment_pos hD _))
  rw [h] at h1
  have := nonneg_of_mul_nonneg (by grind) h1
  grind

theorem sphereMoment_one {D : Nat} (hD : 2 ≤ D) : sphereMoment D 1 = 1 / ((D : Rat) - 1) := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have h := sphereMoment_step hD 0
  rw [sphereMoment_zero] at h
  have h0 : ((0 : Nat) : Rat) = 0 := rfl
  rw [h0] at h
  exact (div_eq_of_eq_mul (by grind) (by grind)).symm

theorem sphereMoment_two {D : Nat} (hD : 2 ≤ D) : sphereMoment D 2 = 3 / ((D : Rat) ^ 2 - 1) := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have h := sphereMoment_step hD 0
  have h' := sphereMoment_step hD 1
  rw [sphereMoment_zero] at h
  have h0 : ((0 : Nat) : Rat) = 0 := rfl
  have h1 : ((1 : Nat) : Rat) = 1 := rfl
  rw [h0] at h
  rw [h1] at h'
  have hp : 0 < ((D : Rat) - 1) * ((D : Rat) + 1) := Rat.mul_pos (by grind) (by grind)
  exact (div_eq_of_eq_mul (by grind) (by grind)).symm

theorem sphereMoment_three {D : Nat} (hD : 2 ≤ D) :
    sphereMoment D 3 = 15 / (((D : Rat) - 1) * ((D : Rat) + 1) * ((D : Rat) + 3)) := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have h := sphereMoment_step hD 0
  have h' := sphereMoment_step hD 1
  have h'' := sphereMoment_step hD 2
  rw [sphereMoment_zero] at h
  have h0 : ((0 : Nat) : Rat) = 0 := rfl
  have h1 : ((1 : Nat) : Rat) = 1 := rfl
  have h2 : ((2 : Nat) : Rat) = 2 := rfl
  rw [h0] at h
  rw [h1] at h'
  rw [h2] at h''
  have hp : 0 < ((D : Rat) - 1) * ((D : Rat) + 1) * ((D : Rat) + 3) :=
    Rat.mul_pos (Rat.mul_pos (by grind) (by grind)) (by grind)
  exact (div_eq_of_eq_mul (by grind) (by grind)).symm

/-! ## Laplace envelopes

`B4`, `B6`, `B8` are `E[(x^2 + (1-x^2) Z^2)^n]` for `n = 2, 3, 4`. -/

/-- Fourth-moment envelope. -/
def B4 (D : Nat) (x : Rat) : Rat :=
  x ^ 4 + 2 * x ^ 2 * (1 - x ^ 2) / ((D : Rat) - 1) + 3 * (1 - x ^ 2) ^ 2 / ((D : Rat) ^ 2 - 1)

/-- Sixth-moment envelope. -/
def B6 (D : Nat) (x : Rat) : Rat :=
  x ^ 6 + 3 * x ^ 4 * (1 - x ^ 2) / ((D : Rat) - 1)
    + 9 * x ^ 2 * (1 - x ^ 2) ^ 2 / ((D : Rat) ^ 2 - 1)
    + 15 * (1 - x ^ 2) ^ 3 / (((D : Rat) - 1) * ((D : Rat) + 1) * ((D : Rat) + 3))

/-- Eighth-moment envelope; needed only for the boundary cases `(d,k) = (4,2), (4,1)`. -/
def B8 (D : Nat) (x : Rat) : Rat :=
  x ^ 8 + 4 * x ^ 6 * (1 - x ^ 2) * sphereMoment D 1
    + 6 * x ^ 4 * (1 - x ^ 2) ^ 2 * sphereMoment D 2
    + 4 * x ^ 2 * (1 - x ^ 2) ^ 3 * sphereMoment D 3
    + (1 - x ^ 2) ^ 4 * sphereMoment D 4

theorem B4_eq_moments {D : Nat} (hD : 2 ≤ D) (x : Rat) :
    B4 D x = (x ^ 2) ^ 2 + 2 * x ^ 2 * (1 - x ^ 2) * sphereMoment D 1
      + (1 - x ^ 2) ^ 2 * sphereMoment D 2 := by
  rw [sphereMoment_one hD, sphereMoment_two hD, B4]
  simp only [Rat.div_def]
  generalize ((D : Rat) - 1)⁻¹ = i
  generalize ((D : Rat) ^ 2 - 1)⁻¹ = j
  grind

theorem B6_eq_moments {D : Nat} (hD : 2 ≤ D) (x : Rat) :
    B6 D x = (x ^ 2) ^ 3 + 3 * (x ^ 2) ^ 2 * (1 - x ^ 2) * sphereMoment D 1
      + 3 * x ^ 2 * (1 - x ^ 2) ^ 2 * sphereMoment D 2
      + (1 - x ^ 2) ^ 3 * sphereMoment D 3 := by
  rw [sphereMoment_one hD, sphereMoment_two hD, sphereMoment_three hD, B6]
  simp only [Rat.div_def]
  generalize ((D : Rat) - 1)⁻¹ = i
  generalize ((D : Rat) ^ 2 - 1)⁻¹ = j
  generalize (((D : Rat) - 1) * ((D : Rat) + 1) * ((D : Rat) + 3))⁻¹ = l
  grind

theorem one_sub_sq_nonneg {x : Rat} (h1 : -1 ≤ x) (h2 : x ≤ 1) : 0 ≤ 1 - x ^ 2 := by
  have h : 0 ≤ (1 - x) * (1 + x) := Rat.mul_nonneg (by grind) (by grind)
  grind

theorem B4_nonneg {D : Nat} (hD : 2 ≤ D) {x : Rat} (h1 : -1 ≤ x) (h2 : x ≤ 1) : 0 ≤ B4 D x := by
  rw [B4_eq_moments hD]
  have a := one_sub_sq_nonneg h1 h2
  have b := Rat.le_of_lt (sphereMoment_pos hD 1)
  have c := Rat.le_of_lt (sphereMoment_pos hD 2)
  nonneg

theorem B6_nonneg {D : Nat} (hD : 2 ≤ D) {x : Rat} (h1 : -1 ≤ x) (h2 : x ≤ 1) : 0 ≤ B6 D x := by
  rw [B6_eq_moments hD]
  have a := one_sub_sq_nonneg h1 h2
  have b := Rat.le_of_lt (sphereMoment_pos hD 1)
  have c := Rat.le_of_lt (sphereMoment_pos hD 2)
  have d := Rat.le_of_lt (sphereMoment_pos hD 3)
  nonneg

theorem B6_le_B4 {D : Nat} (hD : 2 ≤ D) {x : Rat} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    B6 D x ≤ B4 D x := by
  rw [B4_eq_moments hD, B6_eq_moments hD]
  have a := one_sub_sq_nonneg h1 h2
  have a' := sq_nonneg x
  have b : 0 ≤ 1 - sphereMoment D 1 := by
    have := sphereMoment_antitone hD 0; rw [sphereMoment_zero] at this; grind
  have c : 0 ≤ sphereMoment D 1 - sphereMoment D 2 := by
    have := sphereMoment_antitone hD 1; grind
  have d : 0 ≤ sphereMoment D 2 - sphereMoment D 3 := by
    have := sphereMoment_antitone hD 2; grind
  have key : 0 ≤ (x ^ 2) ^ 2 * (1 - x ^ 2) * (1 - sphereMoment D 1)
      + 2 * x ^ 2 * (1 - x ^ 2) ^ 2 * (sphereMoment D 1 - sphereMoment D 2)
      + (1 - x ^ 2) ^ 3 * (sphereMoment D 2 - sphereMoment D 3) := by nonneg
  grind

theorem B4_le_one {D : Nat} (hD : 2 ≤ D) {x : Rat} (h1 : -1 ≤ x) (h2 : x ≤ 1) : B4 D x ≤ 1 := by
  rw [B4_eq_moments hD]
  have a := one_sub_sq_nonneg h1 h2
  have a' := sq_nonneg x
  have b : 0 ≤ 1 - sphereMoment D 1 := by
    have := sphereMoment_antitone hD 0; rw [sphereMoment_zero] at this; grind
  have c : 0 ≤ sphereMoment D 1 - sphereMoment D 2 := by
    have := sphereMoment_antitone hD 1; grind
  have key : 0 ≤ (2 * x ^ 2 * (1 - x ^ 2) + (1 - x ^ 2) ^ 2) * (1 - sphereMoment D 1)
      + (1 - x ^ 2) ^ 2 * (sphereMoment D 1 - sphereMoment D 2) := by nonneg
  grind

theorem B4_at_zero (D : Nat) : B4 D 0 = 3 / ((D : Rat) ^ 2 - 1) := by
  rw [B4]
  simp only [Rat.div_def]
  generalize ((D : Rat) - 1)⁻¹ = i
  generalize ((D : Rat) ^ 2 - 1)⁻¹ = j
  grind

theorem B4_four_zero : B4 4 0 = 1 / 5 := by decide +kernel

theorem B6_four_zero : B6 4 0 = 1 / 7 := by decide +kernel

/-- The cleared tail polynomial `T_D(z)`. -/
def tailT (D z : Rat) : Rat :=
  (D ^ 2 - 1) * (z ^ 3 - 1) - 2 * (D + 1) * (z ^ 2 - 1) - 3 * (z ^ 2 - 1) ^ 2

/-- Cleared-denominator identity between the envelope defect and `T_D`. -/
theorem one_sub_B4_eq_tailT {D : Nat} (hD : 2 ≤ D) {z : Rat} (hz : z ≠ 0) :
    (z ^ 3 * ((D : Rat) ^ 2 - 1)) * (1 - z * B4 D (-1 / z)) = tailT D z := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have hp : 0 < ((D : Rat) - 1) * ((D : Rat) + 1) := Rat.mul_pos (by grind) (by grind)
  have a := Rat.mul_inv_cancel z hz
  have b := Rat.mul_inv_cancel ((D : Rat) - 1) (by grind)
  have c := Rat.mul_inv_cancel ((D : Rat) ^ 2 - 1) (by grind)
  rw [B4, tailT]
  simp only [Rat.div_def]
  generalize z⁻¹ = i at *
  generalize ((D : Rat) - 1)⁻¹ = j at *
  generalize ((D : Rat) ^ 2 - 1)⁻¹ = l at *
  generalize (D : Rat) = E at *
  clear hD' hp hD hz
  have e1 : z ^ 3 * (z * (-1 * i) ^ 4) = 1 := by grind
  have e2 : z ^ 3 * (z * ((-1 * i) ^ 2 * (1 - (-1 * i) ^ 2))) = z ^ 2 - 1 := by grind
  have e3 : z ^ 3 * (z * (1 - (-1 * i) ^ 2) ^ 2) = (z ^ 2 - 1) ^ 2 := by grind
  have e4 : (E ^ 2 - 1) * j = E + 1 := by grind
  generalize (-1 * i) ^ 4 = u at *
  generalize h2 : (-1 * i) ^ 2 = v at *
  grind

theorem one_sub_B4_div {D : Nat} (hD : 2 ≤ D) {z : Rat} (hz : z ≠ 0) :
    1 - z * B4 D (-1 / z) = tailT D z / (z ^ 3 * ((D : Rat) ^ 2 - 1)) := by
  have hD' : (2 : Rat) ≤ D := cast_le hD
  have hp : 0 < ((D : Rat) - 1) * ((D : Rat) + 1) := Rat.mul_pos (by grind) (by grind)
  have hz3 : z ^ 3 ≠ 0 := by
    intro h
    have h' : z * (z * z) = 0 := by grind
    rcases Rat.mul_eq_zero.mp h' with h | h
    · exact hz h
    · rcases Rat.mul_eq_zero.mp h with h | h <;> exact hz h
  have hc : z ^ 3 * ((D : Rat) ^ 2 - 1) ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h | h
    · exact hz3 h
    · grind
  exact (div_eq_of_eq_mul hc (by rw [Rat.mul_comm]; exact (one_sub_B4_eq_tailT hD hz).symm)).symm

/-! ## The envelope hypotheses -/

/-- `|P_j(x)| ≤ B4 D x` on `[-1,1]` for all `j ≥ 4` (consequence of Laplace's integral). -/
def Laplace4 (D : Nat) : Prop :=
  ∀ j x, 4 ≤ j → -1 ≤ x → x ≤ 1 → (gegenbauerP D j x).abs ≤ B4 D x

/-- `|P_j(x)| ≤ B6 D x` on `[-1,1]` for all `j ≥ 6`. -/
def Laplace6 (D : Nat) : Prop :=
  ∀ j x, 6 ≤ j → -1 ≤ x → x ≤ 1 → (gegenbauerP D j x).abs ≤ B6 D x

/-- `|P_j(x)| ≤ B8 D x` on `[-1,1]` for all `j ≥ 8`. -/
def Laplace8 (D : Nat) : Prop :=
  ∀ j x, 8 ≤ j → -1 ≤ x → x ≤ 1 → (gegenbauerP D j x).abs ≤ B8 D x

end SphericalSDP
