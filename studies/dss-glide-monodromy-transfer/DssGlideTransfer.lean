/-
Exact exponent arithmetic, glide parity, and coefficient inequalities.
No PDE, function space, profile, differential operator or coercivity estimate
is formalised. Any PDE-to-coefficient identification is a modelling assumption.

Pure Init. No imports, no `sorry`, no `admit`, no custom `axiom`, no `native_decide`.
Exponents are integer fraction pairs. Every statement is quantified in the dimension `d`,
the rational data `(numerators, positive denominators)`, the weight, or the symmetry order `m`.

Scaling convention. A field `λ^{-e}` with `λ = T - t` and `y = x λ^{-b}` has PDE degree
equal to the positive quantity that must match the time degree `a + 1`:
viscosity `a + 2b`, advection `2a + b`, Lorentz `2c + b`, Hall `2c + 2b`,
buoyancy `p`. Clearing a common positive denominator turns balance into linear Diophantine
equations.

Drift convention. On the weighted profile, `∂_s = -p - μ y·∇` has exterior abscissa
`λ = -p + μ (d/2 + w)`. The `(1/2) y·∇` normalization rescales `c₀ = p / (2μ)`, and the
brief coefficient `κ = 2 c₀ - (d + 2w)/2` then satisfies `κ = -2 λ` up to a positive
denominator factor. The coefficient sign condition is `κ > 0`, equivalently `λ < 0`; operator coercivity is not proved.
-/

namespace DssGlideTransfer

/-! ## Exact integer fraction pairs -/

/-- Rational `num / den` with `den > 0`, not necessarily reduced. -/
structure Frac where
  num : Int
  den : Int
  den_pos : 0 < den

namespace Frac

def equiv (a b : Frac) : Prop := a.num * b.den = b.num * a.den

def lt (a b : Frac) : Prop := a.num * b.den < b.num * a.den

theorem equiv_refl (a : Frac) : equiv a a := rfl

theorem equiv_symm {a b : Frac} (h : equiv a b) : equiv b a := by
  unfold equiv at *
  exact h.symm

private theorem mul_right_comm (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

theorem equiv_trans {a b c : Frac} (hab : equiv a b) (hbc : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : b.den ≠ 0 := by
    have := b.den_pos
    omega
  apply Int.eq_of_mul_eq_mul_right hb
  calc
    a.num * c.den * b.den = a.num * b.den * c.den := by rw [mul_right_comm]
    _ = b.num * a.den * c.den := by rw [hab]
    _ = b.num * c.den * a.den := by rw [mul_right_comm]
    _ = c.num * b.den * a.den := by rw [hbc]
    _ = c.num * a.den * b.den := by rw [mul_right_comm]

theorem lt_irrefl (a : Frac) : ¬ lt a a := by
  unfold lt
  omega

theorem lt_trans {a b c : Frac} (hab : lt a b) (hbc : lt b c) : lt a c := by
  unfold lt at *
  have hb : 0 < b.den := b.den_pos
  have h1 : a.num * c.den * b.den < b.num * a.den * c.den := by
    have := Int.mul_lt_mul_of_pos_right hab (c.den_pos)
    calc
      a.num * c.den * b.den = a.num * b.den * c.den := by rw [mul_right_comm]
      _ < b.num * a.den * c.den := this
  have h2 : b.num * a.den * c.den < c.num * a.den * b.den := by
    have := Int.mul_lt_mul_of_pos_right hbc (a.den_pos)
    calc
      b.num * a.den * c.den = b.num * c.den * a.den := by rw [mul_right_comm]
      _ < c.num * b.den * a.den := this
      _ = c.num * a.den * b.den := by rw [mul_right_comm]
  have hlt : a.num * c.den * b.den < c.num * a.den * b.den := Int.lt_trans h1 h2
  exact Int.lt_of_mul_lt_mul_right hlt (Int.le_of_lt hb)

def half : Frac := ⟨1, 2, by omega⟩
def quarter : Frac := ⟨1, 4, by omega⟩
def threeHalf : Frac := ⟨3, 2, by omega⟩
def negEighth : Frac := ⟨-1, 8, by omega⟩
def negFiveFourths : Frac := ⟨-5, 4, by omega⟩

theorem equiv_half_iff (n d : Int) (hd : 0 < d) :
    equiv ⟨n, d, hd⟩ half ↔ n * 2 = d := by
  unfold equiv half
  show (n * 2 = 1 * d) ↔ (n * 2 = d)
  rw [Int.one_mul]

theorem equiv_quarter_iff (n d : Int) (hd : 0 < d) :
    equiv ⟨n, d, hd⟩ quarter ↔ n * 4 = 1 * d := by
  unfold equiv quarter
  rfl

theorem equiv_threeHalf_iff (n d : Int) (hd : 0 < d) :
    equiv ⟨n, d, hd⟩ threeHalf ↔ n * 2 = 3 * d := by
  unfold equiv threeHalf
  rfl

theorem equiv_negEighth_iff (n d : Int) (hd : 0 < d) :
    equiv ⟨n, d, hd⟩ negEighth ↔ n * 8 = -1 * d := by
  unfold equiv negEighth
  rfl

theorem lt_negFiveFourths_iff (n d : Int) (hd : 0 < d) :
    lt ⟨n, d, hd⟩ negFiveFourths ↔ n * 4 < -5 * d := by
  unfold lt negFiveFourths
  rfl

end Frac

/-! ## DSS degree balance

Cleared exponents: `a = A/D`, `b = B/D`, `c = C/D`, `p = P/D`, Hall prefactor `e = E/D`,
with `D > 0`. Degrees below are the numerators of `degree * D`.
-/

/-- Viscosity and advection fix the NS pair `(a, b) = (1/2, 1/2)`, uniquely up to the
clearing integer `A > 0`. -/
theorem visc_adv_classification (A B D : Int) (hD : 0 < D)
    (hV : 2 * B = D) (hAdv : A + B = D) :
    A = B ∧ D = 2 * A ∧ 0 < A := by
  omega

theorem visc_adv_is_half (A B D : Int) (hD : 0 < D)
    (hV : 2 * B = D) (hAdv : A + B = D) :
    Frac.equiv ⟨A, D, hD⟩ Frac.half ∧ Frac.equiv ⟨B, D, hD⟩ Frac.half := by
  have h := visc_adv_classification A B D hD hV hAdv
  refine ⟨?_, ?_⟩
  · rw [Frac.equiv_half_iff]; omega
  · rw [Frac.equiv_half_iff]; omega

/-- Lorentz balance on top of the NS pair forces `c = a = 1/2`. -/
theorem mhd_classification (A B C D : Int) (hD : 0 < D)
    (hV : 2 * B = D) (hAdv : A + B = D) (hL : 2 * C + B = A + D) :
    ∃ t : Int, 0 < t ∧ A = t ∧ B = t ∧ C = t ∧ D = 2 * t := by
  have h := visc_adv_classification A B D hD hV hAdv
  refine ⟨A, h.2.2, rfl, h.1.symm, ?_, h.2.1⟩
  omega

theorem mhd_exponents_half (t : Int) (ht : 0 < t) :
    let A := t; let B := t; let C := t; let D := 2 * t
    0 < D ∧ 2 * B = D ∧ A + B = D ∧ 2 * C + B = A + D ∧
      Frac.equiv ⟨C, D, by omega⟩ Frac.half := by
  dsimp
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  rw [Frac.equiv_half_iff]
  omega

/-- No single homogeneous triple `(a, b, c)` makes viscosity, advection, Lorentz, and Hall
share one degree when the ion inertial length is held fixed (`E = 0`). -/
theorem hall_four_term_obstruction (A B C D : Int) (hD : 0 < D) :
    ¬ (2 * B = D ∧ A + B = D ∧ 2 * C + B = A + D ∧ 2 * C + 2 * B = A + D) := by
  intro ⟨hV, hAdv, hL, hH⟩
  have hB : B = 0 := by
    have hsub : (2 * C + 2 * B) - (2 * C + B) = (A + D) - (A + D) := by rw [hH, hL]
    omega
  omega

/-- Dropping Lorentz and balancing Hall instead forces `B` to rescale:
`a = b = 1/2` and `c = 1/4`, for every positive clearing integer. -/
theorem hall_visc_adv_classification (A B C D : Int) (hD : 0 < D)
    (hV : 2 * B = D) (hAdv : A + B = D) (hH : 2 * C + 2 * B = A + D) :
    ∃ t : Int, 0 < t ∧ A = 2 * t ∧ B = 2 * t ∧ C = t ∧ D = 4 * t := by
  have h := visc_adv_classification A B D hD hV hAdv
  have hC : 2 * C = A := by omega
  have ht : 0 < C := by omega
  refine ⟨C, ht, ?_, ?_, rfl, ?_⟩
  · omega
  · omega
  · omega

theorem hall_scaling_is_quarter (t : Int) (ht : 0 < t) :
    Frac.equiv ⟨2 * t, 4 * t, by omega⟩ Frac.half ∧
      Frac.equiv ⟨t, 4 * t, by omega⟩ Frac.quarter := by
  refine ⟨?_, ?_⟩
  · rw [Frac.equiv_half_iff]; omega
  · rw [Frac.equiv_quarter_iff, Int.one_mul]; omega

/-- On that Hall scaling the Lorentz degree is short by exactly `1/2`. -/
theorem lorentz_deficit_half (t : Int) (ht : 0 < t) :
    let A := 2 * t; let B := 2 * t; let C := t; let D := 4 * t
    (A + D) - (2 * C + B) = 2 * t ∧
      Frac.equiv ⟨(A + D) - (2 * C + B), D, by omega⟩ Frac.half := by
  dsimp
  refine ⟨by omega, ?_⟩
  rw [Frac.equiv_half_iff]
  omega

/-- Keeping `c = a` (MHD scaling) makes the Hall degree long by exactly `1/2`.
The profile Hall coefficient blows like `λ^{-1/2} = (T - t)^{-1/2}`. -/
theorem hall_excess_half_if_same_B (t : Int) (ht : 0 < t) :
    let A := t; let B := t; let C := t; let D := 2 * t
    (2 * C + 2 * B) - (A + D) = t ∧
      Frac.equiv ⟨(2 * C + 2 * B) - (A + D), D, by omega⟩ Frac.half := by
  dsimp
  refine ⟨by omega, ?_⟩
  rw [Frac.equiv_half_iff]
  omega

/-- If `d_i ~ λ^{E/D}` is allowed to scale, Hall balance on the MHD exponents forces
`e = 1/2`. Fixed `d_i` is the case `E = 0`, already ruled out. -/
theorem di_rescue_classification (A B C E D : Int) (hD : 0 < D)
    (hV : 2 * B = D) (hAdv : A + B = D) (hL : 2 * C + B = A + D)
    (hH : 2 * C + 2 * B - E = A + D) :
    ∃ t : Int, 0 < t ∧ A = t ∧ B = t ∧ C = t ∧ E = t ∧ D = 2 * t := by
  obtain ⟨t, ht, hA, hB, hC, hD2⟩ := mhd_classification A B C D hD hV hAdv hL
  refine ⟨t, ht, hA, hB, hC, ?_, hD2⟩
  omega

theorem di_fixed_still_obstructs (A B C D : Int) (hD : 0 < D) :
    ¬ (2 * B = D ∧ A + B = D ∧ 2 * C + B = A + D ∧ 2 * C + 2 * B - 0 = A + D) := by
  simpa using hall_four_term_obstruction A B C D hD

/-- Temperature advection and diffusion repeat the NS pair and do not see `P`. -/
theorem scalar_transport_forces_ns (A B P D : Int)
    (hAdv : A + B + P = P + D) (hDiff : P + 2 * B = P + D) :
    A + B = D ∧ 2 * B = D := by
  omega

/-- Buoyancy `θ e` sits in the momentum balance iff `p = a + 1`. With the NS pair this is
`p = 3/2`. -/
theorem buoyancy_forces_three_halves (A B P D : Int) (hD : 0 < D)
    (hV : 2 * B = D) (hAdv : A + B = D) (hBuy : P = A + D) :
    ∃ t : Int, 0 < t ∧ A = t ∧ B = t ∧ P = 3 * t ∧ D = 2 * t ∧
      Frac.equiv ⟨P, D, hD⟩ Frac.threeHalf := by
  have h := visc_adv_classification A B D hD hV hAdv
  refine ⟨A, h.2.2, rfl, h.1.symm, ?_, h.2.1, ?_⟩
  · omega
  · rw [Frac.equiv_threeHalf_iff]
    omega

theorem boussinesq_witness (t : Int) (ht : 0 < t) :
    let D := 2 * t; let P := 3 * t
    Frac.equiv ⟨t, D, by omega⟩ Frac.half ∧
      Frac.equiv ⟨P, D, by omega⟩ Frac.threeHalf := by
  dsimp
  refine ⟨?_, ?_⟩
  · rw [Frac.equiv_half_iff]; omega
  · rw [Frac.equiv_threeHalf_iff]; omega

/-! ## Fractional Navier–Stokes three-wall polytope

Walls, for `α = num / den > 0`:
velocity tail `2α > 1`, dilation `4α > d`, Lions energy `4α < d + 2`.
`dilNum = 4 num - d den` is the numerator of `dilExp = 1 - d/(4α) = (4α - d)/(4α)`.
-/

def dilNum (d num den : Nat) : Int :=
  4 * (num : Int) - (d : Int) * (den : Int)

def energyNum (d num den : Nat) : Int :=
  ((d + 2 : Nat) : Int) * (den : Int) - 4 * (num : Int)

def threeWalls (d num den : Nat) : Prop :=
  den < 2 * num ∧ d * den < 4 * num ∧ 4 * num < (d + 2) * den

theorem two_dil_plus_energy (d num den : Nat) :
    dilNum d num den + energyNum d num den = 2 * (den : Int) := by
  unfold dilNum energyNum
  grind

/-- `2 dilExp + E = 1/α`, as a fraction identity. Both sides equal `den / num`
after the sum of numerators is placed over `2 num`. -/
theorem balance_eq_inv_alpha (d num den : Nat) (hn : 0 < num) :
    Frac.equiv ⟨dilNum d num den + energyNum d num den, 2 * (num : Int), by omega⟩
      ⟨(den : Int), (num : Int), by omega⟩ := by
  unfold Frac.equiv
  rw [two_dil_plus_energy]
  show (2 * (den : Int)) * (num : Int) = (den : Int) * (2 * (num : Int))
  grind

theorem dil_neg_iff (d num den : Nat) :
    dilNum d num den < 0 ↔ 4 * num < d * den := by
  unfold dilNum
  omega

theorem dil_zero_iff (d num den : Nat) :
    dilNum d num den = 0 ↔ 4 * num = d * den := by
  unfold dilNum
  omega

theorem dil_pos_iff (d num den : Nat) :
    0 < dilNum d num den ↔ d * den < 4 * num := by
  unfold dilNum
  omega

theorem dil_trichotomy (d num den : Nat) :
    dilNum d num den < 0 ∨ dilNum d num den = 0 ∨ 0 < dilNum d num den :=
  Int.lt_trichotomy (dilNum d num den) 0

theorem dil_strict_antitone_dim (d1 d2 num den : Nat) (hd : d1 < d2) (hden : 0 < den) :
    dilNum d2 num den < dilNum d1 num den := by
  unfold dilNum
  show 4 * (num : Int) - (d2 : Int) * (den : Int) <
      4 * (num : Int) - (d1 : Int) * (den : Int)
  have hdI : (d1 : Int) < (d2 : Int) := by omega
  have hdenI : (0 : Int) < (den : Int) := by omega
  have hmul : (d1 : Int) * (den : Int) < (d2 : Int) * (den : Int) :=
    Int.mul_lt_mul_of_pos_right hdI hdenI
  omega

theorem dil_strict_mono_alpha (d num1 den1 num2 den2 : Nat)
    (hα : num1 * den2 < num2 * den1) (hd : 0 < d) :
    dilNum d num1 den1 * (num2 : Int) < dilNum d num2 den2 * (num1 : Int) := by
  unfold dilNum
  have hαI : (num1 : Int) * (den2 : Int) < (num2 : Int) * (den1 : Int) :=
    (Int.ofNat_lt (n := num1 * den2) (m := num2 * den1)).2 hα
  have hαI' : (den2 : Int) * (num1 : Int) < (den1 : Int) * (num2 : Int) := by
    rw [Int.mul_comm (den2 : Int) (num1 : Int), Int.mul_comm (den1 : Int) (num2 : Int)]
    exact hαI
  have hgap : 0 < (den1 : Int) * (num2 : Int) - (den2 : Int) * (num1 : Int) :=
    Int.sub_pos_of_lt hαI'
  have hdI : (0 : Int) < (d : Int) := by omega
  have hpos : 0 < (d : Int) * ((den1 : Int) * (num2 : Int) - (den2 : Int) * (num1 : Int)) :=
    Int.mul_pos hdI hgap
  have hid :
      (4 * (num2 : Int) - (d : Int) * (den2 : Int)) * (num1 : Int)
        - (4 * (num1 : Int) - (d : Int) * (den1 : Int)) * (num2 : Int)
        = (d : Int) * ((den1 : Int) * (num2 : Int) - (den2 : Int) * (num1 : Int)) := by
    grind
  have hsub : 0 <
      (4 * (num2 : Int) - (d : Int) * (den2 : Int)) * (num1 : Int)
        - (4 * (num1 : Int) - (d : Int) * (den1 : Int)) * (num2 : Int) := by
    rw [hid]
    exact hpos
  exact Int.lt_of_sub_pos hsub

/-- For `d ≥ 2` the velocity wall is implied by the dilation wall, so the open set is
exactly `d/4 < α < (d + 2)/4`. -/
theorem velocity_implied_by_dilation (d num den : Nat) (hd : 2 ≤ d)
    (h : d * den < 4 * num) : den < 2 * num := by
  have hle : 2 * den ≤ d * den := Nat.mul_le_mul_right den hd
  omega

theorem threeWalls_iff_interval (d num den : Nat) (hd : 2 ≤ d) :
    threeWalls d num den ↔ d * den < 4 * num ∧ 4 * num < (d + 2) * den := by
  constructor
  · intro h
    exact ⟨h.2.1, h.2.2⟩
  · intro h
    exact ⟨velocity_implied_by_dilation d num den hd h.1, h.1, h.2⟩

/-- In dimension 1 the binding lower wall is the velocity wall `α > 1/2`, and
`α > 1/4` follows from it. The upper wall is `α < 3/4`. -/
theorem threeWalls_iff_d1 (num den : Nat) :
    threeWalls 1 num den ↔ den < 2 * num ∧ 4 * num < 3 * den := by
  constructor
  · intro h
    exact ⟨h.1, h.2.2⟩
  · intro h
    have hdil : 1 * den < 4 * num := by omega
    exact ⟨h.1, hdil, h.2⟩

theorem interval_gap_half (d : Nat) :
    ((d + 2 : Nat) : Int) - (d : Int) = 2 ∧
      Frac.equiv ⟨2, 4, by omega⟩ Frac.half := by
  refine ⟨by omega, ?_⟩
  rw [Frac.equiv_half_iff]
  omega

theorem lower_endpoint_strict (d1 d2 : Nat) (h : d1 < d2) :
    Frac.lt ⟨(d1 : Int), 4, by omega⟩ ⟨(d2 : Int), 4, by omega⟩ := by
  unfold Frac.lt
  show (d1 : Int) * 4 < (d2 : Int) * 4
  exact Int.mul_lt_mul_of_pos_right (by omega : (d1 : Int) < (d2 : Int)) (by omega : (0 : Int) < 4)

theorem upper_endpoint_strict (d1 d2 : Nat) (h : d1 < d2) :
    Frac.lt ⟨((d1 + 2 : Nat) : Int), 4, by omega⟩ ⟨((d2 + 2 : Nat) : Int), 4, by omega⟩ := by
  unfold Frac.lt
  show ((d1 + 2 : Nat) : Int) * 4 < ((d2 + 2 : Nat) : Int) * 4
  have hd : ((d1 + 2 : Nat) : Int) < ((d2 + 2 : Nat) : Int) := by omega
  exact Int.mul_lt_mul_of_pos_right hd (by omega : (0 : Int) < 4)

theorem upper_relaxes (d1 d2 num den : Nat) (h : d1 ≤ d2)
    (hw : 4 * num < (d1 + 2) * den) : 4 * num < (d2 + 2) * den := by
  have hle : (d1 + 2) * den ≤ (d2 + 2) * den :=
    Nat.mul_le_mul_right den (Nat.add_le_add_right h 2)
  exact Nat.lt_of_lt_of_le hw hle

theorem dilation_carries_downward (d1 d2 num den : Nat) (h : d1 ≤ d2)
    (hw : d2 * den < 4 * num) : d1 * den < 4 * num := by
  have hle : d1 * den ≤ d2 * den := Nat.mul_le_mul_right den h
  exact Nat.lt_of_le_of_lt hle hw

/-- Explicit interior point `α = (d + 1)/4` for every `d ≥ 2`. -/
theorem witness_interior_ge_2 (d : Nat) (hd : 2 ≤ d) :
    threeWalls d (d + 1) 4 := by
  have hv : 4 < 2 * (d + 1) := by omega
  have hdil : d * 4 < 4 * (d + 1) := by omega
  have hu : 4 * (d + 1) < (d + 2) * 4 := by omega
  exact ⟨hv, hdil, hu⟩

theorem witness_interior_d1 : threeWalls 1 5 8 := by
  unfold threeWalls
  omega

theorem empty_d0 (num den : Nat) : ¬ threeWalls 0 num den := by
  intro h
  unfold threeWalls at h
  obtain ⟨_, _, h3⟩ := h
  omega

theorem feasible_nonempty_iff (d : Nat) :
    (∃ num den : Nat, 0 < num ∧ 0 < den ∧ threeWalls d num den) ↔ 1 ≤ d := by
  constructor
  · intro ⟨num, den, hn, hden, h⟩
    cases d with
    | zero => exact (empty_d0 num den h).elim
    | succ _ => omega
  · intro hd
    cases d with
    | zero => omega
    | succ n =>
      cases n with
      | zero => exact ⟨5, 8, by omega, by omega, witness_interior_d1⟩
      | succ n =>
        have h2 : 2 ≤ n.succ.succ := by omega
        exact ⟨n.succ.succ + 1, 4, by omega, by omega, witness_interior_ge_2 _ h2⟩

/-- Raising dimension by one pushes the interior witness `(d + 1)/4` onto the dilation wall. -/
theorem witness_hits_next_wall (d : Nat) :
    (d + 1) * 4 = 4 * (d + 1) ∧ dilNum (d + 1) (d + 1) 4 = 0 := by
  refine ⟨by omega, ?_⟩
  unfold dilNum
  omega

theorem witness_exits_next (d : Nat) (hd : 2 ≤ d) :
    threeWalls d (d + 1) 4 ∧ ¬ threeWalls (d + 1) (d + 1) 4 := by
  refine ⟨witness_interior_ge_2 d hd, ?_⟩
  intro h
  unfold threeWalls at h
  omega

theorem every_alpha_eventually_excluded (num den : Nat) (_hn : 0 < num) (hden : 0 < den) :
    ∃ d : Nat, ¬ threeWalls d num den := by
  refine ⟨4 * num + 1, ?_⟩
  intro h
  unfold threeWalls at h
  have hbig : 4 * num < (4 * num + 1) * den := by
    have hmul : (4 * num + 1) * 1 ≤ (4 * num + 1) * den := Nat.mul_le_mul_left _ hden
    omega
  omega

/-- Classical `α = 1` lies in the open polytope if and only if `d = 3`. -/
theorem alpha_one_iff_d3 (d : Nat) : threeWalls d 1 1 ↔ d = 3 := by
  constructor
  · intro h
    unfold threeWalls at h
    omega
  · intro hd
    subst hd
    unfold threeWalls
    omega

theorem ns3_interior : threeWalls 3 1 1 ∧ dilNum 3 1 1 = 1 ∧
    Frac.equiv ⟨dilNum 3 1 1, 4 * 1, by omega⟩ Frac.quarter := by
  refine ⟨?_, ?_, ?_⟩
  · unfold threeWalls; omega
  · unfold dilNum; omega
  · rw [Frac.equiv_quarter_iff]
    unfold dilNum
    rw [Int.one_mul]
    omega

theorem ns4_on_dilation_wall : dilNum 4 1 1 = 0 ∧ 4 * 1 = 4 ∧ ¬ threeWalls 4 1 1 := by
  refine ⟨?_, rfl, ?_⟩
  · unfold dilNum; omega
  · intro h
    unfold threeWalls at h
    omega

theorem lions_on_energy_wall : energyNum 3 5 4 = 0 ∧ ¬ threeWalls 3 5 4 := by
  refine ⟨?_, ?_⟩
  · unfold energyNum; omega
  · intro h
    unfold threeWalls at h
    omega

theorem modsqg_two_d_interior : threeWalls 2 5 8 ∧ 0 < dilNum 2 5 8 := by
  refine ⟨?_, ?_⟩
  · unfold threeWalls; omega
  · unfold dilNum; omega

theorem modsqg_three_d_subcritical : dilNum 3 5 8 < 0 ∧ ¬ threeWalls 3 5 8 := by
  refine ⟨?_, ?_⟩
  · unfold dilNum; omega
  · intro h
    have hneg : dilNum 3 5 8 < 0 := by unfold dilNum; omega
    have hpos : 0 < dilNum 3 5 8 := (dil_pos_iff 3 5 8).2 h.2.1
    omega

/-! ## Glide group and parity action

`G` generates a cyclic group of order `2 (m + 1)`. The half-period relation is `G² = T`,
and `T` has order `m + 1`. The order depends on the symmetry index `m` and is never fixed.
-/

def glideOrder (m : Nat) : Nat := 2 * (m + 1)

def gadd (m i j : Nat) : Nat := (i + j) % glideOrder m

def gElem (m k : Nat) : Nat := k % glideOrder m

theorem glideOrder_pos (m : Nat) : 0 < glideOrder m := by
  unfold glideOrder
  omega

theorem glideOrder_even (m : Nat) : glideOrder m = 2 * (m + 1) := rfl

theorem gadd_comm (m i j : Nat) : gadd m i j = gadd m j i := by
  unfold gadd
  rw [Nat.add_comm]

theorem gadd_zero (m i : Nat) : gadd m i 0 = gElem m i := by
  unfold gadd gElem
  rw [Nat.add_zero]

theorem gadd_assoc (m i j k : Nat) :
    gadd m (gadd m i j) k = gadd m i (gadd m j k) := by
  unfold gadd
  have hn : 0 < glideOrder m := glideOrder_pos m
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- `G² = T`, the time-period shift, as the group element `2`. -/
theorem g_square_eq_shift (m : Nat) : gadd m 1 1 = gElem m 2 := by
  unfold gadd gElem
  rfl

/-- `T^{m + 1} = 1`. -/
theorem shift_order (m : Nat) : gElem m (2 * (m + 1)) = 0 := by
  unfold gElem glideOrder
  exact Nat.mod_self (2 * (m + 1))

/-- `G` has order exactly `2 (m + 1)`: no smaller positive power is the identity. -/
theorem generator_order_exact (m k : Nat) (hk0 : 0 < k) (hk : k < glideOrder m) :
    gElem m k ≠ 0 := by
  unfold gElem
  rw [Nat.mod_eq_of_lt hk]
  omega

theorem two_mul_mod_two (k : Nat) : (2 * k) % 2 = 0 :=
  Nat.mul_mod_right 2 k

theorem two_mul_succ_mod_two (k : Nat) : (2 * k + 1) % 2 = 1 := by
  rw [Nat.add_mod, two_mul_mod_two]

inductive Sign where
  | plus
  | minus
deriving DecidableEq

namespace Sign

def mul : Sign → Sign → Sign
  | plus, s => s
  | minus, plus => minus
  | minus, minus => plus

def flip : Sign → Sign
  | plus => minus
  | minus => plus

theorem mul_comm (a b : Sign) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : Sign) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem plus_mul (a : Sign) : mul plus a = a := by
  cases a <;> rfl

theorem mul_plus (a : Sign) : mul a plus = a := by
  cases a <;> rfl

theorem mul_self (a : Sign) : mul a a = plus := by
  cases a <;> rfl

theorem mul_flip (a : Sign) : mul a (flip a) = minus := by
  cases a <;> rfl

theorem flip_mul_self (a : Sign) : mul (flip a) a = minus := by
  cases a <;> rfl

end Sign

/-- Character value of `G^k` when `G` itself acts by `σ`. -/
def signPow (σ : Sign) (k : Nat) : Sign :=
  match σ with
  | Sign.plus => Sign.plus
  | Sign.minus => if k % 2 = 0 then Sign.plus else Sign.minus

theorem signPow_plus (k : Nat) : signPow Sign.plus k = Sign.plus := rfl

theorem signPow_minus_even (k : Nat) : signPow Sign.minus (2 * k) = Sign.plus := by
  unfold signPow
  rw [two_mul_mod_two]
  exact ite_eq_left rfl

theorem signPow_minus_odd (k : Nat) : signPow Sign.minus (2 * k + 1) = Sign.minus := by
  unfold signPow
  rw [two_mul_succ_mod_two]
  exact ite_eq_right (Nat.succ_ne_zero 0)

theorem signPow_period (σ : Sign) (m : Nat) : signPow σ (glideOrder m) = Sign.plus := by
  cases σ with
  | plus => rfl
  | minus =>
    rw [glideOrder_even]
    exact signPow_minus_even (m + 1)

def prodSign : List Sign → Sign
  | [] => Sign.plus
  | s :: rest => Sign.mul s (prodSign rest)

theorem prodSign_nil : prodSign [] = Sign.plus := rfl

theorem prodSign_cons (s : Sign) (xs : List Sign) :
    prodSign (s :: xs) = Sign.mul s (prodSign xs) := rfl

theorem prodSign_append (xs ys : List Sign) :
    prodSign (xs ++ ys) = Sign.mul (prodSign xs) (prodSign ys) := by
  induction xs with
  | nil =>
    simp [prodSign, Sign.plus_mul]
  | cons s xs ih =>
    simp [prodSign, ih, Sign.mul_assoc]

def actList (σ : Sign) : List Sign → List Sign
  | [] => []
  | s :: rest => Sign.mul σ s :: actList σ rest

theorem actList_plus (xs : List Sign) : actList Sign.plus xs = xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    simp [actList, Sign.plus_mul, ih]

theorem actList_involutive (xs : List Sign) :
    actList Sign.minus (actList Sign.minus xs) = xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    cases s <;> simp [actList, Sign.mul, ih]

theorem succ_mod_two_zero (n : Nat) (h : n % 2 = 0) : (n + 1) % 2 = 1 := by
  rw [Nat.add_mod, h]

theorem succ_mod_two_one (n : Nat) (h : n % 2 = 1) : (n + 1) % 2 = 0 := by
  rw [Nat.add_mod, h]

theorem mod_two_dichotomy (n : Nat) : n % 2 = 0 ∨ n % 2 = 1 := by
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide : 0 < 2)
  omega

theorem signPow_succ (n : Nat) :
    signPow Sign.minus (n + 1) = Sign.mul Sign.minus (signPow Sign.minus n) := by
  unfold signPow
  rcases mod_two_dichotomy n with h | h
  · rw [h, succ_mod_two_zero n h, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero 0)]
    rfl
  · rw [h, succ_mod_two_one n h, ite_eq_right (Nat.succ_ne_zero 0), ite_eq_left rfl]
    rfl

theorem prod_act (σ : Sign) (xs : List Sign) :
    prodSign (actList σ xs) = Sign.mul (signPow σ xs.length) (prodSign xs) := by
  induction xs with
  | nil =>
    cases σ <;> rfl
  | cons s xs ih =>
    cases σ with
    | plus =>
      simp [actList, prodSign, signPow, Sign.plus_mul, ih]
    | minus =>
      simp only [actList, prodSign_cons, List.length]
      rw [ih, signPow_succ xs.length]
      cases s <;> cases signPow Sign.minus xs.length <;> cases prodSign xs <;> rfl

/-- Even-length monomials are invariant under a global sign flip. Odd-length monomials flip. -/
theorem even_monomial_invariant (xs : List Sign) (k : Nat) (hlen : xs.length = 2 * k) :
    prodSign (actList Sign.minus xs) = prodSign xs := by
  rw [prod_act, hlen, signPow_minus_even, Sign.plus_mul]

theorem odd_monomial_flips (xs : List Sign) (k : Nat) (hlen : xs.length = 2 * k + 1) :
    prodSign (actList Sign.minus xs) = Sign.mul Sign.minus (prodSign xs) := by
  rw [prod_act, hlen, signPow_minus_odd]

/- Alternating orbit sum `∑_{j < n} (-1)^j v`. Vanishes on every even length. -/
def altSum : Nat → Int → Int
  | 0, _ => 0
  | n + 1, v => altSum n v + if n % 2 = 0 then v else -v

theorem altSum_even (k : Nat) (v : Int) : altSum (2 * k) v = 0 := by
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    have h0 : 2 * k + 1 = Nat.succ (2 * k) := by omega
    have h1 : 2 * (k + 1) = Nat.succ (2 * k + 1) := by omega
    have step1 : altSum (2 * k + 1) v = altSum (2 * k) v + v := by
      rw [h0]
      simp [altSum]
    have step2 : altSum (2 * (k + 1)) v = altSum (2 * k + 1) v + (-v) := by
      rw [h1]
      simp [altSum, two_mul_succ_mod_two]
    rw [step2, step1, ih]
    omega

/-- For every symmetry order, the alternating character sums to zero on the glide orbit. -/
theorem orbit_odd_character_vanishes (m : Nat) (v : Int) :
    altSum (glideOrder m) v = 0 := by
  rw [glideOrder_even]
  exact altSum_even (m + 1) v

def plainSum : Nat → Int → Int
  | 0, _ => 0
  | n + 1, v => plainSum n v + v

theorem plainSum_eq (n : Nat) (v : Int) : plainSum n v = (n : Int) * v := by
  induction n with
  | zero =>
    unfold plainSum
    simp [Int.zero_mul]
  | succ n ih =>
    unfold plainSum
    rw [ih]
    rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 by omega]
    rw [Int.add_mul, Int.one_mul]

theorem orbit_even_character (m : Nat) (v : Int) :
    plainSum (glideOrder m) v = (glideOrder m : Int) * v :=
  plainSum_eq (glideOrder m) v

/-! ## Field parities: vector, pseudovector, scalar, helicity

`det = plus` is orientation-preserving (`det R* = +1`). An orthogonal action sends a cross
product to `(R a) × (R b) = det · R (a × b)`, and `curl` contributes one more factor of `det`.
Output of a coupling must reproduce the parity of the time derivative of its target field.

Consequently Lorentz `(curl B) × B` is always even, ideal induction `curl (u × B)` carries
`εu * εB` with no leftover `det`, and Hall `curl ((curl B) × B)` carries exactly one `det`.
-/

/-- Cross product of two transformed fields. -/
def crossParity (det εa εb : Sign) : Sign := Sign.mul det (Sign.mul εa εb)

/-- Curl multiplies the field parity by `det`. -/
def curlParity (det εv : Sign) : Sign := Sign.mul det εv

def advOut (εu : Sign) : Sign := Sign.mul εu εu

/-- Lorentz `(curl B) × B`. -/
def lorOut (det εB : Sign) : Sign := crossParity det (curlParity det εB) εB

/-- Ideal induction `curl (u × B)`. -/
def indOut (det εu εB : Sign) : Sign := curlParity det (crossParity det εu εB)

/-- Hall `curl ((curl B) × B)`, the curl of the Lorentz vector. -/
def hallOut (det εB : Sign) : Sign := curlParity det (lorOut det εB)

def buoyOut (εθ εaxis : Sign) : Sign := Sign.mul εθ εaxis
def scalarAdvOut (εu εθ : Sign) : Sign := Sign.mul εu εθ
def kinOut (det εu : Sign) : Sign := Sign.mul εu (Sign.mul det εu)
def magOut (det εB : Sign) : Sign := Sign.mul (Sign.mul det εB) εB
def crossOut (εu εB : Sign) : Sign := Sign.mul εu εB

theorem advOut_plus (εu : Sign) : advOut εu = Sign.plus :=
  Sign.mul_self εu

theorem lorOut_plus (det εB : Sign) : lorOut det εB = Sign.plus := by
  cases det <;> cases εB <;> rfl

theorem indOut_mul (det εu εB : Sign) : indOut det εu εB = Sign.mul εu εB := by
  cases det <;> cases εu <;> cases εB <;> rfl

theorem hallOut_eq_det (det εB : Sign) : hallOut det εB = det := by
  cases det <;> cases εB <;> rfl

theorem kinOut_eq_det (det εu : Sign) : kinOut det εu = det := by
  cases det <;> cases εu <;> rfl

theorem magOut_eq_det (det εB : Sign) : magOut det εB = det := by
  cases det <;> cases εB <;> rfl

/-- MHD advection, Lorentz, and induction. The three couplings close for every orientation
and every magnetic parity if and only if the velocity is even. -/
def MhdOk (det εu εB : Sign) : Prop :=
  advOut εu = εu ∧ lorOut det εB = εu ∧ indOut det εu εB = εB

theorem mhdOk_iff (det εu εB : Sign) :
    MhdOk det εu εB ↔ εu = Sign.plus := by
  cases det <;> cases εu <;> cases εB <;>
    simp [MhdOk, advOut, lorOut, indOut, crossParity, curlParity, Sign.mul]

theorem mhd_independent_of_magnetic_parity (det εu εB εB' : Sign) :
    MhdOk det εu εB ↔ MhdOk det εu εB' := by
  rw [mhdOk_iff, mhdOk_iff]

theorem mhd_even_velocity_all_orientations (det εB : Sign) : MhdOk det Sign.plus εB := by
  simp [mhdOk_iff]

theorem mhd_odd_velocity_blocked (det εB : Sign) : ¬ MhdOk det Sign.minus εB := by
  intro h
  have hε : Sign.minus = Sign.plus := (mhdOk_iff det Sign.minus εB).1 h
  cases hε

/-- Hall on top of an equivariant MHD velocity. The outer curl forces `εB = det`. -/
def HallOk (det εu εB : Sign) : Prop :=
  MhdOk det εu εB ∧ hallOut det εB = εB

theorem hallOk_iff (det εu εB : Sign) :
    HallOk det εu εB ↔ εu = Sign.plus ∧ εB = det := by
  cases det <;> cases εu <;> cases εB <;>
    simp [HallOk, mhdOk_iff, hallOut, lorOut, curlParity, crossParity, Sign.mul]

/-- Orientation-preserving `R*` forces the Hall-compatible magnetic field to be even. -/
theorem preserving_axial_B_even (εu εB : Sign) :
    HallOk Sign.plus εu εB ↔ εu = Sign.plus ∧ εB = Sign.plus := by
  rw [hallOk_iff]

/-- Spatial inversion forces the Hall-compatible magnetic field to be the axial (odd) sector. -/
theorem reversing_axial_B_odd (εu εB : Sign) :
    HallOk Sign.minus εu εB ↔ εu = Sign.plus ∧ εB = Sign.minus := by
  rw [hallOk_iff]

theorem hall_breaks_preserving_odd_sector (εu : Sign) :
    ¬ HallOk Sign.plus εu Sign.minus := by
  intro h
  have hε := (hallOk_iff Sign.plus εu Sign.minus).1 h
  cases hε.2

theorem hall_keeps_reversing_axial : HallOk Sign.minus Sign.plus Sign.minus :=
  (hallOk_iff Sign.minus Sign.plus Sign.minus).2 ⟨rfl, rfl⟩

/-- Boussinesq: advection, scalar transport, and buoyancy `θ` along an axis of parity `εaxis`.
Equivariant iff `u` is even and `θ` carries the axis parity. `R* e₃ = -e₃` forces `θ` odd. -/
def BoussOk (εu εθ εaxis : Sign) : Prop :=
  advOut εu = εu ∧ scalarAdvOut εu εθ = εθ ∧ buoyOut εθ εaxis = εu

theorem boussOk_iff (εu εθ εaxis : Sign) :
    BoussOk εu εθ εaxis ↔ εu = Sign.plus ∧ εθ = εaxis := by
  cases εu <;> cases εθ <;> cases εaxis <;>
    simp [BoussOk, advOut, scalarAdvOut, buoyOut, Sign.mul]

/-- `R* e₃ = -e₃` forces the temperature in an equivariant Boussinesq coupling to be odd. -/
theorem gravity_temperature_odd (εu εθ : Sign) :
    BoussOk εu εθ Sign.minus ↔ εu = Sign.plus ∧ εθ = Sign.minus := by
  rw [boussOk_iff]

theorem boussinesq_odd_temperature : BoussOk Sign.plus Sign.minus Sign.minus := by
  simp [BoussOk, advOut, scalarAdvOut, buoyOut, Sign.mul]

theorem boussinesq_even_temperature_obstructed :
    ¬ BoussOk Sign.plus Sign.plus Sign.minus := by
  intro h
  have := (boussOk_iff Sign.plus Sign.plus Sign.minus).1 h
  cases this.2

def orbitSum (s : Sign) (v : Int) : Int :=
  match s with
  | Sign.plus => v + v
  | Sign.minus => v + -v

theorem orbitSum_plus (v : Int) : orbitSum Sign.plus v = 2 * v := by
  simp [orbitSum]
  omega

theorem orbitSum_minus (v : Int) : orbitSum Sign.minus v = 0 := by
  simp [orbitSum]
  omega

theorem kin_cancels_if_reversing (εu : Sign) (v : Int) :
    orbitSum (kinOut Sign.minus εu) v = 0 := by
  rw [kinOut_eq_det, orbitSum_minus]

theorem kin_doubles_if_preserving (εu : Sign) (v : Int) :
    orbitSum (kinOut Sign.plus εu) v = 2 * v := by
  rw [kinOut_eq_det, orbitSum_plus]

theorem mag_cancels_iff_reversing (det εB : Sign) (v : Int) (hv : v ≠ 0) :
    orbitSum (magOut det εB) v = 0 ↔ det = Sign.minus := by
  rw [magOut_eq_det]
  cases det <;> simp [orbitSum_plus, orbitSum_minus] <;> omega

theorem cross_cancels_iff (εu εB : Sign) (v : Int) (hv : v ≠ 0) :
    orbitSum (crossOut εu εB) v = 0 ↔ εu ≠ εB := by
  cases εu <;> cases εB <;> simp [crossOut, Sign.mul, orbitSum_plus, orbitSum_minus] <;> omega

/-- The Hall-compatible even magnetic sector keeps a nonzero cross-helicity sum. -/
theorem preserving_hall_cross_survives (v : Int) (hv : v ≠ 0) :
    HallOk Sign.plus Sign.plus Sign.plus ∧
      orbitSum (crossOut Sign.plus Sign.plus) v = 2 * v ∧
      orbitSum (crossOut Sign.plus Sign.plus) v ≠ 0 := by
  refine ⟨(hallOk_iff Sign.plus Sign.plus Sign.plus).2 ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp [crossOut, Sign.mul, orbitSum_plus]
  · simp [crossOut, Sign.mul, orbitSum_plus]
    omega

/-- The odd magnetic sector cancels cross-helicity, and orientation-preserving Hall leaves it. -/
theorem preserving_odd_cross_cancels_and_hall_blocks (v : Int) (hv : v ≠ 0) :
    ¬ HallOk Sign.plus Sign.plus Sign.minus ∧
      orbitSum (crossOut Sign.plus Sign.minus) v = 0 ∧ v ≠ 0 := by
  exact ⟨hall_breaks_preserving_odd_sector Sign.plus, by simp [crossOut, Sign.mul, orbitSum_minus], hv⟩

/-! ## Linearized monodromy as an integer 2×2 block matrix

Rows and columns are the `R*`-even and `R*`-odd sectors. `P = diag(1, -1)` is the parity
operator. A half-period operator block-diagonalizes iff it commutes with `P`. The full-period
monodromy is `H (P H P)`.
-/

structure Mat2 where
  ee : Int
  eo : Int
  oe : Int
  oo : Int
deriving DecidableEq

namespace Mat2

def mul (A B : Mat2) : Mat2 where
  ee := A.ee * B.ee + A.eo * B.oe
  eo := A.ee * B.eo + A.eo * B.oo
  oe := A.oe * B.ee + A.oo * B.oe
  oo := A.oe * B.eo + A.oo * B.oo

def ident : Mat2 := ⟨1, 0, 0, 1⟩
def parityOp : Mat2 := ⟨1, 0, 0, -1⟩

def IsDiag (A : Mat2) : Prop := A.eo = 0 ∧ A.oe = 0
def IsOff (A : Mat2) : Prop := A.ee = 0 ∧ A.oo = 0

theorem parity_sq : mul parityOp parityOp = ident := by
  simp [mul, parityOp, ident]

theorem mul_parity (A : Mat2) :
    mul A parityOp = ⟨A.ee, -A.eo, A.oe, -A.oo⟩ := by
  simp [mul, parityOp, Int.mul_one, Int.mul_zero,
    Int.add_zero, Int.zero_add, Int.mul_neg]

theorem parity_mul (A : Mat2) :
    mul parityOp A = ⟨A.ee, A.eo, -A.oe, -A.oo⟩ := by
  simp [mul, parityOp, Int.one_mul, Int.zero_mul,
    Int.add_zero, Int.zero_add, Int.neg_mul]

/-- Commuting with the parity operator is exactly the vanishing of the off-diagonal blocks. -/
theorem comm_parity_iff (A : Mat2) :
    mul A parityOp = mul parityOp A ↔ IsDiag A := by
  constructor
  · intro h
    have heo : (mul A parityOp).eo = (mul parityOp A).eo := by rw [h]
    have hoe : (mul A parityOp).oe = (mul parityOp A).oe := by rw [h]
    rw [mul_parity, parity_mul] at heo hoe
    refine ⟨?_, ?_⟩
    · -- `-A.eo = A.eo`
      change -A.eo = A.eo at heo
      omega
    · change A.oe = -A.oe at hoe
      omega
  · intro h
    rw [mul_parity, parity_mul]
    cases h with
    | intro heo hoe =>
      simp [heo, hoe]

theorem diag_mul_diag (A B : Mat2) (hA : IsDiag A) (hB : IsDiag B) :
    IsDiag (mul A B) ∧ (mul A B).ee = A.ee * B.ee ∧ (mul A B).oo = A.oo * B.oo := by
  rcases hA with ⟨hAeo, hAoe⟩
  rcases hB with ⟨hBeo, hBoe⟩
  simp [mul, IsDiag, hAeo, hAoe, hBeo, hBoe]

def conjParity (A : Mat2) : Mat2 := mul parityOp (mul A parityOp)

theorem conj_fixes_diag (A : Mat2) (h : IsDiag A) : conjParity A = A := by
  rcases A with ⟨ee, eo, oe, oo⟩
  rcases h with ⟨heo, hoe⟩
  change eo = 0 at heo
  change oe = 0 at hoe
  simp [conjParity, mul, parityOp, heo, hoe, Int.neg_neg, Int.mul_one, Int.one_mul,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add, Int.neg_zero, Int.mul_neg]

/-- Full-period monodromy of a block-diagonal half-step stays block-diagonal, and each
sector multiplier is the square of the half-step multiplier. -/
theorem full_monodromy_diag (H : Mat2) (h : IsDiag H) :
    let F := mul H (conjParity H)
    IsDiag F ∧ F.ee = H.ee * H.ee ∧ F.oo = H.oo * H.oo := by
  have hc : conjParity H = H := conj_fixes_diag H h
  simpa [hc] using diag_mul_diag H H h h

/-- A sector-swapping half-step (odd velocity background) squares to a diagonal full-period
monodromy, and the two sector multipliers agree. -/
theorem swap_full_equal (H : Mat2) (h : IsOff H) :
    let F := mul H H
    IsDiag F ∧ F.ee = F.oo := by
  rcases h with ⟨hee, hoo⟩
  refine ⟨?_, ?_⟩
  · simp [mul, IsDiag, hee, hoo]
  · simp [mul, hee, hoo, Int.mul_comm]

def det (A : Mat2) : Int := A.ee * A.oo - A.eo * A.oe

theorem det_mul (A B : Mat2) : det (mul A B) = det A * det B := by
  cases A
  cases B
  simp only [det, mul]
  grind

theorem det_parityOp : det parityOp = -1 := by
  unfold det parityOp
  decide

theorem det_conjParity (A : Mat2) : det (conjParity A) = det A := by
  have hmul : det (mul A parityOp) = det A * det parityOp := det_mul A parityOp
  have hconj : det (conjParity A) = det parityOp * det (mul A parityOp) := by
    simpa [conjParity] using det_mul parityOp (mul A parityOp)
  rw [hconj, hmul, det_parityOp]
  grind

/-- Full-period Floquet determinant `det (H (P H P)) = (det H)²`, for every block matrix. -/
theorem floquet_det_square (H : Mat2) :
    det (mul H (conjParity H)) = det H * det H := by
  rw [det_mul, det_conjParity]

theorem floquet_diag_det (H : Mat2) (h : IsDiag H) :
    det (mul H (conjParity H)) = (H.ee * H.oo) * (H.ee * H.oo) := by
  have hs := floquet_det_square H
  rcases h with ⟨heo, hoe⟩
  rw [hs]
  unfold det
  rw [heo, hoe]
  grind

end Mat2

/-! ## Smooth bracket weight versus singular Hardy weight

`high` stands for `⟨y⟩^{2w}` and `low` for `⟨y⟩^{2w - 2}`, linked by `⟨y⟩² = s`:
`high = s * low`. The radial identity is
`div(y ⟨y⟩^{2w}) = (d + 2w) ⟨y⟩^{2w} - 2w ⟨y⟩^{2w - 2}`.
-/

theorem div_polynomial (d : Nat) (w s low : Int) :
    (d : Int) * (s * low) + 2 * w * ((s - 1) * low) =
      ((d : Int) + 2 * w) * (s * low) - 2 * w * low := by
  have hsub : (s - 1) * low = s * low - low := by
    rw [Int.sub_mul, Int.one_mul]
  rw [hsub]
  have hdist : 2 * w * (s * low - low) = 2 * w * (s * low) - 2 * w * low :=
    Int.mul_sub (2 * w) (s * low) low
  rw [hdist]
  have hassoc : (d : Int) * (s * low) + (2 * w * (s * low) - 2 * w * low) =
      (d : Int) * (s * low) + 2 * w * (s * low) - 2 * w * low :=
    (Int.add_sub_assoc ((d : Int) * (s * low)) (2 * w * (s * low)) (2 * w * low)).symm
  rw [hassoc]
  have hfac : (d : Int) * (s * low) + 2 * w * (s * low) =
      ((d : Int) + 2 * w) * (s * low) :=
    (Int.add_mul ((d : Int)) (2 * w) (s * low)).symm
  rw [hfac]

structure Shell where
  s : Int
  low : Int
  high : Int
  link : high = s * low

def divDrift (d : Nat) (w : Int) (sh : Shell) : Int :=
  (d : Int) * sh.high + 2 * w * ((sh.s - 1) * sh.low)

theorem divDrift_identity (d : Nat) (w : Int) (sh : Shell) :
    divDrift d w sh = ((d : Int) + 2 * w) * sh.high - 2 * w * sh.low := by
  unfold divDrift
  rw [sh.link]
  exact div_polynomial d w sh.s sh.low

/-- The correction coefficient in front of `⟨y⟩^{2w - 2}` is exactly `-2w`, whose size is `2 |w|`. -/
def absInt (a : Int) : Int := if a < 0 then -a else a

theorem absInt_nonneg (a : Int) : 0 ≤ absInt a := by
  unfold absInt
  split
  · omega
  · omega

theorem absInt_zero_iff (a : Int) : absInt a = 0 ↔ a = 0 := by
  unfold absInt
  split <;> omega

theorem absInt_neg (a : Int) : absInt (-a) = absInt a := by
  unfold absInt
  by_cases h : a < 0
  · have h2 : ¬ -a < 0 := by omega
    simp [h]
    omega
  · by_cases h0 : a = 0
    · simp [h0]
    · have ha : 0 < a := by omega
      have hneg : -a < 0 := by omega
      simp [h]
      omega

theorem absInt_two_mul (a : Int) : absInt (2 * a) = 2 * absInt a := by
  unfold absInt
  by_cases h : a < 0
  · have h2 : 2 * a < 0 := by omega
    simp [h, h2]
    omega
  · have h2 : ¬ 2 * a < 0 := by omega
    simp [h, h2]

def interiorCoeff (w : Int) : Int := -2 * w

theorem interior_coeff_size (w : Int) : absInt (interiorCoeff w) = 2 * absInt w := by
  unfold interiorCoeff
  have h : -2 * w = 2 * (-w) := by omega
  rw [h, absInt_two_mul, absInt_neg]

/-- For `w ≤ 0`, `s ≥ 1`, and `low ≥ 0`, the interior correction is nonnegative and at most
`2 |w|` times the smooth weight. It does not blow up at the origin `s = 1`. -/
theorem interior_defect_bound (w s low : Int) (hw : w ≤ 0) (hs : 1 ≤ s) (hl : 0 ≤ low) :
    0 ≤ -2 * w * low ∧
      -2 * w * low ≤ 2 * (-w) * (s * low) ∧
      s * low - low = (s - 1) * low := by
  have hcoef : 0 ≤ -w := by omega
  have hrew : -2 * w = 2 * (-w) := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hrew]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega : (0 : Int) ≤ 2) hcoef) hl
  · have hlow : low ≤ s * low := by
      have hmul := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ s) hl
      simpa [Int.one_mul] using hmul
    have hc : 0 ≤ 2 * (-w) := Int.mul_nonneg (by omega : (0 : Int) ≤ 2) hcoef
    have hmul := Int.mul_le_mul_of_nonneg_left hlow hc
    rw [hrew]
    simpa [Int.mul_assoc] using hmul
  · calc
      s * low - low = s * low - 1 * low := by rw [Int.one_mul]
      _ = (s - 1) * low := (Int.sub_mul s 1 low).symm

/-- Singular Hardy numerator `(d - 2)²`. The constant in the inequality is this over 4.
At `d = 2` it is zero, so there is no positive singular barrier. -/
def hardyNum (d : Int) : Int := (d - 2) * (d - 2)

theorem hardy_zero_iff (d : Int) : hardyNum d = 0 ↔ d = 2 := by
  unfold hardyNum
  constructor
  · intro h
    have : d - 2 = 0 ∨ d - 2 = 0 := (Int.mul_eq_zero).1 h
    omega
  · intro h
    simp [h]

theorem hardy_d2_zero : hardyNum 2 = 0 := by
  unfold hardyNum
  omega

theorem hardy_d3_quarter_num : hardyNum 3 = 1 ∧ Frac.equiv ⟨hardyNum 3, 4, by omega⟩ Frac.quarter := by
  refine ⟨?_, ?_⟩
  · unfold hardyNum; omega
  · rw [Frac.equiv_quarter_iff]
    unfold hardyNum
    rw [Int.one_mul]
    omega

theorem hardy_d4_one : hardyNum 4 = 4 ∧ Frac.equiv ⟨hardyNum 4, 4, by omega⟩ ⟨1, 1, by omega⟩ := by
  refine ⟨?_, ?_⟩
  · unfold hardyNum; omega
  · unfold Frac.equiv hardyNum
    show (4 : Int) * 1 = 1 * 4
    omega

theorem smooth_defect_positive_vs_hardy_zero (w : Int) (hw : w ≠ 0) :
    hardyNum 2 < 2 * absInt w := by
  rw [hardy_d2_zero]
  have : 1 ≤ absInt w := by
    have h0 : absInt w ≠ 0 := by
      intro h
      exact hw ((absInt_zero_iff w).1 h)
    have : 0 < absInt w := by
      have hn := absInt_nonneg w
      omega
    omega
  omega

/-- `4u ≤ (1 + u)²` for `u ≥ 0`, so `u / (1 + u)² ≤ 1/4`. The cleared gap is a square. -/
theorem bracket_potential_bound (u : Int) (hu : 0 ≤ u) :
    0 ≤ u ∧ 4 * u ≤ (1 + u) * (1 + u) := by
  refine ⟨hu, ?_⟩
  have hsq : (1 + u) * (1 + u) - 4 * u = (u - 1) * (u - 1) := by grind
  have hnn : 0 ≤ (u - 1) * (u - 1) := by
    rcases Int.lt_trichotomy (u - 1) 0 with h | h | h
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
    · simp [h]
    · exact Int.le_of_lt (Int.mul_pos h h)
  omega

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.lt_trichotomy a 0 with h | rfl | h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
  · simp
  · exact Int.le_of_lt (Int.mul_pos h h)

theorem smooth_potential_le_quarter (w u : Int) (hu : 0 ≤ u) :
    w * w * (4 * u) ≤ w * w * ((1 + u) * (1 + u)) := by
  have hpot := (bracket_potential_bound u hu).2
  exact Int.mul_le_mul_of_nonneg_left hpot (sq_nonneg w)

/-- Origin: a negative singular power has vanishing denominator, while `(1 + 0)^w = 1`. -/
theorem singular_origin_pole (w : Nat) (hw : 0 < w) :
    (0 : Nat) ^ w = 0 ∧ (1 : Nat) ^ w = 1 := by
  exact ⟨Nat.zero_pow hw, Nat.one_pow w⟩

theorem sq_ge_one_of_ne_zero (a : Int) (h : a ≠ 0) : 1 ≤ a * a := by
  have ha : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h
  have hpos : 1 ≤ a.natAbs := Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha)
  have hmul : 1 ≤ a.natAbs * a.natAbs := by
    have : 1 * 1 ≤ a.natAbs * a.natAbs := Nat.mul_le_mul hpos hpos
    simpa using this
  have hcast : (1 : Int) ≤ ((a.natAbs * a.natAbs : Nat) : Int) := by omega
  simpa [Int.natAbs_mul_self'] using hcast

/-- Singular shell remainder `-w² r`. With Hardy constant 0, nothing stops it from
going to `-∞` as the radius grows, for every `w ≠ 0`. -/
def singularRemainder (w : Int) (r : Nat) : Int := -(w * w) * (r : Int)

theorem singular_unbounded_below (w : Int) (hw : w ≠ 0) (M : Int) :
    ∃ r : Nat, 0 < r ∧ singularRemainder w r < M := by
  refine ⟨M.natAbs + 1, Nat.succ_pos _, ?_⟩
  have hsq : 1 ≤ w * w := sq_ge_one_of_ne_zero w hw
  have hr : (0 : Int) ≤ ((M.natAbs + 1 : Nat) : Int) := Int.natCast_nonneg _
  have hge : ((M.natAbs + 1 : Nat) : Int) ≤ w * w * ((M.natAbs + 1 : Nat) : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hsq hr
    simpa using this
  have hle : -(w * w * ((M.natAbs + 1 : Nat) : Int)) ≤ -((M.natAbs + 1 : Nat) : Int) :=
    Int.neg_le_neg hge
  have habs : -M ≤ (M.natAbs : Int) := by
    simpa [Int.natAbs_neg] using (Int.le_natAbs (a := -M))
  have hstep : (M.natAbs : Int) < ((M.natAbs + 1 : Nat) : Int) := by omega
  have hltAbs : -M < ((M.natAbs + 1 : Nat) : Int) := Int.lt_of_le_of_lt habs hstep
  have hstrict : -((M.natAbs + 1 : Nat) : Int) < M := by
    simpa [Int.neg_neg] using Int.neg_lt_neg hltAbs
  have hassoc : singularRemainder w (M.natAbs + 1) =
      -(w * w * ((M.natAbs + 1 : Nat) : Int)) := by
    unfold singularRemainder
    exact Int.neg_mul (w * w) ((M.natAbs + 1 : Nat) : Int)
  rw [hassoc]
  exact Int.lt_of_le_of_lt hle hstrict

/-! ## Exterior coercivity coefficient

`κ = 2 c₀ - (d + 2w)/2` with `c₀ = cNum / cDen` and `w = wNum / wDen`.
`lambdaGen` is the raw abscissa `-p + μ (d/2 + w)`.
When `c₀ = p / (2μ)`, the numerators satisfy `kappaNum = -2 * lambdaGenNum`.
-/

def kappaNum (cNum cDen : Int) (d : Nat) (wNum : Int) (wDen : Nat) : Int :=
  4 * cNum * (wDen : Int) - cDen * ((d : Int) * (wDen : Int) + 2 * wNum)

def kappaDen (cDen : Int) (wDen : Nat) : Int :=
  2 * cDen * (wDen : Int)

def lambdaGenNum (pNum pDen μNum μDen : Int) (d : Nat) (wNum : Int) (wDen : Nat) : Int :=
  -2 * pNum * μDen * (wDen : Int) + μNum * pDen * ((d : Int) * (wDen : Int) + 2 * wNum)

def lambdaGenDen (pDen μDen : Int) (wDen : Nat) : Int :=
  2 * pDen * μDen * (wDen : Int)

theorem kappa_num_neg_two_lambda (pNum pDen μNum μDen : Int) (d : Nat)
    (wNum : Int) (wDen : Nat) :
    kappaNum (pNum * μDen) (pDen * (2 * μNum)) d wNum wDen =
      -2 * lambdaGenNum pNum pDen μNum μDen d wNum wDen := by
  unfold kappaNum lambdaGenNum
  grind

theorem kappa_pos_iff_lambda_neg (pNum pDen μNum μDen : Int) (d : Nat)
    (wNum : Int) (wDen : Nat) :
    0 < kappaNum (pNum * μDen) (pDen * (2 * μNum)) d wNum wDen ↔
      lambdaGenNum pNum pDen μNum μDen d wNum wDen < 0 := by
  rw [kappa_num_neg_two_lambda]
  generalize lambdaGenNum pNum pDen μNum μDen d wNum wDen = L
  omega

theorem kappaDen_pos_of_rescale (pDen μNum : Int) (wDen : Nat)
    (hp : 0 < pDen) (hμ : 0 < μNum) (hw : 0 < wDen) :
    0 < kappaDen (pDen * (2 * μNum)) wDen := by
  unfold kappaDen
  have h2 : (0 : Int) < 2 := by omega
  have hμ2 : 0 < 2 * μNum := Int.mul_pos h2 hμ
  have hc : 0 < pDen * (2 * μNum) := Int.mul_pos hp hμ2
  have h2c : 0 < 2 * (pDen * (2 * μNum)) := Int.mul_pos h2 hc
  have hwI : (0 : Int) < (wDen : Int) := by omega
  exact Int.mul_pos h2c hwI

theorem lambdaDen_pos (pDen μDen : Int) (wDen : Nat)
    (hp : 0 < pDen) (hμ : 0 < μDen) (hw : 0 < wDen) :
    0 < lambdaGenDen pDen μDen wDen := by
  unfold lambdaGenDen
  have h2 : (0 : Int) < 2 := by omega
  have hwI : (0 : Int) < (wDen : Int) := by omega
  have h2p : 0 < 2 * pDen := Int.mul_pos h2 hp
  have h2pm : 0 < 2 * pDen * μDen := Int.mul_pos h2p hμ
  exact Int.mul_pos h2pm hwI

/-- NS: `c₀ = 1/2`. Positive iff `w < (2 - d)/2`. -/
theorem ns_kappa_pos_iff (d : Nat) (wNum : Int) (wDen : Nat) (_hw : 0 < wDen) :
    0 < kappaNum 1 2 d wNum wDen ↔
      (d : Int) * (wDen : Int) + 2 * wNum < 2 * (wDen : Int) := by
  unfold kappaNum
  omega

/-- Boussinesq temperature: `c₀ = 3/2`. Positive iff `w < (6 - d)/2`. -/
theorem bouss_kappa_pos_iff (d : Nat) (wNum : Int) (wDen : Nat) (_hw : 0 < wDen) :
    0 < kappaNum 3 2 d wNum wDen ↔
      (d : Int) * (wDen : Int) + 2 * wNum < 6 * (wDen : Int) := by
  unfold kappaNum
  omega

/-- At equal `(d, w)`, the Boussinesq coefficient exceeds the NS coefficient by exactly 2. -/
theorem bouss_exceeds_ns_by_two (d : Nat) (wNum : Int) (wDen : Nat) (hw : 0 < wDen) :
    kappaNum 3 2 d wNum wDen - kappaNum 1 2 d wNum wDen = 8 * (wDen : Int) ∧
      kappaDen 2 wDen = 4 * (wDen : Int) ∧
      Frac.equiv ⟨8 * (wDen : Int), kappaDen 2 wDen, by unfold kappaDen; omega⟩ ⟨2, 1, by omega⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold kappaNum; omega
  · unfold kappaDen; omega
  · unfold Frac.equiv kappaDen
    show (8 * (wDen : Int)) * 1 = 2 * (2 * 2 * (wDen : Int))
    grind

theorem ns3_threshold (wNum : Int) (wDen : Nat) (hw : 0 < wDen) :
    0 < kappaNum 1 2 3 wNum wDen ↔ 2 * wNum < -1 * (wDen : Int) := by
  rw [ns_kappa_pos_iff 3 wNum wDen hw]
  omega

theorem bouss3_threshold (wNum : Int) (wDen : Nat) (hw : 0 < wDen) :
    0 < kappaNum 3 2 3 wNum wDen ↔ 2 * wNum < 3 * (wDen : Int) := by
  rw [bouss_kappa_pos_iff 3 wNum wDen hw]
  omega

/-- Rescaled modified-SQG drift: `p = -1/5`, `μ = 4/5`, so `c₀ = p/(2μ) = -1/8`. -/
theorem msqg_c0_neg_eighth :
    Frac.equiv ⟨(-1) * 5, 5 * (2 * 4), by omega⟩ Frac.negEighth := by
  rw [Frac.equiv_negEighth_iff]
  omega

theorem msqg_kappa_pos_iff (wNum : Int) (wDen : Nat) (_hw : 0 < wDen) :
    0 < kappaNum (-1) 8 2 wNum wDen ↔ 4 * wNum < -5 * (wDen : Int) := by
  unfold kappaNum
  omega

theorem msqg_lambda_raw (wNum : Int) (wDen : Nat) :
    lambdaGenNum (-1) 5 4 5 2 wNum wDen = 10 * (5 * (wDen : Int) + 4 * wNum) ∧
      lambdaGenDen 5 5 wDen = 50 * (wDen : Int) := by
  unfold lambdaGenNum lambdaGenDen
  omega

theorem msqg_lambda_eq_one_plus (wNum : Int) (wDen : Nat) (hw : 0 < wDen) :
    Frac.equiv ⟨lambdaGenNum (-1) 5 4 5 2 wNum wDen, lambdaGenDen 5 5 wDen, by
        unfold lambdaGenDen
        have h2 : (0 : Int) < 2 := by omega
        have h5 : (0 : Int) < 5 := by omega
        have hwI : (0 : Int) < (wDen : Int) := by omega
        exact Int.mul_pos (Int.mul_pos (Int.mul_pos h2 h5) h5) hwI⟩
      ⟨5 * (wDen : Int) + 4 * wNum, 5 * (wDen : Int), by omega⟩ := by
  unfold Frac.equiv
  have h := msqg_lambda_raw wNum wDen
  show lambdaGenNum (-1) 5 4 5 2 wNum wDen * (5 * (wDen : Int)) =
      (5 * (wDen : Int) + 4 * wNum) * lambdaGenDen 5 5 wDen
  rw [h.1, h.2]
  grind

theorem msqg_kappa_iff_weight (wNum : Int) (wDen : Nat) (hw : 0 < wDen) :
    0 < kappaNum (-1) 8 2 wNum wDen ↔
      Frac.lt ⟨wNum, (wDen : Int), by omega⟩ Frac.negFiveFourths := by
  rw [msqg_kappa_pos_iff wNum wDen hw, Frac.lt_negFiveFourths_iff]
  omega

theorem msqg_threshold_zero : kappaNum (-1) 8 2 (-5) 4 = 0 := by
  unfold kappaNum
  omega

theorem msqg_three_halves_pos : 0 < kappaNum (-1) 8 2 (-3) 2 := by
  unfold kappaNum
  omega

theorem msqg_matches_general_sign (wNum : Int) (wDen : Nat) :
    0 < kappaNum ((-1) * 5) (5 * (2 * 4)) 2 wNum wDen ↔
      lambdaGenNum (-1) 5 4 5 2 wNum wDen < 0 :=
  kappa_pos_iff_lambda_neg (-1) 5 4 5 2 wNum wDen

/-- `λ(w) = 1 + (4/5) w < 0` if and only if `w < -5/4`. -/
theorem msqg_lambda_neg_iff_weight (wNum : Int) (wDen : Nat) (hw : 0 < wDen) :
    lambdaGenNum (-1) 5 4 5 2 wNum wDen < 0 ↔
      Frac.lt ⟨wNum, (wDen : Int), by omega⟩ Frac.negFiveFourths := by
  have hraw := msqg_lambda_raw wNum wDen
  have _den : 0 < wDen := hw
  rw [hraw.1, Frac.lt_negFiveFourths_iff]
  have h10 : (0 : Int) < 10 := by omega
  constructor
  · intro hlt
    have hscaled : 10 * (5 * (wDen : Int) + 4 * wNum) < 10 * 0 := by
      simpa [Int.mul_zero] using hlt
    have hsum : 5 * (wDen : Int) + 4 * wNum < 0 :=
      Int.lt_of_mul_lt_mul_left hscaled (Int.le_of_lt h10)
    omega
  · intro hlt
    have hsum : 5 * (wDen : Int) + 4 * wNum < 0 := by omega
    have hneg : 10 * (5 * (wDen : Int) + 4 * wNum) < 0 :=
      Int.mul_neg_of_pos_of_neg h10 hsum
    exact hneg

/-! ## Dilation density, interior level, and the bracket gap

`κ = c₀ - μ (d + 2w) / 2` and the origin value `c₀ - μ d / 2` are the two coefficients in
`κ ⟨y⟩^{2w} + (μ w) ⟨y⟩^{2w-2} = ⟨y⟩^{2w-2} (κ |y|² + (c₀ - μ d / 2))`.
Clearing the factor `1/2` gives the integer pair `(2κ, 2 · interior)`.
When `μ = 1/2`, that `2κ` is `2 c₀ - (d + 2w) / 2`.
-/

def twoKappa (c0 μ : Int) (d : Nat) (w : Int) : Int :=
  2 * c0 - μ * ((d : Int) + 2 * w)

def twoInterior (c0 μ : Int) (d : Nat) : Int :=
  2 * c0 - μ * (d : Int)

theorem twoKappa_split (c0 μ : Int) (d : Nat) (w : Int) :
    twoKappa c0 μ d w = twoInterior c0 μ d - 2 * μ * w := by
  unfold twoKappa twoInterior
  grind

theorem dilation_density_factor (c0 μ : Int) (d : Nat) (w s : Int) :
    twoKappa c0 μ d w * (1 + s) + 2 * μ * w =
      twoKappa c0 μ d w * s + twoInterior c0 μ d := by
  unfold twoKappa twoInterior
  grind

/-- For `μ = 1/2`, `N = 4 c₀ - (d + 2w)` satisfies `N/2 = 2 c₀ - (d + 2w)/2` and `N/4 = κ`. -/
theorem half_mu_brief_is_twice_kappa (c0 : Int) (d : Nat) (w : Int) :
    let N := 4 * c0 - ((d : Int) + 2 * w)
    Frac.equiv ⟨N, 2, by omega⟩ ⟨2 * N, 4, by omega⟩ := by
  dsimp
  unfold Frac.equiv
  grind

def interiorNum (cNum μNum : Int) (d : Nat) (cDen μDen : Int) : Int :=
  2 * cNum * μDen - μNum * cDen * (d : Int)

def interiorDen (cDen μDen : Int) : Int :=
  2 * cDen * μDen

/-- Modified SQG interior level `c₀ - μ d / 2 = -1/5 - (4/5) · 1 = -1`. It does not depend on `w`. -/
theorem msqg_interior_eq_neg_one :
    interiorNum (-1) 4 2 5 5 = -50 ∧
      interiorDen 5 5 = 50 ∧
      Frac.equiv ⟨interiorNum (-1) 4 2 5 5, interiorDen 5 5, by unfold interiorDen; omega⟩ ⟨-1, 1, by omega⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold interiorNum; omega
  · unfold interiorDen; omega
  · unfold Frac.equiv interiorNum interiorDen
    grind

/-- Cleared form of `1/4 - u/(1+u)² = (1-u)² / (4 (1+u)²)` for `u ≥ 0`. -/
theorem bracket_gap_identity (u : Int) (hu : 0 ≤ u) :
    (1 + u) * (1 + u) - 4 * u = (1 - u) * (1 - u) ∧
      Frac.equiv
        ⟨(1 + u) * (1 + u) - 4 * u,
          4 * (1 + u) * (1 + u), by
            have h1 : (0 : Int) < 1 + u := by omega
            exact Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 4) h1) h1⟩
        ⟨(1 - u) * (1 - u), 4 * (1 + u) * (1 + u), by
            have h1 : (0 : Int) < 1 + u := by omega
            exact Int.mul_pos (Int.mul_pos (by omega : (0 : Int) < 4) h1) h1⟩ := by
  have hgap : (1 + u) * (1 + u) - 4 * u = (1 - u) * (1 - u) := by grind
  refine ⟨hgap, ?_⟩
  unfold Frac.equiv
  rw [hgap]

theorem bracket_gap_sharp_at_one : (1 + 1) * (1 + 1) - 4 * 1 = 0 := by omega

/-! ## Boussinesq and Navier–Stokes abscissae

`λ_θ(w) = -p + μ (d/2 + w)`. For Boussinesq, `p = 3/2`, `μ = 1/2`, `d = 3`,
so `λ_θ(w) = -3/4 + w/2`. At the NS weight `w = -1/2` this is `-1`.
The same weight gives `λ = 0` for Navier–Stokes `p = μ = 1/2`.
-/

theorem bouss_lambda_shape (wNum : Int) (wDen : Nat) (hw : 0 < wDen) :
    Frac.equiv
      ⟨lambdaGenNum 3 2 1 2 3 wNum wDen,
        lambdaGenDen 2 2 wDen, by
          unfold lambdaGenDen
          have h2 : (0 : Int) < 2 := by omega
          have hwI : (0 : Int) < (wDen : Int) := by omega
          exact Int.mul_pos (Int.mul_pos (Int.mul_pos h2 h2) h2) hwI⟩
      ⟨2 * wNum - 3 * (wDen : Int), 4 * (wDen : Int), by omega⟩ := by
  unfold Frac.equiv
  have hnum : lambdaGenNum 3 2 1 2 3 wNum wDen = 2 * (2 * wNum - 3 * (wDen : Int)) := by
    unfold lambdaGenNum
    omega
  have hden : lambdaGenDen 2 2 wDen = 2 * (4 * (wDen : Int)) := by
    unfold lambdaGenDen
    omega
  dsimp only [Frac.equiv]
  rw [hnum, hden]
  grind

theorem bouss_lambda_at_neg_half :
    lambdaGenNum 3 2 1 2 3 (-1) 2 = -16 ∧
      lambdaGenDen 2 2 2 = 16 ∧
      Frac.equiv ⟨lambdaGenNum 3 2 1 2 3 (-1) 2, lambdaGenDen 2 2 2, by
        unfold lambdaGenDen; omega⟩ ⟨-1, 1, by omega⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lambdaGenNum; omega
  · unfold lambdaGenDen; omega
  · unfold Frac.equiv lambdaGenNum lambdaGenDen
    grind

theorem ns_lambda_at_neg_half :
    lambdaGenNum 1 2 1 2 3 (-1) 2 = 0 := by
  unfold lambdaGenNum
  omega

/-! ## Hardy trichotomy and the strict polynomial window

`((d - 2) / 2)² = (d - 2)² / 4`. The numerator vanishes at `d = 2`, equals `1` at `d = 3`,
and equals `4` at `d = 4`, so the constants are `0`, `1/4`, and `1`.
For `d ≥ 3` the strict window `-(d - 2)/2 < w < 2α - (d + 2)/2` has length `2α - 2`.
-/

theorem hardy_nonneg (d : Int) : 0 ≤ hardyNum d := by
  unfold hardyNum
  exact sq_nonneg (d - 2)

theorem hardy_trichotomy_low_dims :
    hardyNum 2 = 0 ∧
      hardyNum 3 = 1 ∧ Frac.equiv ⟨hardyNum 3, 4, by omega⟩ Frac.quarter ∧
      hardyNum 4 = 4 ∧ Frac.equiv ⟨hardyNum 4, 4, by omega⟩ ⟨1, 1, by omega⟩ ∧
      hardyNum 2 < hardyNum 3 ∧ hardyNum 3 < hardyNum 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hardy_d2_zero
  · unfold hardyNum; omega
  · rw [Frac.equiv_quarter_iff]
    unfold hardyNum
    rw [Int.one_mul]
    omega
  · unfold hardyNum; omega
  · unfold Frac.equiv hardyNum
    grind
  · unfold hardyNum; omega
  · unfold hardyNum; omega

theorem interval_length_d1 :
    Frac.equiv ⟨(3 : Int) - 2, 4, by omega⟩ Frac.quarter := by
  rw [Frac.equiv_quarter_iff]
  omega

theorem edges_step_by_quarter (d : Nat) (_hd : 2 ≤ d) :
    Frac.equiv ⟨((d + 1 : Nat) : Int) - (d : Int), 4, by omega⟩ Frac.quarter ∧
      Frac.equiv ⟨(((d + 1) + 2 : Nat) : Int) - ((d + 2 : Nat) : Int), 4, by omega⟩
        Frac.quarter := by
  refine ⟨?_, ?_⟩
  · rw [Frac.equiv_quarter_iff]; omega
  · rw [Frac.equiv_quarter_iff]; omega

/-- Gap numerator, over denominator `2 den`, of the strict window. It equals `4 (num - den)`. -/
theorem poly_window_gap (d num den : Nat) :
    (4 * (num : Int) - ((d + 2 : Nat) : Int) * (den : Int))
        - (-((d : Int) - 2) * (den : Int))
      = 4 * ((num : Int) - (den : Int)) := by
  grind

theorem poly_window_nonempty_iff (d num den : Nat) (_hden : 0 < den) :
    -((d : Int) - 2) * (den : Int) <
        4 * (num : Int) - ((d + 2 : Nat) : Int) * (den : Int) ↔
      (den : Int) < (num : Int) := by
  have hgap := poly_window_gap d num den
  constructor
  · intro h
    omega
  · intro h
    omega

theorem poly_window_length (num den : Nat) (hden : 0 < den) :
    Frac.equiv ⟨4 * ((num : Int) - (den : Int)), 2 * (den : Int), by omega⟩
      ⟨2 * ((num : Int) - (den : Int)), (den : Int), by omega⟩ := by
  unfold Frac.equiv
  grind

theorem alpha_one_endpoints_meet (d : Nat) :
    4 * (1 : Int) - ((d + 2 : Nat) : Int) * 1 = -((d : Int) - 2) := by
  omega

theorem drift_edge_below_positive_hardy (d num den : Nat) (hd : 3 ≤ d)
    (hL : 4 * num < (d + 2) * den) :
    4 * (num : Int) - ((d + 2 : Nat) : Int) * (den : Int) <
      ((d : Int) - 2) * (den : Int) := by
  cases den with
  | zero => simp at hL
  | succ n =>
    have hneg : 4 * (num : Int) - ((d + 2 : Nat) : Int) * ((n + 1 : Nat) : Int) < 0 := by
      have hI : ((4 * num : Nat) : Int) < (((d + 2) * (n + 1) : Nat) : Int) := Int.ofNat_lt.mpr hL
      rw [Int.natCast_mul, Int.natCast_mul] at hI
      omega
    have hpos : (0 : Int) < ((d : Int) - 2) * ((n + 1 : Nat) : Int) :=
      Int.mul_pos (by omega) (by omega)
    exact Int.lt_trans hneg hpos

theorem four_d_classical_window_degenerate :
    dilNum 4 1 1 = 0 ∧
      4 * (1 : Int) - ((4 + 2 : Nat) : Int) * 1 = -((4 : Int) - 2) * 1 ∧
      ¬ (-((4 : Int) - 2) * 1 < 4 * (1 : Int) - ((4 + 2 : Nat) : Int) * 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dilNum; omega
  · omega
  · omega

/-! ## Nonlocal kernel exponent and the Hall difference chain

The commutator of a radial weight with `(-Δ)^α` has kernel size `|x - y|^{-(d + 2α)}`.
For modified SQG, `d = 2` and `α = 5/8`, so the exponent is `13/4`.
-/

def kernelNum (d num den : Nat) : Int := (d : Int) * (den : Int) + 2 * (num : Int)

/-- `d + 2α` has numerator `d · den + 2 · num` over `den`. -/
theorem kernel_is_d_plus_two_alpha (d num den : Nat) (hden : 0 < den) :
    Frac.equiv ⟨(d : Int) * (den : Int) + 2 * (num : Int), (den : Int), by omega⟩
      ⟨kernelNum d num den, (den : Int), by omega⟩ := by
  unfold Frac.equiv kernelNum
  omega

theorem msqg_kernel_13_over_4 :
    kernelNum 2 5 8 = 26 ∧
      Frac.equiv ⟨kernelNum 2 5 8, 8, by omega⟩ ⟨13, 4, by omega⟩ := by
  refine ⟨?_, ?_⟩
  · unfold kernelNum; omega
  · unfold Frac.equiv kernelNum
    grind

/-- Exponent numerators of `τ^{-E}` at `p_u = Pu/D`, `p_B = Pb/D`, `μ = Mu/D`. -/
def hallTimeU (Pu D : Int) : Int := Pu + D
def hallInertia (Pu Mu : Int) : Int := 2 * Pu + Mu
def hallVisc (Pu Mu : Int) : Int := Pu + 2 * Mu
def hallLorentz (Pb Mu : Int) : Int := 2 * Pb + Mu
def hallTimeB (Pb D : Int) : Int := Pb + D
def hallIdeal (Pu Pb Mu : Int) : Int := Pu + Pb + Mu
def hallResist (Pb Mu : Int) : Int := Pb + 2 * Mu
def hallHall (Pb Mu : Int) : Int := 2 * Pb + 2 * Mu

theorem hall_five_differences (Pu Pb Mu D : Int) :
    hallVisc Pu Mu - hallInertia Pu Mu = Mu - Pu ∧
      hallLorentz Pb Mu - hallVisc Pu Mu = 2 * Pb - Pu - Mu ∧
      hallTimeB Pb D - hallIdeal Pu Pb Mu = D - Pu - Mu ∧
      hallHall Pb Mu - hallTimeB Pb D = Pb + 2 * Mu - D ∧
      hallResist Pb Mu - hallTimeB Pb D = 2 * Mu - D := by
  unfold hallVisc hallInertia hallLorentz hallTimeB hallIdeal hallHall hallResist
  omega

theorem hall_grouped_balance_excess (Pu Pb Mu D : Int) (hD : 0 < D)
    (hVI : hallVisc Pu Mu = hallInertia Pu Mu)
    (hLV : hallLorentz Pb Mu = hallVisc Pu Mu)
    (hTI : hallTimeB Pb D = hallIdeal Pu Pb Mu) :
    Mu = Pu ∧ Pb = Pu ∧ D = 2 * Pu ∧ 0 < Pu ∧
      hallHall Pb Mu - hallTimeB Pb D = Pu ∧
      Frac.equiv ⟨hallHall Pb Mu - hallTimeB Pb D, D, hD⟩ Frac.half := by
  have hdiff := hall_five_differences Pu Pb Mu D
  have hMu : Mu = Pu := by
    have hgap : Mu - Pu = 0 := by
      have := hdiff.1
      omega
    omega
  have hPb : Pb = Pu := by
    have hgap : 2 * Pb - Pu - Mu = 0 := by
      have := hdiff.2.1
      omega
    omega
  have hscale : D = 2 * Pu := by
    have hgap : D - Pu - Mu = 0 := by
      have := hdiff.2.2.1
      omega
    omega
  have hpos : 0 < Pu := by omega
  have hexcess : hallHall Pb Mu - hallTimeB Pb D = Pu := by
    have := hdiff.2.2.2.1
    omega
  refine ⟨hMu, hPb, hscale, hpos, hexcess, ?_⟩
  rw [Frac.equiv_half_iff, hexcess, hscale]
  exact Int.mul_comm Pu 2

/-- Hall-critical amplitudes `p_B = 0`, `p_u = μ = 1/2` balance Hall and drop Lorentz by `1`. -/
theorem hall_critical_lorentz_deficit (t : Int) (ht : 0 < t) :
    hallHall 0 t - hallTimeB 0 (2 * t) = 0 ∧
      hallTimeU t (2 * t) - hallLorentz 0 t = 2 * t ∧
      Frac.equiv ⟨hallTimeU t (2 * t) - hallLorentz 0 t, 2 * t, by omega⟩ ⟨1, 1, by omega⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hallHall hallTimeB; omega
  · unfold hallTimeU hallLorentz; omega
  · unfold Frac.equiv hallTimeU hallLorentz
    grind

theorem inviscid_hall_gap (Mu D : Int) :
    hallInertia (D - Mu) Mu - hallLorentz (D - 2 * Mu) Mu = 2 * Mu := by
  unfold hallInertia hallLorentz
  omega

theorem inviscid_hall_obstruction (Mu D : Int) (hμ : Mu ≠ 0) :
    hallInertia (D - Mu) Mu ≠ hallLorentz (D - 2 * Mu) Mu := by
  intro h
  have hgap := inviscid_hall_gap Mu D
  omega

end DssGlideTransfer
