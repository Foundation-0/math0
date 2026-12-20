/-
  The explicit formula reads the logarithmic derivative, not the function.

  Write `L(E, 1 + z) = c₀ zʳ (1 + (c₁/c₀) z + (c₂/c₀) z² + ⋯)`. The triangular
  prime sum `S(T) = -∑_{n < e^T} Λ_E(n) n⁻¹ (T - log n)` has polynomial part

      (r/2) T² + α T + ℓ,     α = c₁/c₀,   ℓ = 2 c₂/c₀ - (c₁/c₀)²,

  the residue at `z = 0` of `(L'/L)(1 + z) e^{Tz} / z²`. This module records
  the algebra behind three statements of the study:

  * the three coefficients are invariant under `L ↦ κ L`, so no functional of
    `S` can determine the leading coefficient `c₀` (`jet_scale_invariant`,
    `slope_blind_to_leading_coefficient`);
  * the remainder `∑ w (1 - cos)` of the explicit formula lies in `[0, 2 ∑ w]`
    when all zeros are on the line (`window`);
  * in the function-field model the leading coefficient is a polynomial in
    finitely many point counts (`leading_from_power_sums₂`, `…₃`) and, for a
    constant curve, equals a Gram determinant (`constant_curve_leading_term`).

  Only the `Init` prelude is used.
-/
namespace ExplicitFormulaSeparation

open Lean.Grind

/-! ## Jets of the logarithmic derivative -/

/-- The first three Taylor coefficients of `L(E, 1 + z) / zʳ`. -/
structure Jet where
  c0 : Rat
  c1 : Rat
  c2 : Rat

/-- Linear coefficient of the triangular prime sum. -/
def Jet.alpha (J : Jet) : Rat := J.c1 / J.c0

/-- Constant coefficient of the triangular prime sum. -/
def Jet.ell (J : Jet) : Rat := 2 * J.c2 / J.c0 - (J.c1 / J.c0) * (J.c1 / J.c0)

def Jet.scale (κ : Rat) (J : Jet) : Jet := ⟨κ * J.c0, κ * J.c1, κ * J.c2⟩

/-- Polynomial part of `S(T)` for analytic rank `r`. -/
def riesz (r : Rat) (J : Jet) (T : Rat) : Rat := r / 2 * (T * T) + J.alpha * T + J.ell

theorem mul_cancel_left {a b c : Rat} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h0 : a * (b - c) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 ha
  · grind

theorem div_scale (κ a b : Rat) (hκ : κ ≠ 0) (hb : b ≠ 0) : (κ * a) / (κ * b) = a / b := by
  have hκb : κ * b ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1
    · exact hκ h1
    · exact hb h1
  have e1 := Rat.div_mul_cancel (a := κ * a) hκb
  have e2 := Rat.div_mul_cancel (a := a) hb
  apply mul_cancel_left hκb
  grind

/-- **Scaling gauge.** Both explicit-formula coefficients are unchanged when the
function is multiplied by a nonzero constant. -/
theorem jet_scale_invariant (κ : Rat) (J : Jet) (hκ : κ ≠ 0) (h0 : J.c0 ≠ 0) :
    (J.scale κ).alpha = J.alpha ∧ (J.scale κ).ell = J.ell := by
  have e1 := div_scale κ J.c1 J.c0 hκ h0
  have e2 := div_scale κ (2 * J.c2) J.c0 hκ h0
  have e3 : 2 * (κ * J.c2) = κ * (2 * J.c2) := by grind
  constructor
  · simp only [Jet.alpha, Jet.scale]; exact e1
  · simp only [Jet.ell, Jet.scale]; rw [e3, e1, e2]

theorem riesz_scale_invariant (κ r T : Rat) (J : Jet) (hκ : κ ≠ 0) (h0 : J.c0 ≠ 0) :
    riesz r (J.scale κ) T = riesz r J T := by
  obtain ⟨h1, h2⟩ := jet_scale_invariant κ J hκ h0
  simp only [riesz, h1, h2]

/-- **Obstruction.** Two jets with different leading coefficients have the same
triangular prime sum for every rank and every `T`: the slope functional, and
every other functional of `S`, is blind to the leading coefficient. -/
theorem slope_blind_to_leading_coefficient :
    ∃ J J' : Jet, J.c0 ≠ J'.c0 ∧ ∀ r T : Rat, riesz r J T = riesz r J' T := by
  refine ⟨⟨1, 1, 1⟩, Jet.scale 2 ⟨1, 1, 1⟩, ?_, ?_⟩
  · simp only [Jet.scale]; grind
  · intro r T
    exact (riesz_scale_invariant 2 r T ⟨1, 1, 1⟩ (by grind) (by grind)).symm

/-- The polynomial part is the coefficient of `z¹` in
`(r/z + α + ℓ z)(1 + T z + T² z²/2)`. -/
theorem riesz_is_residue (r T : Rat) (J : Jet) :
    r * (T * T / 2) + J.alpha * T + J.ell * 1 = riesz r J T := by
  simp only [riesz]; grind

/-- The normalised functional `T_L = 2 S(L)/L²` deviates from the rank by
`2α/L + 2ℓ/L²`; the first-order term `α` depends only on the conductor. -/
theorem normalised_deviation (r L : Rat) (J : Jet) (hL : L ≠ 0) :
    2 * riesz r J L / (L * L) - r = 2 * J.alpha / L + 2 * J.ell / (L * L) := by
  have hLL : L * L ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h1 <;> exact hL h1
  have e1 := Rat.div_mul_cancel (a := 2 * riesz r J L) hLL
  have e2 := Rat.div_mul_cancel (a := 2 * J.alpha) hL
  have e3 := Rat.div_mul_cancel (a := 2 * J.ell) hLL
  apply mul_cancel_left hLL
  simp only [riesz] at e1 ⊢
  grind

/-! ## The positivity window -/

/-- `∑ w (1 - c)` over a finite list of pairs `(w, c)`. -/
def remainder : List (Rat × Rat) → Rat
  | [] => 0
  | (w, c) :: t => w * (1 - c) + remainder t

/-- `∑ w`. -/
def mass : List (Rat × Rat) → Rat
  | [] => 0
  | (w, _) :: t => w + mass t

/-- **Window.** If every weight is nonnegative and every `c` lies in `[-1, 1]`
(the values `cos γT` at real ordinates `γ`), then `0 ≤ ∑ w (1 - c) ≤ 2 ∑ w`. -/
theorem window : ∀ l : List (Rat × Rat),
    (∀ p ∈ l, 0 ≤ p.1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1) → 0 ≤ remainder l ∧ remainder l ≤ 2 * mass l
  | [], _ => by simp only [remainder, mass]; grind
  | (w, c) :: t, h => by
    have ht := window t (fun p hp => h p (List.mem_cons_of_mem _ hp))
    obtain ⟨hw, hc1, hc2⟩ := h (w, c) (List.mem_cons_self)
    have a1 : 0 ≤ w * (1 - c) := Rat.mul_nonneg hw (by grind)
    have a2 : 0 ≤ w * (1 + c) := Rat.mul_nonneg hw (by grind)
    simp only [remainder, mass]
    grind

/-! ## Finite degree: the function-field mechanism -/

/-- Degree 2: `(1 - a)(1 - b)` is a polynomial in the power sums. -/
theorem leading_from_power_sums₂ {R : Type} [CommRing R] (a b : R) :
    2 * ((1 - a) * (1 - b)) = 2 - 2 * (a + b) + (a + b) * (a + b) - (a * a + b * b) := by
  grind

/-- Degree 3: `(1 - a)(1 - b)(1 - c)` is a polynomial in the power sums. -/
theorem leading_from_power_sums₃ {R : Type} [CommRing R] (a b c : R) :
    6 * ((1 - a) * (1 - b) * (1 - c))
      = 6 - 6 * (a + b + c) + 3 * ((a + b + c) * (a + b + c) - (a * a + b * b + c * c))
        - ((a + b + c) * (a + b + c) * (a + b + c)
            - 3 * (a + b + c) * (a * a + b * b + c * c) + 2 * (a * a * a + b * b * b + c * c * c)) := by
  grind

/-- **Constant curve over its own function field.** With `N₁ = q + 1 - a` points
over `𝔽_q` and `N₂ = (q+1)² - a²` points over `𝔽_{q²}`, the analytic leading term
`q² (1 - α²/q)(1 - ᾱ²/q) = 2q² - q(q² + 1 - N₂)` equals `q` times the Gram
determinant of the degree form on `ℤ[π]`, whose matrix in the basis `1, -π` is
`[[2, N₁ - 1 - q], [N₁ - 1 - q, 2q]]`. -/
theorem constant_curve_leading_term (q a N1 N2 : Int) (h1 : N1 = q + 1 - a)
    (h2 : N2 = (q + 1) * (q + 1) - a * a) :
    2 * q * q - q * (q * q + 1 - N2) = q * (2 * (2 * q) - (N1 - 1 - q) * (N1 - 1 - q))
    ∧ 2 * (2 * q) - (N1 - 1 - q) * (N1 - 1 - q) = 4 * q - a * a := by
  subst h1 h2
  constructor <;> grind

/-- Hasse's bound makes that determinant positive: the regulator is nonzero. -/
theorem constant_curve_regulator_pos (q a : Int) (h : a * a < 4 * q) : 0 < 4 * q - a * a := by
  omega

end ExplicitFormulaSeparation
