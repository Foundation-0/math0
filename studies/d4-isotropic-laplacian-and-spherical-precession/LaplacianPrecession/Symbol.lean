import LaplacianPrecession.Stencil
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Fourier symbols

The operator of a stencil multiplies the plane wave `e^{i(ξ₁ x + ξ₂ y)}` by its symbol. For the
invariant zero-sum stencil `lap wo wd` the symbol is real and

`symbol wo wd ξ = 2 wo (cos ξ₁ + cos ξ₂ - 2) + 4 wd (cos ξ₁ cos ξ₂ - 1)`.

Its homogeneous Taylor parts `p2`, `p4`, `p6` are identified twice: as homogeneous components of an
exact polynomial, and analytically, with explicit remainder bounds valid for every `ξ ∈ ℝ²`.
-/

namespace LaplacianPrecession

open Complex (I)

/-! ### Plane waves -/

/-- The plane wave `(x, y) ↦ e^{i(ξ₁ x + ξ₂ y)}` on `ℤ²`. -/
noncomputable def planeWave (ξ : ℝ × ℝ) (x : ℤ × ℤ) : ℂ :=
  Complex.exp (((ξ.1 * x.1 + ξ.2 * x.2 : ℝ) : ℂ) * I)

/-- The symbol of an arbitrary weight table: `∑ d, W d e^{i ξ · d}`. -/
noncomputable def fullSymbol (W : Stencil) (ξ : ℝ × ℝ) : ℂ :=
  ∑ d, (W d : ℂ) * planeWave ξ (offset ℤ d)

/-- The symbol of the zero-sum invariant stencil with weights `(wo, wd)`. -/
noncomputable def symbol (wo wd : ℝ) (ξ : ℝ × ℝ) : ℝ :=
  2 * wo * (Real.cos ξ.1 + Real.cos ξ.2 - 2) + 4 * wd * (Real.cos ξ.1 * Real.cos ξ.2 - 1)

theorem planeWave_add (ξ : ℝ × ℝ) (x y : ℤ × ℤ) :
    planeWave ξ (x + y) = planeWave ξ x * planeWave ξ y := by
  rw [planeWave, planeWave, planeWave, ← Complex.exp_add]
  congr 1
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

/-- Plane waves are eigenfunctions of every stencil operator. -/
theorem stencilOp_planeWave (W : Stencil) (ξ : ℝ × ℝ) (x : ℤ × ℤ) :
    stencilOp W (planeWave ξ) x = fullSymbol W ξ * planeWave ξ x := by
  simp only [stencilOp, fullSymbol, Finset.sum_mul, planeWave_add, Complex.real_smul]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem fullSymbol_stencil (c wo wd : ℝ) (ξ : ℝ × ℝ) :
    fullSymbol (stencil c wo wd) ξ =
      ((c + 2 * wo * (Real.cos ξ.1 + Real.cos ξ.2) + 4 * wd * (Real.cos ξ.1 * Real.cos ξ.2) : ℝ)
        : ℂ) := by
  simp only [fullSymbol, planeWave, Fintype.sum_prod_type, Fin.sum_univ_three, stencil, offset,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  norm_num [Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
  ring

/-- **Exact symbol** of `lap wo wd`. -/
theorem lap_planeWave (wo wd : ℝ) (ξ : ℝ × ℝ) (x : ℤ × ℤ) :
    stencilOp (lap wo wd) (planeWave ξ) x = (symbol wo wd ξ : ℂ) * planeWave ξ x := by
  rw [stencilOp_planeWave, lap, fullSymbol_stencil, symbol]
  congr 2
  ring

/-! ### Taylor remainders of the cosine -/

theorem nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hd y).deriv]
    rw [interior_Ici] at hy
    exact hf y (le_of_lt hy)
  simpa [h0] using hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx

section CosChain

variable {x : ℝ}

private theorem hpow (n : ℕ) (a : ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => a * y ^ (n + 1)) (a * ((n + 1 : ℕ) * x ^ n)) x := by
  simpa using (hasDerivAt_pow (n + 1) x).const_mul a

private theorem s1 (hx : 0 ≤ x) : 0 ≤ x - Real.sin x :=
  nonneg_of_deriv (f := fun x => x - Real.sin x) (f' := fun x => 1 - Real.cos x) (by simp)
    (fun x => (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))
    (fun x _ => by linarith [Real.cos_le_one x]) hx

private theorem c2 (hx : 0 ≤ x) : 0 ≤ Real.cos x - 1 + 1 / 2 * x ^ 2 :=
  nonneg_of_deriv (f := fun x => Real.cos x - 1 + 1 / 2 * x ^ 2) (by simp)
    (fun x => ((Real.hasDerivAt_cos x).sub_const 1).add (hpow 1 _ x))
    (fun x hx => by have := s1 hx; norm_num; linarith) hx

private theorem s3 (hx : 0 ≤ x) : 0 ≤ Real.sin x - x + 1 / 6 * x ^ 3 :=
  nonneg_of_deriv (f := fun x => Real.sin x - x + 1 / 6 * x ^ 3) (by simp)
    (fun x => ((Real.hasDerivAt_sin x).sub (hasDerivAt_id' x)).add (hpow 2 _ x))
    (fun x hx => by have := c2 hx; norm_num; linarith) hx

private theorem c4 (hx : 0 ≤ x) : 0 ≤ 1 / 24 * x ^ 4 - (Real.cos x - 1 + 1 / 2 * x ^ 2) :=
  nonneg_of_deriv (f := fun x => 1 / 24 * x ^ 4 - (Real.cos x - 1 + 1 / 2 * x ^ 2)) (by simp)
    (fun x => (hpow 3 _ x).sub (((Real.hasDerivAt_cos x).sub_const 1).add (hpow 1 _ x)))
    (fun x hx => by have := s3 hx; norm_num; linarith) hx

private theorem s5 (hx : 0 ≤ x) : 0 ≤ 1 / 120 * x ^ 5 - (Real.sin x - x + 1 / 6 * x ^ 3) :=
  nonneg_of_deriv (f := fun x => 1 / 120 * x ^ 5 - (Real.sin x - x + 1 / 6 * x ^ 3)) (by simp)
    (fun x => (hpow 4 _ x).sub (((Real.hasDerivAt_sin x).sub (hasDerivAt_id' x)).add (hpow 2 _ x)))
    (fun x hx => by have := c4 hx; norm_num; linarith) hx

private theorem c6 (hx : 0 ≤ x) :
    0 ≤ 1 / 720 * x ^ 6 - (1 / 24 * x ^ 4 - (Real.cos x - 1 + 1 / 2 * x ^ 2)) :=
  nonneg_of_deriv
    (f := fun x => 1 / 720 * x ^ 6 - (1 / 24 * x ^ 4 - (Real.cos x - 1 + 1 / 2 * x ^ 2))) (by simp)
    (fun x => (hpow 5 _ x).sub
      ((hpow 3 _ x).sub (((Real.hasDerivAt_cos x).sub_const 1).add (hpow 1 _ x))))
    (fun x hx => by have := s5 hx; norm_num; linarith) hx

private theorem s7 (hx : 0 ≤ x) :
    0 ≤ 1 / 5040 * x ^ 7 - (1 / 120 * x ^ 5 - (Real.sin x - x + 1 / 6 * x ^ 3)) :=
  nonneg_of_deriv
    (f := fun x => 1 / 5040 * x ^ 7 - (1 / 120 * x ^ 5 - (Real.sin x - x + 1 / 6 * x ^ 3))) (by simp)
    (fun x => (hpow 6 _ x).sub
      ((hpow 4 _ x).sub (((Real.hasDerivAt_sin x).sub (hasDerivAt_id' x)).add (hpow 2 _ x))))
    (fun x hx => by have := c6 hx; norm_num; linarith) hx

private theorem c8 (hx : 0 ≤ x) : 0 ≤ 1 / 40320 * x ^ 8 -
    (1 / 720 * x ^ 6 - (1 / 24 * x ^ 4 - (Real.cos x - 1 + 1 / 2 * x ^ 2))) :=
  nonneg_of_deriv
    (f := fun x => 1 / 40320 * x ^ 8 -
      (1 / 720 * x ^ 6 - (1 / 24 * x ^ 4 - (Real.cos x - 1 + 1 / 2 * x ^ 2)))) (by simp)
    (fun x => (hpow 7 _ x).sub ((hpow 5 _ x).sub
      ((hpow 3 _ x).sub (((Real.hasDerivAt_cos x).sub_const 1).add (hpow 1 _ x)))))
    (fun x hx => by have := s7 hx; norm_num; linarith) hx

/-- `|cos x - (1 - x²/2 + x⁴/24)| ≤ x⁶/720` for every real `x`. -/
theorem cos_remainder_six (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ x ^ 6 / 720 := by
  have h4 := c4 (abs_nonneg x)
  have h6 := c6 (abs_nonneg x)
  rw [Real.cos_abs, Even.pow_abs (by decide), Even.pow_abs (by decide)] at h4 h6
  rw [Even.pow_abs (by decide)] at h6
  rw [abs_le]
  constructor <;> linarith [Even.pow_nonneg (show Even 6 by decide) x]

/-- `|cos x - (1 - x²/2 + x⁴/24 - x⁶/720)| ≤ x⁸/40320` for every real `x`. -/
theorem cos_remainder_eight (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)| ≤ x ^ 8 / 40320 := by
  have h6 := c6 (abs_nonneg x)
  have h8 := c8 (abs_nonneg x)
  rw [Real.cos_abs, Even.pow_abs (by decide), Even.pow_abs (by decide),
    Even.pow_abs (by decide)] at h6 h8
  rw [Even.pow_abs (by decide)] at h8
  rw [abs_le]
  constructor <;> linarith [Even.pow_nonneg (show Even 8 by decide) x]

end CosChain

/-! ### Homogeneous parts of the symbol -/

/-- Degree-two part. -/
noncomputable def p2 (wo wd : ℝ) (ξ : ℝ × ℝ) : ℝ := -(wo + 2 * wd) * (ξ.1 ^ 2 + ξ.2 ^ 2)

/-- Degree-four part. -/
noncomputable def p4 (wo wd : ℝ) (ξ : ℝ × ℝ) : ℝ :=
  (wo + 2 * wd) / 12 * (ξ.1 ^ 4 + ξ.2 ^ 4) + wd * ξ.1 ^ 2 * ξ.2 ^ 2

/-- Degree-six part. -/
noncomputable def p6 (wo wd : ℝ) (ξ : ℝ × ℝ) : ℝ :=
  -((wo + 2 * wd) / 360 * (ξ.1 ^ 6 + ξ.2 ^ 6) +
    wd / 12 * (ξ.1 ^ 4 * ξ.2 ^ 2 + ξ.1 ^ 2 * ξ.2 ^ 4))

theorem cos_mul_cos_eq (x y : ℝ) :
    Real.cos x * Real.cos y = (Real.cos (x + y) + Real.cos (x - y)) / 2 := by
  rw [Real.cos_add, Real.cos_sub]; ring

/-- **Fourth-order Taylor formula**, with an explicit remainder valid on all of `ℝ²`. -/
theorem symbol_taylor_four (wo wd : ℝ) (ξ : ℝ × ℝ) :
    |symbol wo wd ξ - (p2 wo wd ξ + p4 wo wd ξ)| ≤
      (|wo| + 8 * |wd|) / 360 * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 3 := by
  obtain ⟨x, y⟩ := ξ
  set r : ℝ → ℝ := fun z => Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24) with hr
  have e : symbol wo wd (x, y) - (p2 wo wd (x, y) + p4 wo wd (x, y)) =
      wo * (2 * (r x + r y)) + wd * (2 * (r (x + y) + r (x - y))) := by
    simp only [symbol, p2, p4, hr, cos_mul_cos_eq]
    ring
  have b := cos_remainder_six
  have h1 : |2 * (r x + r y)| ≤ (x ^ 2 + y ^ 2) ^ 3 / 360 := by
    have := abs_add_le (r x) (r y)
    rw [abs_mul, abs_two]
    have h : x ^ 6 + y ^ 6 ≤ (x ^ 2 + y ^ 2) ^ 3 := by
      have : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 := by positivity
      nlinarith
    linarith [b x, b y]
  have h2 : |2 * (r (x + y) + r (x - y))| ≤ 8 * (x ^ 2 + y ^ 2) ^ 3 / 360 := by
    have := abs_add_le (r (x + y)) (r (x - y))
    rw [abs_mul, abs_two]
    have h : (x + y) ^ 6 + (x - y) ^ 6 ≤ 8 * (x ^ 2 + y ^ 2) ^ 3 := by
      have : 0 ≤ 6 * (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2) ^ 2 := by positivity
      linarith [show 8 * (x ^ 2 + y ^ 2) ^ 3 - ((x + y) ^ 6 + (x - y) ^ 6) =
        6 * (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2) ^ 2 by ring]
    linarith [b (x + y), b (x - y)]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul wo, abs_mul wd]
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg wo)
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg wd)
  simp only
  linarith

/-- **Sixth-order Taylor formula**, with an explicit remainder valid on all of `ℝ²`. -/
theorem symbol_taylor_six (wo wd : ℝ) (ξ : ℝ × ℝ) :
    |symbol wo wd ξ - (p2 wo wd ξ + p4 wo wd ξ + p6 wo wd ξ)| ≤
      (|wo| + 16 * |wd|) / 20160 * (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 4 := by
  obtain ⟨x, y⟩ := ξ
  set r : ℝ → ℝ := fun z => Real.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24 - z ^ 6 / 720) with hr
  have e : symbol wo wd (x, y) - (p2 wo wd (x, y) + p4 wo wd (x, y) + p6 wo wd (x, y)) =
      wo * (2 * (r x + r y)) + wd * (2 * (r (x + y) + r (x - y))) := by
    simp only [symbol, p2, p4, p6, hr, cos_mul_cos_eq]
    ring
  have b := cos_remainder_eight
  have h1 : |2 * (r x + r y)| ≤ (x ^ 2 + y ^ 2) ^ 4 / 20160 := by
    have := abs_add_le (r x) (r y)
    rw [abs_mul, abs_two]
    have h : x ^ 8 + y ^ 8 ≤ (x ^ 2 + y ^ 2) ^ 4 := by
      have : 0 ≤ 4 * x ^ 6 * y ^ 2 + 6 * x ^ 4 * y ^ 4 + 4 * x ^ 2 * y ^ 6 := by positivity
      linarith [show (x ^ 2 + y ^ 2) ^ 4 - (x ^ 8 + y ^ 8) =
        4 * x ^ 6 * y ^ 2 + 6 * x ^ 4 * y ^ 4 + 4 * x ^ 2 * y ^ 6 by ring]
    linarith [b x, b y]
  have h2 : |2 * (r (x + y) + r (x - y))| ≤ 16 * (x ^ 2 + y ^ 2) ^ 4 / 20160 := by
    have := abs_add_le (r (x + y)) (r (x - y))
    rw [abs_mul, abs_two]
    have h : (x + y) ^ 8 + (x - y) ^ 8 ≤ 16 * (x ^ 2 + y ^ 2) ^ 4 := by
      have : 0 ≤ 2 * (x ^ 2 - y ^ 2) ^ 2 * (7 * x ^ 4 + 18 * x ^ 2 * y ^ 2 + 7 * y ^ 4) := by
        positivity
      linarith [show 16 * (x ^ 2 + y ^ 2) ^ 4 - ((x + y) ^ 8 + (x - y) ^ 8) =
        2 * (x ^ 2 - y ^ 2) ^ 2 * (7 * x ^ 4 + 18 * x ^ 2 * y ^ 2 + 7 * y ^ 4) by ring]
    linarith [b (x + y), b (x - y)]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul wo, abs_mul wd]
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg wo)
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg wd)
  simp only
  linarith

/-! ### The same parts as homogeneous components of a polynomial -/

section Polynomial

open MvPolynomial

/-- The degree-six Taylor polynomial of `cos ξᵢ`. -/
noncomputable def cosPoly (i : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  1 - C (1 / 2) * X i ^ 2 + C (1 / 24) * X i ^ 4 - C (1 / 720) * X i ^ 6

/-- The symbol with each cosine replaced by its Taylor polynomial. -/
noncomputable def symbolPoly (wo wd : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (2 * wo) * (cosPoly 0 + cosPoly 1 - 2) + C (4 * wd) * (cosPoly 0 * cosPoly 1 - 1)

/-- `p2` as a polynomial. -/
noncomputable def P2 (wo wd : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (-(wo + 2 * wd)) * (X 0 ^ 2 + X 1 ^ 2)

/-- `p4` as a polynomial. -/
noncomputable def P4 (wo wd : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C ((wo + 2 * wd) / 12) * (X 0 ^ 4 + X 1 ^ 4) + C wd * (X 0 ^ 2 * X 1 ^ 2)

/-- `p6` as a polynomial. -/
noncomputable def P6 (wo wd : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (-((wo + 2 * wd) / 360)) * (X 0 ^ 6 + X 1 ^ 6) +
    C (-(wd / 12)) * (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4)

theorem eval_P2 (wo wd : ℝ) (v : Fin 2 → ℝ) : eval v (P2 wo wd) = p2 wo wd (v 0, v 1) := by
  simp [P2, p2]

theorem eval_P4 (wo wd : ℝ) (v : Fin 2 → ℝ) : eval v (P4 wo wd) = p4 wo wd (v 0, v 1) := by
  simp [P4, p4]; ring

theorem eval_P6 (wo wd : ℝ) (v : Fin 2 → ℝ) : eval v (P6 wo wd) = p6 wo wd (v 0, v 1) := by
  simp [P6, p6]; ring

private noncomputable def P8 (wd : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (4 * wd / 1440) * (X 0 ^ 6 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 6) +
    C (4 * wd / 576) * (X 0 ^ 4 * X 1 ^ 4)

private noncomputable def P10 (wd : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (-(4 * wd / 17280)) * (X 0 ^ 6 * X 1 ^ 4 + X 0 ^ 4 * X 1 ^ 6)

private noncomputable def P12 (wd : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (4 * wd / 518400) * (X 0 ^ 6 * X 1 ^ 6)

private theorem symbolPoly_eq (wo wd : ℝ) :
    symbolPoly wo wd = P2 wo wd + P4 wo wd + P6 wo wd + P8 wd + P10 wd + P12 wd := by
  refine MvPolynomial.funext fun v => ?_
  simp [symbolPoly, cosPoly, P2, P4, P6, P8, P10, P12]
  ring

private theorem hmono (a b : ℕ) : ((X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℝ)).IsHomogeneous
    (a + b) := (isHomogeneous_X_pow 0 a).mul (isHomogeneous_X_pow 1 b)

private theorem hC {p : MvPolynomial (Fin 2) ℝ} {n : ℕ} (a : ℝ) (h : p.IsHomogeneous n) :
    (C a * p).IsHomogeneous n := by
  simpa using (isHomogeneous_C (Fin 2) a).mul h

theorem P2_isHomogeneous (wo wd : ℝ) : (P2 wo wd).IsHomogeneous 2 :=
  hC _ ((isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2))

theorem P4_isHomogeneous (wo wd : ℝ) : (P4 wo wd).IsHomogeneous 4 :=
  (hC _ ((isHomogeneous_X_pow 0 4).add (isHomogeneous_X_pow 1 4))).add (hC _ (hmono 2 2))

theorem P6_isHomogeneous (wo wd : ℝ) : (P6 wo wd).IsHomogeneous 6 :=
  (hC _ ((isHomogeneous_X_pow 0 6).add (isHomogeneous_X_pow 1 6))).add
    (hC _ ((hmono 4 2).add (hmono 2 4)))

/-- **Exact homogeneous components.** The polynomial symbol has no parts of degree `0`, `1`, `3`, `5`,
and its parts of degree `2`, `4`, `6` are `P2`, `P4`, `P6`. -/
theorem homogeneousComponent_symbolPoly (wo wd : ℝ) (n : ℕ) (hn : n ≤ 6) :
    homogeneousComponent n (symbolPoly wo wd) =
      if n = 2 then P2 wo wd else if n = 4 then P4 wo wd else if n = 6 then P6 wo wd else 0 := by
  have h8 : (P8 wd).IsHomogeneous 8 :=
    (hC _ ((hmono 6 2).add (hmono 2 6))).add (hC _ (hmono 4 4))
  have h10 : (P10 wd).IsHomogeneous 10 := hC _ ((hmono 6 4).add (hmono 4 6))
  have h12 : (P12 wd).IsHomogeneous 12 := hC _ (hmono 6 6)
  rw [symbolPoly_eq]
  simp only [map_add, homogeneousComponent_of_mem (P2_isHomogeneous wo wd),
    homogeneousComponent_of_mem (P4_isHomogeneous wo wd),
    homogeneousComponent_of_mem (P6_isHomogeneous wo wd), homogeneousComponent_of_mem h8,
    homogeneousComponent_of_mem h10, homogeneousComponent_of_mem h12]
  interval_cases n <;> simp

end Polynomial

end LaplacianPrecession
