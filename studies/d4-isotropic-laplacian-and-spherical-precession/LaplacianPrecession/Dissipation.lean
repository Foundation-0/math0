import LaplacianPrecession.Symbol
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Sign of the symbol and energy dissipation

`symbol wo wd ξ = -2 (wo + 2 wd) (1 - cos ξ₁ cos ξ₂) - 2 wo (1 - cos ξ₁) (1 - cos ξ₂)`, which gives the
exact range of weights for which the symbol is nonpositive. On the periodic lattice `(ZMod N)²` the
same sign is proved for the operator itself by summation by parts.
-/

namespace LaplacianPrecession

open Real

theorem symbol_eq_neg (wo wd : ℝ) (ξ : ℝ × ℝ) :
    symbol wo wd ξ = -(2 * (wo + 2 * wd) * (1 - cos ξ.1 * cos ξ.2)) -
      2 * wo * ((1 - cos ξ.1) * (1 - cos ξ.2)) := by
  rw [symbol]; ring

theorem cos_mul_cos_le_one (x y : ℝ) : cos x * cos y ≤ 1 := by
  rw [cos_mul_cos_eq]; linarith [cos_le_one (x + y), cos_le_one (x - y)]

/-- **Exact sign condition.** The symbol is nonpositive everywhere iff `wo ≥ 0` and
`wo + 2 wd ≥ 0`; negative corner weights down to `-wo/2` are allowed. -/
theorem symbol_nonpos_iff (wo wd : ℝ) :
    (∀ ξ, symbol wo wd ξ ≤ 0) ↔ 0 ≤ wo ∧ 0 ≤ wo + 2 * wd := by
  constructor
  · intro h
    have h1 := h (π, π)
    have h2 := h (0, π)
    simp only [symbol, cos_pi, cos_zero] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩ ξ
    rw [symbol_eq_neg]
    have a := mul_nonneg h2 (sub_nonneg.2 (cos_mul_cos_le_one ξ.1 ξ.2))
    have b := mul_nonneg h1 (mul_nonneg (sub_nonneg.2 (cos_le_one ξ.1))
      (sub_nonneg.2 (cos_le_one ξ.2)))
    linarith

/-- For `wo > 0` and `wo + 2 wd > 0` the symbol vanishes only where both cosines are `1`. -/
theorem symbol_eq_zero_iff {wo wd : ℝ} (h1 : 0 < wo) (h2 : 0 < wo + 2 * wd) (ξ : ℝ × ℝ) :
    symbol wo wd ξ = 0 ↔ cos ξ.1 = 1 ∧ cos ξ.2 = 1 := by
  constructor
  · intro h
    rw [symbol_eq_neg] at h
    have a := mul_nonneg h2.le (sub_nonneg.2 (cos_mul_cos_le_one ξ.1 ξ.2))
    have b := mul_nonneg h1.le (mul_nonneg (sub_nonneg.2 (cos_le_one ξ.1))
      (sub_nonneg.2 (cos_le_one ξ.2)))
    have a0 : (wo + 2 * wd) * (1 - cos ξ.1 * cos ξ.2) = 0 := by linarith
    have b0 : wo * ((1 - cos ξ.1) * (1 - cos ξ.2)) = 0 := by linarith
    have a1 := (mul_eq_zero.1 a0).resolve_left h2.ne'
    have b1 := (mul_eq_zero.1 b0).resolve_left h1.ne'
    constructor <;> linarith [cos_le_one ξ.1, cos_le_one ξ.2]
  · rintro ⟨h3, h4⟩
    rw [symbol, h3, h4]; ring

theorem cos_eq_one_iff_of_abs_le_pi {x : ℝ} (hx : |x| ≤ π) : cos x = 1 ↔ x = 0 := by
  rw [abs_le] at hx
  exact cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])

/-- **Negative semidefiniteness.** For nonnegative weights the symbol is nonpositive; if moreover
`wo > 0`, it vanishes on `[-π, π]²` only at the origin. -/
theorem nine_point_negative_semidefinite {wo wd : ℝ} (hwo : 0 ≤ wo) (hwd : 0 ≤ wd) :
    (∀ ξ, symbol wo wd ξ ≤ 0) ∧
      (0 < wo → ∀ ξ : ℝ × ℝ, |ξ.1| ≤ π → |ξ.2| ≤ π → (symbol wo wd ξ = 0 ↔ ξ = 0)) := by
  refine ⟨(symbol_nonpos_iff wo wd).2 ⟨hwo, by linarith⟩, fun h ξ h1 h2 => ?_⟩
  rw [symbol_eq_zero_iff h (by linarith), cos_eq_one_iff_of_abs_le_pi h1,
    cos_eq_one_iff_of_abs_le_pi h2, Prod.ext_iff]
  rfl

/-- The hypothesis `wo > 0` is needed: with corner weights only, the checkerboard mode is not
damped. -/
theorem checkerboard_undamped (wd : ℝ) : symbol 0 wd (π, π) = 0 := by
  simp [symbol]

/-- **Range of the nine-point symbol**: it lies in `[-16/3, 0]`, and `-16/3` is attained. -/
theorem ninePoint_symbol_range :
    (∀ ξ, -(16 / 3) ≤ symbol (2 / 3) (1 / 6) ξ ∧ symbol (2 / 3) (1 / 6) ξ ≤ 0) ∧
      symbol (2 / 3) (1 / 6) (π, π) = -(16 / 3) := by
  refine ⟨fun ξ => ⟨?_, (symbol_nonpos_iff _ _).2 (by norm_num) ξ⟩, by norm_num [symbol]⟩
  have a1 : 0 ≤ 1 + cos ξ.1 := by linarith [neg_one_le_cos ξ.1]
  have a2 : 0 ≤ 1 + cos ξ.2 := by linarith [neg_one_le_cos ξ.2]
  have b1 : 0 ≤ 1 - cos ξ.1 := by linarith [cos_le_one ξ.1]
  have b2 : 0 ≤ 1 - cos ξ.2 := by linarith [cos_le_one ξ.2]
  rw [symbol]
  linarith [mul_nonneg a1 a2, mul_nonneg a1 b2, mul_nonneg b1 a2]

/-- **Explicit Euler.** The amplification factor `1 + τ L̂` of the explicit scheme has modulus at most
one at every frequency iff `0 ≤ τ ≤ 3/8`: nonpositivity of the symbol alone does not make the
explicit scheme dissipative. -/
theorem ninePoint_euler_iff (τ : ℝ) :
    (∀ ξ, |1 + τ * symbol (2 / 3) (1 / 6) ξ| ≤ 1) ↔ 0 ≤ τ ∧ τ ≤ 3 / 8 := by
  constructor
  · intro h
    have := h (π, π)
    rw [ninePoint_symbol_range.2, abs_le] at this
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h0, h1⟩ ξ
    obtain ⟨h2, h3⟩ := ninePoint_symbol_range.1 ξ
    rw [abs_le]
    constructor <;> nlinarith

/-! ### The operator on the periodic lattice -/

section Periodic

variable {N : ℕ} [NeZero N]

/-- **Summation by parts.** For any weight table with zero sum,
`⟨u, L u⟩ = -½ ∑ d, W d ∑ x, (u (x + d) - u x)²`. -/
theorem energy_identity {W : Stencil} (hW : ∑ d, W d = 0) (u : ZMod N × ZMod N → ℝ) :
    ∑ x, u x * stencilOp W u x =
      -(1 / 2) * ∑ d, W d * ∑ x, (u (x + offset (ZMod N) d) - u x) ^ 2 := by
  have h : ∀ d : Pos, ∑ x, (u (x + offset (ZMod N) d) - u x) ^ 2 =
      2 * ∑ x, u x ^ 2 - 2 * ∑ x, u x * u (x + offset (ZMod N) d) := by
    intro d
    have hs : ∑ x, u (x + offset (ZMod N) d) ^ 2 = ∑ x, u x ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight (offset (ZMod N) d)) _ _ fun _ => rfl
    calc ∑ x, (u (x + offset (ZMod N) d) - u x) ^ 2
        = ∑ x, (u (x + offset (ZMod N) d) ^ 2 + u x ^ 2 -
            2 * (u x * u (x + offset (ZMod N) d))) := Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, ← Finset.mul_sum]; ring
  simp only [h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW, zero_mul, zero_sub]
  simp only [stencilOp, Finset.mul_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- `⟨u, L u⟩ ≤ 0` for nonnegative weights; if `wo > 0`, equality holds only for constant fields. -/
theorem energy_nonpos {wo wd : ℝ} (hwo : 0 ≤ wo) (hwd : 0 ≤ wd) (u : ZMod N × ZMod N → ℝ) :
    ∑ x, u x * stencilOp (lap wo wd) u x ≤ 0 ∧
      (0 < wo → (∑ x, u x * stencilOp (lap wo wd) u x = 0 ↔ ∀ x, u x = u 0)) := by
  have hz : ∀ d : Pos, 0 ≤ lap wo wd d * ∑ x, (u (x + offset (ZMod N) d) - u x) ^ 2 := by
    intro d
    have hs : 0 ≤ ∑ x, (u (x + offset (ZMod N) d) - u x) ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg _
    by_cases hd : d = (1, 1)
    · subst hd
      have : offset (ZMod N) (1, 1) = 0 := by simp [offset]
      simp [this]
    · refine mul_nonneg ?_ hs
      rw [lap, stencil, ite_eq_right hd]
      split_ifs <;> assumption
  have hid := energy_identity (lap_mem wo wd).2 u
  refine ⟨?_, fun hpos => ⟨fun h0 => ?_, fun hc => ?_⟩⟩
  · rw [hid]
    linarith [Finset.sum_nonneg fun d (_ : d ∈ Finset.univ) => hz d]
  · have hsum : ∑ d, lap wo wd d * ∑ x, (u (x + offset (ZMod N) d) - u x) ^ 2 = 0 := by
      linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => hz d).1 hsum
    have step : ∀ d : Pos, lap wo wd d = wo → ∀ x, u (x + offset (ZMod N) d) = u x := by
      intro d hd x
      have h1 := hall d (Finset.mem_univ d)
      rw [hd] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left hpos.ne'
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).1 h2 x (Finset.mem_univ x)
      exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h3)
    have e1 : ∀ x : ZMod N × ZMod N, u (x + (1, 0)) = u x := by
      intro x
      have := step (2, 1) (by simp [lap, stencil]) x
      rwa [show offset (ZMod N) (2, 1) = (1, 0) by simp [offset]; norm_num] at this
    have e2 : ∀ x : ZMod N × ZMod N, u (x + (0, 1)) = u x := by
      intro x
      have := step (1, 2) (by simp [lap, stencil]) x
      rwa [show offset (ZMod N) (1, 2) = (0, 1) by simp [offset]; norm_num] at this
    have i1 : ∀ (n : ℕ) (b : ZMod N), u ((n : ZMod N), b) = u (0, b) := by
      intro n b
      induction n with
      | zero => simp
      | succ n ih => rw [← ih, ← e1 ((n : ZMod N), b)]; simp
    have i2 : ∀ n : ℕ, u (0, (n : ZMod N)) = u (0, 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [← ih, ← e2 (0, (n : ZMod N))]; simp
    rintro ⟨a, b⟩
    have h1 := i1 a.val b
    have h2 := i2 b.val
    rw [ZMod.natCast_zmod_val] at h1 h2
    exact h1.trans h2
  · rw [hid]
    have : ∀ (x : ZMod N × ZMod N) (d : Pos), u (x + offset (ZMod N) d) - u x = 0 := by
      intro x d
      rw [hc (x + offset (ZMod N) d), hc x, sub_self]
    simp [this]

/-- **Energy dissipation.** Along `u' = g₀ L u` with `g₀ ≥ 0` and nonnegative weights the energy
`∑ x, u(x)²` is nonincreasing. -/
theorem energy_antitone {wo wd g₀ : ℝ} (hwo : 0 ≤ wo) (hwd : 0 ≤ wd) (hg : 0 ≤ g₀)
    {u : ℝ → ZMod N × ZMod N → ℝ}
    (hu : ∀ t, HasDerivAt u (g₀ • stencilOp (lap wo wd) (u t)) t) :
    Antitone fun t => ∑ x, u t x ^ 2 := by
  have hd : ∀ t, HasDerivAt (fun t => ∑ x, u t x ^ 2)
      (2 * g₀ * ∑ x, u t x * stencilOp (lap wo wd) (u t) x) t := by
    intro t
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => (hasDerivAt_pi.1 (hu t) x).pow 2
    convert h using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => ?_
  rw [(hd t).deriv]
  have := (energy_nonpos hwo hwd (u t)).1
  nlinarith

end Periodic

end LaplacianPrecession
