import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
/-
Scalar core (over the reals) of the proof in README.md.
Formalized: the two local 'heavy block' inequalities and the final bookkeeping.
NOT formalized: spectral decomposition, the PSD-distance formula, twin symmetry,
the graph-structure lemma, or the cited theorems (Zhang; cograph Theorems 5 and 6).
-/
namespace SquareEnergyConesJoins

/-- Polynomial behind the induced-P3 deletion lemma. -/
theorem p3_poly (y : ℝ) (h : 4*y^2 ≤ 1) :
    6*((1-4*y^2)*(1-2*y^2)) < 16*(1-y)^4 := by
  have h1 : (1-4*y^2)*(1-2*y^2) ≤ (1-3*y^2)^2 := by nlinarith [sq_nonneg (y^2)]
  have h2 : 0 < 1-3*y^2 := by nlinarith
  have h3 : (5/2)*(1-3*y^2) < 4*(1-y)^2 := by nlinarith [sq_nonneg (y-8/23)]
  have h4 : ((5/2)*(1-3*y^2))^2 < (4*(1-y)^2)^2 :=
    pow_lt_pow_left₀ h3 (by positivity) (by norm_num)
  nlinarith [sq_nonneg (1-3*y^2), sq_nonneg (y^2)]

/-- P3 lemma (Zhang, Lemma 4.1), scalar form: M = [[a,b,d],[b,c,e],[d,e,f]] PSD
(only the test vectors (1,-t,1) are used) cannot have all three row costs at most 1. -/
theorem p3_heavy_row (a b c d e f : ℝ) (hc : 0 ≤ c)
    (hpsd : ∀ t : ℝ, 0 ≤ (a+f+2*d) - 2*t*(b+e) + t^2*c)
    (h1 : a^2 + 2*(1-b)^2 + 2*d^2 ≤ 1)
    (h2 : c^2 + 2*(1-b)^2 + 2*(1-e)^2 ≤ 1)
    (h3 : f^2 + 2*(1-e)^2 + 2*d^2 ≤ 1) : False := by
  obtain ⟨y, hy⟩ : ∃ y, y = 1 - (b+e)/2 := ⟨_, rfl⟩
  have hbe : b + e = 2*(1-y) := by linarith
  have hs : 2*y^2 ≤ (1-b)^2 + (1-e)^2 := by
    subst hy; nlinarith [sq_nonneg (b-e)]
  have hC : c^2 ≤ 1-4*y^2 := by linarith
  have hS : a^2+f^2+4*d^2 ≤ 2*(1-2*y^2) := by linarith
  have hy1 : 4*y^2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hF : (a+f+2*d)^2 ≤ 6*(1-2*y^2) := by
    nlinarith [sq_nonneg (a-f), sq_nonneg (a-2*d), sq_nonneg (f-2*d)]
  have hylt : y ≤ 1/2 := by nlinarith
  have hdisc : (2*(1-y))^2 ≤ c*(a+f+2*d) := by
    rcases eq_or_lt_of_le hc with h0 | h0
    · exfalso
      have hF0 : 0 ≤ a+f+2*d := by simpa using hpsd 0
      have := hpsd (a+f+2*d+1)
      rw [hbe, ← h0] at this
      nlinarith
    · have := hpsd ((b+e)/c)
      have e1 : c*((a+f+2*d) - 2*((b+e)/c)*(b+e) + ((b+e)/c)^2*c)
          = c*(a+f+2*d) - (b+e)^2 := by field_simp; ring
      have := mul_nonneg hc this
      rw [e1, hbe] at this
      linarith
  have hsq : ((2*(1-y))^2)^2 ≤ (c*(a+f+2*d))^2 :=
    pow_le_pow_left₀ (by positivity) hdisc 2
  have hprod : c^2*(a+f+2*d)^2 ≤ (1-4*y^2)*(6*(1-2*y^2)) :=
    mul_le_mul hC hF (sq_nonneg _) (by linarith)
  have := p3_poly y hy1
  nlinarith

/-- Cauchy-Schwarz bound on the averaged block entry (rho = 1/r). -/
theorem block_cs (r ρ e q h : ℝ) (hρ : 0 ≤ ρ) (hr : r*ρ = 1) :
    (e + 2*q - ρ*h)^2 ≤ (1+ρ)^2*(e^2 + 2*r*q^2 + h^2) := by
  have key : (1+ρ)^2*(e^2 + 2*r*q^2 + h^2) - (e + 2*q - ρ*h)^2
      = 2*ρ*(r*q-e)^2 + (ρ*e+h)^2 + 2*ρ*(h+q)^2 := by
    linear_combination (2*q^2*(2 + ρ - r) + 4*e*q) * hr
  have : 0 ≤ 2*ρ*(r*q-e)^2 + (ρ*e+h)^2 + 2*ρ*(h+q)^2 := by positivity
  linarith

/-- Numerical end case of the heavy block lemma (large clique, tau > 1). -/
theorem light_case (c τ β : ℝ) (h1 : (2-β)^2 ≤ 2*c) (hτ1 : 1 < τ) (hτ2 : τ ≤ 2)
    (hβ : 8*β^2 ≤ 3*τ) : 4 < 4*c^2 + 2*τ := by
  by_cases ht : τ < 6/5
  · have hb : β < 7/10 := by nlinarith
    have h3 : (13/10:ℝ)^2 < (2-β)^2 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h4 : (169/200:ℝ) < c := by linarith
    nlinarith
  · push Not at ht
    have hb : β < 87/100 := by nlinarith
    have h3 : (113/100:ℝ)^2 < (2-β)^2 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h4 : (12769/20000:ℝ) < c := by linarith
    nlinarith

/-- Heavy block lemma. W is a nonadjacent pair on one side; D = {u} + clique of r twins on the
other. c, e, q, p are averaged entries of the positive part, x = 1 - P_wu, y = 1 - P_wz.
If deleting D costs at most r+1, then 4c^2 + 2 tau > 4, tau = 4x^2 + 4ry^2. -/
theorem heavy_block (r c e q p x y : ℝ) (hr : r = 1 ∨ 2 ≤ r) (hc : 0 ≤ c)
    (hpsd : (2-x-y)^2 ≤ c*(e+2*q+p))
    (hD : e^2 + 2*r*q^2 + r*p^2 + r*(r-1)*(1-p)^2 + (4*x^2+4*r*y^2) ≤ r+1) :
    4 < 4*c^2 + 2*(4*x^2+4*r*y^2) := by
  have hr1 : 1 ≤ r := by rcases hr with h | h <;> linarith
  have hrpos : 0 < r := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r⁻¹ := ⟨_, rfl⟩
  have hrρ : r*ρ = 1 := by rw [hρ]; exact mul_inv_cancel₀ hrpos.ne'
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by nlinarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 4*x^2+4*r*y^2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = r*(1-p)-1 := ⟨_, rfl⟩
  have hp : p = 1 - ρ - ρ*h := by rw [hh]; linear_combination (1-p)*hrρ
  have hbud : e^2 + 2*r*q^2 + h^2 ≤ 2 - τ := by
    have e1 : r*p^2 + r*(r-1)*(1-p)^2 - r = (r*(1-p)-1)^2 - 1 := by ring
    rw [hh, hτ]; linarith
  have hT0 : 0 ≤ 2 - τ := le_trans (by positivity) hbud
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt (2-τ) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Real.sqrt_nonneg _
  have hS2 : S^2 = 2-τ := by rw [hS]; exact Real.sq_sqrt hT0
  have hlin : e + 2*q - ρ*h ≤ (1+ρ)*S := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (e+2*q-ρ*h)^2 ≤ (1+ρ)^2*(e^2+2*r*q^2+h^2) := block_cs r ρ e q h hρ0.le hrρ
      _ ≤ (1+ρ)^2*(2-τ) := mul_le_mul_of_nonneg_left hbud (by positivity)
      _ = ((1+ρ)*S)^2 := by rw [mul_pow, hS2]
  have hE : e+2*q+p ≤ 1-ρ+(1+ρ)*S := by rw [hp]; linarith
  have hβ : 2*(x+y)^2 ≤ τ := by
    rw [hτ]; nlinarith [sq_nonneg (x-y), mul_nonneg (sub_nonneg.2 hr1) (sq_nonneg y)]
  obtain ⟨β, hb⟩ : ∃ β, β = x+y := ⟨_, rfl⟩
  have hx : (2-x-y)^2 = (2-β)^2 := by rw [hb]; ring
  rw [hx] at hpsd
  rw [← hb] at hβ
  rw [← hτ]
  have hquad : (17/12)*S^2 < (2-β)^2 := by
    rw [hS2]; nlinarith [sq_nonneg (β-12/23)]
  by_cases hcase : r = 1 ∨ 1 ≤ S
  · -- here the averaged entry is at most 2S
    have hE2 : e+2*q+p ≤ 2*S := by
      rcases hcase with h1 | h1
      · have : ρ = 1 := by rw [h1] at hrρ; linarith
        rw [this] at hE; linarith
      · have := mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 h1)
        nlinarith
    have h1 : (17/12)*S^2 < c*(2*S) :=
      lt_of_lt_of_le hquad (le_trans hpsd (mul_le_mul_of_nonneg_left hE2 hc))
    have hSpos : 0 < S := by
      rcases eq_or_lt_of_le hS0 with h0 | h0
      · rw [← h0] at h1; norm_num at h1
      · exact h0
    have h2 : (17/24)*S < c := by
      by_contra hn
      push Not at hn
      nlinarith
    nlinarith [mul_pos hSpos hSpos]
  · push Not at hcase
    obtain ⟨hrne, hS1⟩ := hcase
    have hr2 : 2 ≤ r := by rcases hr with h | h; exact absurd h hrne; exact h
    have hE2 : e+2*q+p ≤ 2 := by
      have : (1+ρ)*S ≤ (1+ρ)*1 := mul_le_mul_of_nonneg_left hS1.le (by positivity)
      linarith
    have h1 : (2-β)^2 ≤ 2*c := by
      have := mul_le_mul_of_nonneg_left hE2 hc
      linarith
    have hτ1 : 1 < τ := by
      have : S^2 < 1 := pow_lt_one₀ hS0 hS1 (by norm_num)
      linarith
    have hβ2 : 8*β^2 ≤ 3*τ := by
      have e1 : 3*(4*x^2+4*r*y^2) - 8*(x+y)^2 = 4*(x-2*y)^2 + 12*((r-2)*y^2) := by ring
      have e2 : 0 ≤ (r-2)*y^2 := mul_nonneg (by linarith) (sq_nonneg y)
      rw [hτ, hb]; linarith [sq_nonneg (x-2*y)]
    exact light_case c τ β h1 hτ1 (by linarith) hβ2

/-- Two disjoint blocks: if neither can be cheaply deleted, the pair W costs more than 4. -/
theorem pair_cost (c τ₁ τ₂ sW : ℝ) (h1 : 4 < 4*c^2+2*τ₁) (h2 : 4 < 4*c^2+2*τ₂)
    (hW : 4*c^2+τ₁+τ₂ ≤ sW) : 4 < sW := by linarith

/-- Inductive bookkeeping. `Red s n` : s is a lower bound for s^- of an order n graph. -/
inductive Red : ℝ → ℝ → Prop
  | cograph {s n : ℝ} : n ≤ s → Red s n                             -- Theorem 6, prior
  | p3 {s s' n : ℝ} : Red s' (n-1) → s' + 1 < s → Red s n           -- P3 deletion
  | block {s s' n r : ℝ} : Red s' (n-(r+1)) → s' + (r+1) ≤ s → Red s n
  | pairJoin {s s' n : ℝ} : (n-2)-1 ≤ s' → s' + 4 ≤ s → Red s n     -- G - W is a join
  | pairLast {s s' n : ℝ} : (n-2)-2 ≤ s' → s' + 4 ≤ s → Red s n     -- V1 = W, gamma(G2) ≤ 2

theorem red_bound {s n : ℝ} (h : Red s n) : n ≤ s := by
  induction h with
  | cograph h => exact h
  | p3 _ h ih => linarith
  | block _ h ih => linarith
  | pairJoin h1 h2 => linarith
  | pairLast h1 h2 => linarith

#print axioms p3_poly
#print axioms p3_heavy_row
#print axioms block_cs
#print axioms heavy_block
#print axioms pair_cost
#print axioms red_bound

end SquareEnergyConesJoins
