import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Paper7Seam

-- The slack multiplier is allowed to depend on the chosen cut.
theorem remove_mesh {v b d : ℝ} (hd : 0 ≤ d)
    (h : ∀ u : ℝ, 0 < u → v ≤ b + d * u) : v ≤ b := by
  by_contra! he
  have hp : 0 < d + 1 := by linarith
  have hu : 0 < (v - b) / (d + 1) := div_pos (by linarith) hp
  have ht := h _ hu
  have eq := mul_div_cancel₀ (v - b) hp.ne'
  nlinarith

-- The transcript may include all observations and previously computed costs.
theorem adaptive_bound {Y A Ω : Type*} (k target aux : Y → A → ℝ)
    (mu : Y → ℝ) (C eps : ℝ)
    (haux : ∀ y a, 0 ≤ aux y a)
    (h : ∀ y a (u : ℝ), 0 < u →
      k y a ≤ target y a + C * eps * mu y + aux y a * u)
    (choose : Ω → Y → A) (w : Ω) (y : Y) :
    k y (choose w y) ≤ target y (choose w y) + C * eps * mu y :=
  remove_mesh (haux y (choose w y)) (h y (choose w y))

theorem all_selectors_iff {A Ω : Type*}
    (loss : Ω → A → ℝ) (c : ℝ) :
    (∀ f : Ω → A, ∀ w, loss w (f w) ≤ c) ↔
    (∀ w a, loss w a ≤ c) := by
  constructor
  · intro h w a
    exact h (fun _ => a) w
  · intro h f w
    exact h w (f w)

-- The sharp dimensional obstruction for two independent lists of rows.
theorem two_lists (r s d : ℝ) :
    min d (r + s) - max r s ≤ d / 2 := by
  have h₁ := min_le_left d (r + s)
  have h₂ := min_le_right d (r + s)
  have h₃ := le_max_left r s
  have h₄ := le_max_right r s
  linarith

-- Excess above the flat initial profile is a sum of squares.
theorem quadratic_defect {ι : Type*} (S : Finset ι) (p : ι → ℝ) (x : ℝ)
    (mass : ∑ i ∈ S, p i = (S.card : ℝ) * x) :
    ∑ i ∈ S, (1 - p i)^2 =
      (S.card : ℝ) * (1 - x)^2 + ∑ i ∈ S, (p i - x)^2 := by
  have hz : ∑ i ∈ S, (p i - x) = 0 := by
    rw [Finset.sum_sub_distrib, mass]
    simp
  calc
    _ = ∑ i ∈ S, ((1 - x)^2 + (p i - x)^2 + (2 * x - 2) * (p i - x)) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz]
      simp

noncomputable def slope (f : ℝ → ℝ) (x : ℝ) : ℝ := (f x - f 0) / x

theorem slope_test (f : ℝ → ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < slope f x - slope f y ↔ x * (f y - f 0) < y * (f x - f 0) := by
  rw [sub_pos, slope, slope, div_lt_div_iff₀ hy hx, mul_comm _ x, mul_comm _ y]

theorem affine_zero (a c x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    slope (fun u => a * u + c) x - slope (fun u => a * u + c) y = 0 := by
  unfold slope
  field_simp
  ring

theorem quadratic_gap (s x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    s * (slope (fun u => (1 - u)^2) x - slope (fun u => (1 - u)^2) y)
      = s * (x - y) := by
  unfold slope
  field_simp
  ring

theorem surplus (N s g : ℝ) (hn : 0 < N) (hs : 0 < s)
    (hg : 0 < g) (hc : 0 < N - g / s) :
    s * (1 / (N - g / s) - 1 / N) = g / (N * (N - g / s)) ∧
      0 < s * (1 / (N - g / s) - 1 / N) := by
  have eq : s * (1 / (N - g / s) - 1 / N) = g / (N * (N - g / s)) := by
    have hh : 0 < s * N - g := by
      have hh := (div_lt_iff₀ hs).mp (sub_pos.mp hc)
      nlinarith
    field_simp [hh.ne']
    ring
  exact ⟨eq, eq.symm ▸ (div_pos hg (mul_pos hn hc))⟩

#print axioms remove_mesh
#print axioms adaptive_bound
#print axioms all_selectors_iff
#print axioms two_lists
#print axioms quadratic_defect
#print axioms slope_test
#print axioms affine_zero
#print axioms quadratic_gap
#print axioms surplus
end Paper7Seam
