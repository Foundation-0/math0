import Erdos635Window.Upper
import Erdos635Window.Lower

/-!
# Main theorems

For `t ≥ 1` let `M(t, N)` be the largest size of a set `A ⊆ {1, …, N}` such that no `a < b` in
`A` has `b - a ≥ t` and `(b - a) ∣ b`. With

  `F(t, N) = N` for `N ≤ 2t - 1`, and
  `F(t, N) = ⌈N/2⌉ + t - 1 + max(0, ⌊N/8⌋ - ⌊(t - 1)/2⌋)` for `N ≥ 2t`,

* `exact_window`: `M(t, N) = F(t, N)` for every `N < 5t`;
* `boundary_exact`: `M(t, 5t) = F(t, 5t)` when `8 ∤ t`;
* `boundary_drop`: `M(t, 5t) = F(t, 5t) - 1` when `8 ∣ t`;
* `boundary_iff`: `F(t, 5t)` is the maximum at `N = 5t` iff `8 ∤ t`;
* `upper_six` (in `Upper`): `M(t, N) ≤ F(t, N)` for every `N < 6t`.
-/

namespace Erdos635Window

theorem card_W_eq_F {t N : Nat} (ht : 1 ≤ t) (hN : N ≤ 5 * t) : card (W t) N = F t N := by
  rw [card_W]
  unfold F
  split <;> omega

/-- **Exact window.** For `1 ≤ t` and `N < 5t`, the maximum is `F t N`. -/
theorem exact_window {t N : Nat} (ht : 1 ≤ t) (hN : N < 5 * t) : IsMaxCard t N (F t N) :=
  ⟨fun _ hA => upper_six ht (by omega) hA,
    W t, W_admissible ht (by omega) (by omega), card_W_eq_F ht (by omega)⟩

/-- At `N = 5t` the formula is still exact when `8 ∤ t`. -/
theorem boundary_exact {t : Nat} (ht : 1 ≤ t) (h8 : t % 8 ≠ 0) :
    IsMaxCard t (5 * t) (F t (5 * t)) :=
  ⟨fun _ hA => upper_six ht (by omega) hA,
    W t, W_admissible ht (Nat.le_refl _) (fun _ => h8), card_W_eq_F ht (Nat.le_refl _)⟩

/-- At `N = 5t` with `8 ∣ t` the maximum is exactly one less than `F t (5t)`. -/
theorem boundary_drop {t : Nat} (ht : 1 ≤ t) (h8 : t % 8 = 0) :
    IsMaxCard t (5 * t) (F t (5 * t) - 1) := by
  refine ⟨fun _ hA => ?_, Wd t, Wd_admissible ht, ?_⟩
  · have := upper_boundary ht h8 hA; omega
  · rw [card_Wd ht, card_W, F_of_ge (by omega)]
    omega

/-- The window `N < 5t` cannot be extended to `N ≤ 5t`: at `N = 5t` the value `F t (5t)` is the
maximum exactly when `8 ∤ t`. -/
theorem boundary_iff {t : Nat} (ht : 1 ≤ t) :
    IsMaxCard t (5 * t) (F t (5 * t)) ↔ t % 8 ≠ 0 := by
  refine ⟨fun h h8 => ?_, boundary_exact ht⟩
  have := IsMaxCard.unique h (boundary_drop ht h8)
  have : 2 * t ≤ 5 * t := by omega
  rw [F_of_ge this] at *
  omega

/-- The smallest instance: `t = 8`, `N = 40`, where `F = 29` but the maximum is `28`. -/
theorem t8_N40 : F 8 40 = 29 ∧ IsMaxCard 8 40 28 ∧ ¬ IsMaxCard 8 40 29 :=
  ⟨by decide, boundary_drop (t := 8) (by decide) (by decide),
    fun h => (boundary_iff (t := 8) (by decide)).mp h rfl⟩

end Erdos635Window
