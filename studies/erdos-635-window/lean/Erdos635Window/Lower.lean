import Erdos635Window.Basic

/-!
# The construction

`W t = {1, …, 2t - 1} ∪ {odd numbers} ∪ {multiples of 8 that are ≥ 4t}`.

Every conflict `a < b` with `b ≤ 5t` has the form `(a, b) = ((k - 1)d, kd)` with `d ≥ t` and
`k ∈ {2, 3, 4}`, or `(4t, 5t)`. `W t` avoids all of them for `N < 5t`, and also at `N = 5t`
unless `8 ∣ t`; in that case `W t` minus the single point `5t` still works.
-/

namespace Erdos635Window

def W (t : Nat) (k : Nat) : Bool :=
  decide (k ≤ 2 * t - 1 ∨ k % 2 = 1 ∨ (k % 8 = 0 ∧ 4 * t ≤ k))

/-- `W t` with the point `5t` removed. -/
def Wd (t : Nat) (k : Nat) : Bool :=
  decide ((k ≤ 2 * t - 1 ∨ k % 2 = 1 ∨ (k % 8 = 0 ∧ 4 * t ≤ k)) ∧ k ≠ 5 * t)

/-- A conflict with larger endpoint at most `5t` has ratio `2`, `3`, `4`, or is `(4t, 5t)`. -/
theorem conflict_shape {t a b : Nat} (hb : b ≤ 5 * t) (ha : 1 ≤ a)
    (hc : Conflict t a b) :
    b = 2 * (b - a) ∨ b = 3 * (b - a) ∨ b = 4 * (b - a) ∨ (b = 5 * t ∧ b - a = t) := by
  obtain ⟨hab, hd, k, hk⟩ := hc
  generalize hdd : b - a = d at hd hk
  have hk6 : k < 6 := by
    refine Nat.lt_of_not_le fun h => ?_
    have := Nat.mul_le_mul_left d h
    omega
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem W_admissible {t N : Nat} (ht : 1 ≤ t) (hN : N ≤ 5 * t) (h8 : N = 5 * t → t % 8 ≠ 0) :
    Admissible t N (W t) := by
  intro a b ha hb hA hB hc
  have hs := conflict_shape (by omega) ha hc
  obtain ⟨hab, hd, -⟩ := hc
  simp only [W, decide_eq_true_eq] at hA hB
  omega

theorem Wd_admissible {t : Nat} (ht : 1 ≤ t) : Admissible t (5 * t) (Wd t) := by
  intro a b ha hb hA hB hc
  have hs := conflict_shape hb ha hc
  obtain ⟨hab, hd, -⟩ := hc
  simp only [Wd, decide_eq_true_eq] at hA hB
  omega

theorem ind_W (t k : Nat) :
    ind (W t) k = if (k ≤ 2 * t - 1 ∨ k % 2 = 1 ∨ (k % 8 = 0 ∧ 4 * t ≤ k)) then 1 else 0 := by
  unfold ind W
  by_cases h : (k ≤ 2 * t - 1 ∨ k % 2 = 1 ∨ (k % 8 = 0 ∧ 4 * t ≤ k))
  · rw [decide_eq_true h]; split <;> simp_all
  · rw [decide_eq_false h]; split <;> simp_all

/-- `#(W t ∩ [1, N]) = min(N, 2t - 1) + #{odd in [2t, N]} + #{multiples of 8 in [4t, N]}`. -/
theorem card_W (t N : Nat) :
    card (W t) N = (N - (N - (2 * t - 1))) + ((N + 1) / 2 - t) + (N / 8 - (4 * t - 1) / 8) := by
  induction N with
  | zero => show S (ind (W t)) 0 = _; rw [S_zero]; omega
  | succ n ih =>
    unfold card at ih ⊢
    rw [S_succ, ih, ind_W]
    split <;> omega

theorem card_Wd {t : Nat} (ht : 1 ≤ t) : card (Wd t) (5 * t) = card (W t) (5 * t - 1) := by
  unfold card
  rw [S_pred _ (by omega : 1 ≤ 5 * t)]
  have h5 : Wd t (5 * t) = false := decide_eq_false (fun h => h.2 rfl)
  have h5' : ind (Wd t) (5 * t) = 0 := by unfold ind; rw [h5]; rfl
  rw [h5', Nat.add_zero]
  refine S_congr fun i _ h2 => ?_
  have hb : Wd t i = W t i := by
    unfold W Wd
    by_cases h : (i ≤ 2 * t - 1 ∨ i % 2 = 1 ∨ (i % 8 = 0 ∧ 4 * t ≤ i))
    · rw [decide_eq_true h, decide_eq_true ⟨h, by omega⟩]
    · rw [decide_eq_false h, decide_eq_false (fun h' => h h'.1)]
  unfold ind; rw [hb]

end Erdos635Window
