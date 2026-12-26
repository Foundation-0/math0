/-
Layer choice in CycleCore.md after scaling the masses to integers.
T a = 2 M - S a, so T a - T (a+1) is the mass of layer a+1.
-/
namespace OddGirth.CycleCore

private theorem step {x y t : Nat}
    (h : 4*(t+2)*y ≤ (4*t+3)*x) :
    y^4*(t+2)^5 ≤ x^4*(t+1)^5 := by
  have ratio : (4*t+3)^4*(t+2) ≤ 256*(t+1)^5 := by
    apply Nat.le.intro (k := 160*t^3 + 400*t^2 + 335*t + 94)
    grind only
  apply Nat.le_of_mul_le_mul_left (c := 256) _ (by decide)
  calc
    256*(y^4*(t+2)^5) = (4*(t+2)*y)^4*(t+2) := by grind only
    _ ≤ ((4*t+3)*x)^4*(t+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 4)
    _ = x^4*((4*t+3)^4*(t+2)) := by grind only
    _ ≤ x^4*(256*(t+1)^5) := Nat.mul_le_mul_left _ ratio
    _ = 256*(x^4*(t+1)^5) := by grind only

private theorem finish {m : Nat} (hm : 3 ≤ m) :
    16*(m+1)^5 < (m+m+1)^5 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  apply Nat.lt_of_succ_le
  apply Nat.le.intro (k := 16*t^5 + 240*t^4 + 1360*t^3 + 3480*t^2 + 3530*t + 422)
  grind only

def cap (m a : Nat) := if a = 0 ∧ m ≤ 2 then 3*m+2 else 3*(m+a+2)

theorem radius {M m : Nat} (pos : 0 < M) (hm : 0 < m)
    (T : Nat → Nat) (upper : T 0 ≤ 2*M) (lower : M ≤ T m)
    (decr : ∀ a < m, T (a+1) ≤ T a) :
    ∃ a < m, 4*cap m a*(T a-T (a+1)) < 15*T a := by
  apply Classical.byContradiction
  intro h
  have bad (a : Nat) (ha : a < m) :
      15*T a ≤ 4*cap m a*(T a-T (a+1)) :=
    Nat.le_of_not_gt (fun p => h ⟨a, ha, p⟩)
  by_cases small : m < 3
  · rcases (show m = 1 ∨ m = 2 by omega) with h1|h2
    · subst m
      have j := bad 0 (by decide)
      have d0 : T 1 ≤ T 0 := decr 0 (by decide)
      simp [cap] at j
      omega
    · subst m
      have j := bad 0 (by decide)
      have d0 : T 1 ≤ T 0 := decr 0 (by decide)
      have l := bad 1 (by decide)
      have d1 : T 2 ≤ T 1 := decr 1 (by decide)
      simp [cap] at j l
      omega
  have cmp (a : Nat) (ha : a < m) :
      4*(m+a+2)*T (a+1) ≤ (4*(m+a)+3)*T a := by
    have b := bad a ha
    rw [show 4*cap m a = 12*(m+a+2) by unfold cap; split <;> omega] at b
    have eq : 12*(m+a+2)*(T a-T (a+1)) + 12*(m+a+2)*T (a+1) =
        12*(m+a+2)*T a := by rw [← Nat.mul_add, Nat.sub_add_cancel (decr a ha)]
    have l : 12*(m+a+2)*T a = 15*T a + 3*((4*(m+a)+3)*T a) := by grind only
    have r : 12*(m+a+2)*T (a+1) = 3*(4*(m+a+2)*T (a+1)) := by grind only
    omega
  have mono (a : Nat) (ha : a ≤ m) :
      (T a)^4*(m+a+1)^5 ≤ (T 0)^4*(m+1)^5 := by
    induction a with
    | zero => exact Nat.le_refl _
    | succ a ih =>
      exact Nat.le_trans (step (cmp a ha)) (ih (Nat.le_of_lt ha))
  have absurd : M^4*(m+m+1)^5 < M^4*(m+m+1)^5 := by
    calc
      M^4*(m+m+1)^5 ≤ (T m)^4*(m+m+1)^5 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left lower 4)
      _ ≤ (T 0)^4*(m+1)^5 := mono m (Nat.le_refl _)
      _ ≤ (2*M)^4*(m+1)^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left upper 4)
      _ = M^4*(16*(m+1)^5) := by grind only
      _ < M^4*(m+m+1)^5 := Nat.mul_lt_mul_of_pos_left (finish (by omega)) (Nat.pow_pos pos)
  exact Nat.lt_irrefl _ absurd

#print axioms radius
end OddGirth.CycleCore
