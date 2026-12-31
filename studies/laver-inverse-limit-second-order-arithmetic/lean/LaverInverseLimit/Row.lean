/-!
# Rows of Laver tables in complement form

`row M z j` is the `j`-th entry of the composition row of the element `M - 1 - z`,
written in complement form.  All rows are strictly decreasing until they hit `0`,
and then they restart.
-/
namespace LaverInverseLimit

/-- Fuelled recursion for the rows. -/
def rowAux (M : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, z, j =>
    Nat.rec z (fun _ s => if s = 0 then z else rowAux M f (s - 1) (M - 1 - z)) j

def row (M z j : Nat) : Nat := rowAux M (z + 1) z j

theorem rowAux_zero (M f z : Nat) : rowAux M (f + 1) z 0 = z := rfl

theorem rowAux_succ (M f z j : Nat) : rowAux M (f + 1) z (j + 1) =
    if rowAux M (f + 1) z j = 0 then z
    else rowAux M f (rowAux M (f + 1) z j - 1) (M - 1 - z) := rfl

theorem rowAux_le (M : Nat) : ∀ f z j, rowAux M f z j ≤ z := by
  intro f
  induction f with
  | zero => intro z j; exact Nat.zero_le _
  | succ f ih =>
    intro z j
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ihj =>
      rw [rowAux_succ]
      split
      · exact Nat.le_refl _
      · have := ih (rowAux M (f + 1) z j - 1) (M - 1 - z)
        omega

theorem rowAux_fuel (M : Nat) : ∀ f g z j, z < f → z < g → rowAux M f z j = rowAux M g z j := by
  intro f
  induction f with
  | zero => intro g z j h; omega
  | succ f ih =>
    intro g z j hf hg
    cases g with
    | zero => omega
    | succ g =>
      induction j with
      | zero => rfl
      | succ j ihj =>
        rw [rowAux_succ, rowAux_succ, ← ihj]
        split
        · rfl
        · have := rowAux_le M (f + 1) z j
          exact ih g _ _ (by omega) (by omega)

theorem row_zero (M z : Nat) : row M z 0 = z := rfl

theorem row_le (M z j : Nat) : row M z j ≤ z := rowAux_le _ _ _ _

theorem row_succ (M z j : Nat) : row M z (j + 1) =
    if row M z j = 0 then z else row M (row M z j - 1) (M - 1 - z) := by
  unfold row
  rw [rowAux_succ]
  split
  · rfl
  · have := rowAux_le M (z + 1) z j
    exact rowAux_fuel _ _ _ _ _ (by omega) (by omega)

theorem row_lt (M z j : Nat) (h : row M z j ≠ 0) : row M z (j + 1) < row M z j := by
  rw [row_succ, ite_eq_right h]
  have := row_le M (row M z j - 1) (M - 1 - z)
  omega

/-- A zero at position `p - 1` makes the row periodic with period `p`. -/
theorem row_periodic (M z p : Nat) (hp : 0 < p) (h : row M z (p - 1) = 0) :
    ∀ j, row M z (j + p) = row M z j := by
  intro j
  induction j with
  | zero =>
    have : 0 + p = (p - 1) + 1 := by omega
    rw [this, row_succ, ite_eq_left h, row_zero]
  | succ j ih =>
    have : j + 1 + p = (j + p) + 1 := by omega
    rw [this, row_succ, row_succ, ih]

theorem row_periodic_mul (M z p : Nat) (hp : 0 < p) (h : row M z (p - 1) = 0) (t j : Nat) :
    row M z (j + p * t) = row M z j := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, row_periodic M z p hp h, ih]

/-- The full mask counts down. -/
theorem row_full (M : Nat) : ∀ j, j < M → row M (M - 1) j = M - 1 - j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [row_succ, ih (by omega), ite_eq_right (by omega)]
    have : M - 1 - (M - 1) = 0 := by omega
    rw [this, row_zero]; omega

/-- `Ord M z o`: the zeros of the row of `z` sit exactly at the multiples of `2 ^ o`. -/
def Ord (M z o : Nat) : Prop := ∀ j, row M z j = 0 ↔ 2 ^ o ∣ j + 1

theorem Ord.period {M z o : Nat} (h : Ord M z o) (t j : Nat) :
    row M z (j + 2 ^ o * t) = row M z j := by
  have hp : 0 < 2 ^ o := Nat.two_pow_pos o
  apply row_periodic_mul M z (2 ^ o) hp
  rw [h]; exact ⟨1, by omega⟩

theorem Ord.of_first {M z o : Nat} (h0 : row M z (2 ^ o - 1) = 0)
    (h1 : ∀ j, j < 2 ^ o - 1 → row M z j ≠ 0) : Ord M z o := by
  have hp : 0 < 2 ^ o := Nat.two_pow_pos o
  intro j
  have e : row M z j = row M z (j % 2 ^ o) := by
    have := row_periodic_mul M z (2 ^ o) hp h0 (j / 2 ^ o) (j % 2 ^ o)
    rw [Nat.mod_add_div] at this; exact this
  have hl := Nat.mod_lt j hp
  have hd := Nat.div_add_mod j (2 ^ o)
  rw [e]
  constructor
  · intro hz
    have : j % 2 ^ o = 2 ^ o - 1 := by
      rcases Nat.lt_or_ge (j % 2 ^ o) (2 ^ o - 1) with h | h
      · exact absurd hz (h1 _ h)
      · omega
    exact ⟨j / 2 ^ o + 1, by rw [Nat.mul_add]; omega⟩
  · rintro ⟨t, ht⟩
    have : j % 2 ^ o = 2 ^ o - 1 := by
      cases t with
      | zero => omega
      | succ t =>
        have h2 : j = (2 ^ o - 1) + 2 ^ o * t := by rw [Nat.mul_succ] at ht; omega
        rw [h2, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
    rw [this]; exact h0

/-- Statement of the width induction. -/
def Good (m : Nat) : Prop := ∀ z, z < 2 ^ m → ∃ o, o ≤ m ∧ Ord (2 ^ m) z o

theorem Good.shift {m : Nat} (h : Good m) {z : Nat} (hz : z < 2 ^ m) (j : Nat) :
    row (2 ^ m) z (j + 2 ^ m) = row (2 ^ m) z j := by
  obtain ⟨o, ho, hO⟩ := h z hz
  have : 2 ^ m = 2 ^ o * 2 ^ (m - o) := by rw [← Nat.pow_add]; congr 1; omega
  have h2 := hO.period (2 ^ (m - o)) j
  rw [← this] at h2; exact h2

/-- Rows do not depend on the ambient width. -/
theorem row_widen {m : Nat} (h : Good m) : ∀ z, z < 2 ^ m → ∀ j,
    row (2 ^ (m + 1)) z j = row (2 ^ m) z j := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro hz j
    induction j with
    | zero => rfl
    | succ j ihj =>
      rw [row_succ, row_succ, ihj]
      split
      · rfl
      · have hl := row_le (2 ^ m) z j
        have e : 2 ^ (m + 1) - 1 - z = (2 ^ m - 1 - z) + 2 ^ m := by
          rw [Nat.pow_succ]; omega
        rw [e, ih _ (by omega) (by omega), h.shift (by omega)]

/-- Reduction modulo `2 ^ m` of the rows of width `m + 1`. -/
theorem row_reduce {m : Nat} (h : Good m) : ∀ z0, z0 < 2 ^ m → ∀ j,
    row (2 ^ (m + 1)) (2 ^ m + z0) j % 2 ^ m = row (2 ^ m) z0 j := by
  have hM : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
  have hpos := Nat.two_pow_pos m
  intro z0
  induction z0 using Nat.strongRecOn with
  | ind z0 ih =>
    intro hz j
    induction j with
    | zero => rw [row_zero, row_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hz]
    | succ j ihj =>
      have hl := row_le (2 ^ (m + 1)) (2 ^ m + z0) j
      have hl0 := row_le (2 ^ m) z0 j
      have e : 2 ^ (m + 1) - 1 - (2 ^ m + z0) = 2 ^ m - 1 - z0 := by omega
      rw [row_succ, row_succ, ← ihj, e]
      generalize hs : row (2 ^ (m + 1)) (2 ^ m + z0) j = s at *
      by_cases h0 : s = 0
      · subst h0; simp only [Nat.zero_mod, ite_true]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hz]
      · rw [ite_eq_right h0]
        by_cases h1 : s < 2 ^ m
        · rw [Nat.mod_eq_of_lt h1, ite_eq_right h0, row_widen h _ (by omega)]
          have := row_le (2 ^ m) (s - 1) (2 ^ m - 1 - z0)
          exact Nat.mod_eq_of_lt (by omega)
        · have hs2 : s % 2 ^ m = s - 2 ^ m := by
            rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
          by_cases h2 : s = 2 ^ m
          · have : s % 2 ^ m = 0 := by omega
            rw [ite_eq_left this, h2, row_widen h _ (by omega), row_full _ _ (by omega)]
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [ite_eq_right (by omega), hs2]
            have e2 : s - 1 = 2 ^ m + (s - 2 ^ m - 1) := by omega
            rw [e2, ih _ (by omega) (by omega)]

theorem good_all : ∀ m, Good m := by
  intro m
  induction m with
  | zero =>
    intro z hz
    have : z = 0 := by simpa using hz
    subst this
    refine ⟨0, Nat.le_refl _, ?_⟩
    apply Ord.of_first
    · rfl
    · intro j hj; simp at hj
  | succ m h =>
    have hM : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    intro z hz
    by_cases hlt : z < 2 ^ m
    · obtain ⟨o, ho, hO⟩ := h z hlt
      refine ⟨o, by omega, ?_⟩
      intro j; rw [row_widen h z hlt]; exact hO j
    · obtain ⟨z0, rfl⟩ : ∃ z0, z = 2 ^ m + z0 := ⟨z - 2 ^ m, by omega⟩
      have hz0 : z0 < 2 ^ m := by omega
      obtain ⟨o, ho, hO⟩ := h z0 hz0
      have hp := Nat.two_pow_pos o
      have red := row_reduce h z0 hz0
      have dvd : ∀ j, row (2 ^ (m + 1)) (2 ^ m + z0) j = 0 → 2 ^ o ∣ j + 1 := by
        intro j hj; rw [← hO, ← red j, hj]; exact Nat.zero_mod _
      have small : ∀ j, j < 2 ^ o - 1 → row (2 ^ (m + 1)) (2 ^ m + z0) j ≠ 0 := by
        intro j hj h0
        have := Nat.le_of_dvd (by omega) (dvd j h0); omega
      by_cases hc : row (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1) = 0
      · exact ⟨o, by omega, Ord.of_first hc small⟩
      · refine ⟨o + 1, by omega, ?_⟩
        have ho2 : 2 ^ (o + 1) = 2 ^ o + 2 ^ o := by rw [Nat.pow_succ]; omega
        have hr := red (2 ^ o - 1)
        rw [(hO (2 ^ o - 1)).2 ⟨1, by omega⟩] at hr
        have hl := row_le (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1)
        have hv : row (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1) = 2 ^ m := by
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hr
          have ht2 : t = 1 := by
            rcases t with _ | _ | t
            · omega
            · rfl
            · exfalso
              have : 2 ^ m * (t + 1 + 1) = 2 ^ m * t + 2 ^ m + 2 ^ m := by
                rw [Nat.mul_succ, Nat.mul_succ]
              omega
          rw [ht, ht2, Nat.mul_one]
        have nz : ∀ j, j < 2 ^ (o + 1) - 1 → row (2 ^ (m + 1)) (2 ^ m + z0) j ≠ 0 := by
          intro j hj h0
          obtain ⟨t, ht⟩ := dvd j h0
          have : t = 1 := by
            rcases t with _ | _ | t
            · omega
            · rfl
            · exfalso
              have : 2 ^ o * (t + 1 + 1) = 2 ^ o * t + 2 ^ o + 2 ^ o := by
                rw [Nat.mul_succ, Nat.mul_succ]
              omega
          subst this
          have : j = 2 ^ o - 1 := by omega
          subst this; exact hc h0
        have below : ∀ i, i < 2 ^ o →
            row (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1 + i + 1) < 2 ^ m := by
          intro i
          induction i with
          | zero =>
            intro _
            have := row_lt (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1) hc
            rw [hv] at this; exact this
          | succ i ihi =>
            intro hi
            have a := ihi (by omega)
            have b := row_lt (2 ^ (m + 1)) (2 ^ m + z0) (2 ^ o - 1 + i + 1) (nz _ (by omega))
            have : 2 ^ o - 1 + (i + 1) + 1 = 2 ^ o - 1 + i + 1 + 1 := by omega
            rw [this]; omega
        apply Ord.of_first _ nz
        have a := below (2 ^ o - 1) (by omega)
        have e : 2 ^ o - 1 + (2 ^ o - 1) + 1 = 2 ^ (o + 1) - 1 := by omega
        rw [e] at a
        have b := red (2 ^ (o + 1) - 1)
        rw [(hO (2 ^ (o + 1) - 1)).2 ⟨2, by omega⟩, Nat.mod_eq_of_lt a] at b
        exact b

end LaverInverseLimit
