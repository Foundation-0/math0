import LaverInverseLimit.Absorb

/-!
# The shift formula and the absorption theorem
-/
namespace LaverInverseLimit

/-- Hypothesis of the shift formula: every submask of `X`, placed above `c` low bits which
are not all one, has period dividing `2 ^ c`. -/
def Hyp (X c : Nat) : Prop :=
  ∀ X', Sub X' X → ∀ ρ, ρ < 2 ^ c - 1 → Lp (2 ^ c * X' + ρ) c

theorem Hyp.sub {X c Y : Nat} (h : Hyp X c) (hs : Sub Y X) : Hyp Y c :=
  fun X' h' => h X' (h'.trans hs)

/-- One low cycle of the row of `2 ^ c * X + (2 ^ c - 1)`. -/
theorem cycle {x X c : Nat} (hx : Hyp X c) {Y : Nat} (hY : Sub Y X)
    {u : Nat} (h0 : dot (2 ^ c * X + (2 ^ c - 1)) (u + (2 ^ c - 1)) = 2 ^ c * Y + (2 ^ c - 1))
    (hx' : x = 2 ^ c * X + (2 ^ c - 1)) :
    ∀ j, j ≤ 2 ^ c - 1 → dot x (u + (2 ^ c - 1 - j)) = 2 ^ c * Y + (2 ^ c - 1 - j) := by
  subst hx'
  have hp := Nat.two_pow_pos c
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have e : u + (2 ^ c - 1 - j) = u + (2 ^ c - 1 - (j + 1)) + 1 := by omega
    rw [e] at h1
    rw [dot_step_pos (by omega), h1]
    have hl := hx Y hY (2 ^ c - 1 - (j + 1)) (by omega)
    have e2 : 2 ^ c * Y + (2 ^ c - 1 - j) - 1 = 2 ^ c * Y + (2 ^ c - 1 - (j + 1)) := by omega
    rw [e2, hl.congr (w' := 2 ^ c - 1) (by rw [Nat.mul_add_mod]), hl.neg_one]

theorem lt_big (a b : Nat) : a < 2 ^ (b + a) :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))

theorem big_index (c B : Nat) : 2 ^ (c + B) - 1 = 2 ^ c * (2 ^ B - 1) + (2 ^ c - 1) := by
  have hp := Nat.two_pow_pos c
  have hq := Nat.two_pow_pos B
  have : 2 ^ c * 1 ≤ 2 ^ c * 2 ^ B := Nat.mul_le_mul_left _ hq
  rw [Nat.pow_add, Nat.mul_sub, Nat.mul_one]
  omega

theorem mul_full_lt {c X B : Nat} (h : X < 2 ^ B) : 2 ^ c * X + (2 ^ c - 1) < 2 ^ (c + B) := by
  have hp := Nat.two_pow_pos c
  have : 2 ^ c * (X + 1) ≤ 2 ^ c * 2 ^ B := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add] at this
  rw [Nat.pow_add]; omega

/-- After the first low cycle the low bits are gone. -/
theorem first_cycle {X c B : Nat} (hx : Hyp X c) (hB : X < 2 ^ B) :
    dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * (2 ^ B - 1)) = 2 ^ c * X := by
  have h0 := dot_neg_one (mul_full_lt (c := c) hB)
  rw [big_index] at h0
  have := cycle hx (fun _ h => h) h0 rfl (2 ^ c - 1) (Nat.le_refl _)
  simpa using this

/-- The shift formula. -/
theorem shift_formula {X c : Nat} (hx : Hyp X c) (i i' : Nat) (hi : i' < 2 ^ c) :
    dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + i') = dot (2 ^ c * X) i + i' := by
  have hp := Nat.two_pow_pos c
  -- entries of the row of `2 ^ c * X`
  have ent : ∀ i, ∃ Y, dot (2 ^ c * X) i = 2 ^ c * Y ∧ Sub Y X := by
    intro i
    have h1 := dot_mod c (2 ^ c * X) i
    rw [Nat.mul_mod_right, zero_dot] at h1
    obtain ⟨Y, hY⟩ := Nat.dvd_of_mod_eq_zero h1
    refine ⟨Y, hY, ?_⟩
    have h2 := (sub_dot (2 ^ c * X) i).div c
    rwa [hY, Nat.mul_div_cancel_left _ hp, Nat.mul_div_cancel_left _ hp] at h2
  -- it is enough to know the top of each low cycle
  have fill : ∀ i, dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + (2 ^ c - 1)) =
      dot (2 ^ c * X) i + (2 ^ c - 1) → ∀ i', i' < 2 ^ c →
      dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + i') = dot (2 ^ c * X) i + i' := by
    intro i h i' hi'
    obtain ⟨Y, hY, hs⟩ := ent i
    rw [hY] at h ⊢
    have := cycle hx hs h rfl (2 ^ c - 1 - i') (by omega)
    have e : 2 ^ c - 1 - (2 ^ c - 1 - i') = i' := by omega
    rwa [e] at this
  obtain ⟨B, hB⟩ : ∃ B, 2 ^ c * X + i < 2 ^ B := ⟨_, Nat.lt_two_pow_self⟩
  have hXB : X < 2 ^ B := by
    have : 1 * X ≤ 2 ^ c * X := Nat.mul_le_mul_right _ hp
    omega
  have top : ∀ j i, i + j + 1 = 2 ^ B →
      dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + (2 ^ c - 1)) =
      dot (2 ^ c * X) i + (2 ^ c - 1) := by
    intro j
    induction j with
    | zero =>
      intro i hi
      have : i = 2 ^ B - 1 := by omega
      subst this
      rw [← big_index, dot_neg_one (mul_full_lt hXB), dot_neg_one (by omega)]
    | succ j ih =>
      intro i hi
      have h1 := fill (i + 1) (ih (i + 1) (by omega)) 0 hp
      have e : 2 ^ c * (i + 1) + 0 = 2 ^ c * i + (2 ^ c - 1) + 1 := by
        rw [Nat.mul_add]; omega
      rw [e] at h1
      simp only [Nat.add_zero] at h1
      have s1 := dot_step (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + (2 ^ c - 1))
      have s2 := dot_step (2 ^ c * X) i
      rw [h1] at s1
      by_cases hz : dot (2 ^ c * X) (i + 1) = 0
      · rw [ite_eq_left hz] at s1 s2
        rw [s1, s2]
      · rw [ite_eq_right hz] at s1 s2
        rw [s1, s2]
        have hR := sub_dot (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * i + (2 ^ c - 1))
        rw [s1] at hR
        obtain ⟨Y, hY, _⟩ := ent (i + 1)
        rw [hY] at hz hR ⊢
        have hY0 : Y ≠ 0 := by intro h; rw [h] at hz; exact hz rfl
        have eG : 2 ^ c * Y - 1 = 2 ^ c * (Y - 1) + (2 ^ c - 1) := by
          obtain ⟨Y', rfl⟩ : ∃ Y', Y = Y' + 1 := ⟨Y - 1, by omega⟩
          rw [Nat.mul_add, Nat.add_sub_cancel]; omega
        -- the low bits of the next top entry are all one
        have hmod : dot (2 ^ c * Y - 1) (2 ^ c * X + (2 ^ c - 1)) % 2 ^ c = 2 ^ c - 1 := by
          rw [dot_mod, eG, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), full_dot,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hdiv := Nat.div_add_mod (dot (2 ^ c * Y - 1) (2 ^ c * X + (2 ^ c - 1))) (2 ^ c)
        rw [hmod] at hdiv
        have hT := hR.div c
        have eX : (2 ^ c * X + (2 ^ c - 1)) / 2 ^ c = X := by
          rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        rw [eX] at hT
        generalize dot (2 ^ c * Y - 1) (2 ^ c * X + (2 ^ c - 1)) / 2 ^ c = T at *
        obtain ⟨D, hD⟩ : ∃ D, T + X < 2 ^ D := ⟨_, Nat.lt_two_pow_self⟩
        have f1 := first_cycle (hx.sub hT) (B := D) (by omega)
        have f2 := first_cycle hx (B := D) (by omega)
        have f3 := dot_assoc (2 ^ c * Y - 1) (2 ^ c * X + (2 ^ c - 1)) (2 ^ c * (2 ^ D - 1))
        rw [f2, ← hdiv, f1] at f3
        rw [← hdiv, f3]
  exact fill i (top (2 ^ B - 1 - i) i (by omega)) i' hi

end LaverInverseLimit
