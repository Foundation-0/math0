import LaverTablesTower.Mask

/-!
# Idempotent masks
-/
namespace LaverTablesTower

theorem pow_sub_inj {a b : Nat} (h : 2 ^ a - 1 = 2 ^ b - 1) : a = b := by
  have h1 := Nat.two_pow_pos a; have h2 := Nat.two_pow_pos b
  exact (Nat.pow_right_inj (by omega)).1 (show 2 ^ a = 2 ^ b by omega)

/-- Idempotent masks are exactly the initial segments. -/
theorem idem_mask : ∀ m {z}, z < 2 ^ m → dot z z = z → ∃ k, k ≤ m ∧ z = 2 ^ k - 1 := by
  intro m
  induction m with
  | zero => intro z hz _; exact ⟨0, Nat.le_refl _, by simp at hz; simp [hz]⟩
  | succ m ih =>
    intro z hz hi
    by_cases hc : z < 2 ^ m
    · obtain ⟨k, hk, h⟩ := ih hc hi; exact ⟨k, by omega, h⟩
    · have hp := Nat.two_pow_pos m
      have hz' := hz
      rw [Nat.pow_succ] at hz
      obtain ⟨y, rfl⟩ : ∃ y, z = 2 ^ m + y := ⟨z - 2 ^ m, by omega⟩
      have hy : y < 2 ^ m := by omega
      have h1 := dot_mod_top hy (2 ^ m + y)
      rw [hi, Nat.add_mod_left, Nat.mod_eq_of_lt hy,
        dot_congr (w' := y) hy (by rw [Nat.add_mod_left])] at h1
      obtain ⟨k, hk, h⟩ := ih hy h1.symm
      by_cases hkm : k = m
      · refine ⟨m + 1, Nat.le_refl _, ?_⟩; rw [h, hkm, Nat.pow_succ]; omega
      · exfalso
        have hkp := Nat.two_pow_pos k
        obtain ⟨o, ho⟩ := isOrd_exists (2 ^ m + y)
        have h2 := index_of_top ho hi
        have h3 := (ho.zero_iff _).2 h2
        -- the shift formula evaluates this entry
        have hH : Hyp (2 ^ (m - k)) k := by
          apply (absorb k).hyp (e := 0) _ (Nat.one_dvd _)
          exact .top (y := 0) (.zero 0) (Nat.two_pow_pos _)
        have h4 := shift_formula hH (2 ^ (m - k) + 1) 0 hkp
        have h5 : 2 ^ k * 2 ^ (m - k) = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.mul_add, h5, Nat.mul_one, Nat.add_zero, Nat.add_zero, ← h] at h4
        have h6 : 2 ^ m + y + 1 = 2 ^ m + 2 ^ k := by omega
        rw [h6, h4] at h3
        obtain ⟨o', ho'⟩ := isOrd_exists (2 ^ m)
        have h7 := (ho'.zero_iff _).1 h3
        have h8 : o' = 0 := by
          rcases o' with _ | o'
          · rfl
          · exfalso
            have h9 : 2 ∣ 2 ^ (m - k) := by
              obtain ⟨d, hd⟩ : ∃ d, m - k = d + 1 := ⟨m - k - 1, by omega⟩
              rw [hd, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
            have h10 := Nat.dvd_trans (show 2 ∣ 2 ^ (o' + 1) from ⟨2 ^ o', by
              rw [Nat.pow_succ, Nat.mul_comm]⟩) h7
            have := (Nat.dvd_add_right h9).1 h10
            omega
        subst h8
        have h11 := (ho'.zero_iff (2 ^ (m + 1) - 1)).2 (Nat.one_dvd _)
        rw [dot_neg_one (by rw [Nat.pow_succ]; omega)] at h11
        omega

end LaverTablesTower
