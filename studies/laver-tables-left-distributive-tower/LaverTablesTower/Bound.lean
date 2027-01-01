import LaverTablesTower.Shift

namespace LaverTablesTower

theorem odd_part {r e : Nat} (h : ¬ 2 ^ e ∣ r) : ∃ f q, f < e ∧ r = 2 ^ f * (2 * q + 1) := by
  induction e with
  | zero => exact absurd (Nat.one_dvd r) h
  | succ e ih =>
    by_cases h1 : 2 ^ e ∣ r
    · obtain ⟨t, ht⟩ := h1
      refine ⟨e, t / 2, by omega, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
      · exfalso; apply h
        exact ⟨t / 2, by rw [Nat.pow_succ, Nat.mul_assoc, ht]; congr 1; omega⟩
      · rw [ht]; congr 1; omega
    · obtain ⟨f, q, hf, hq⟩ := ih h1
      exact ⟨f, q, by omega, hq⟩

theorem isOrd_lt {ρ r c : Nat} (h : IsOrd ρ r) (hρ : ρ < 2 ^ c - 1) : r < c := by
  cases c with
  | zero => simp at hρ
  | succ c => have := (Pc.of_not_full c hρ).lp.le h; omega

def AbsorbAt (c : Nat) : Prop := ∀ e X, Pc (2 ^ e) X → 2 ^ e ∣ c → ∀ ρ, ρ < 2 ^ c - 1 →
  Lp (2 ^ c * X + ρ) c

theorem AbsorbAt.hyp {c e X : Nat} (h : AbsorbAt c) (hX : Pc (2 ^ e) X) (hc : 2 ^ e ∣ c) :
    Hyp X c := fun X' hs ρ hρ => h e X' (hX.sub hs) hc ρ hρ

/-- A multiplier moving `2 ^ r` to `2 ^ (r + 2 ^ f)`. -/
theorem multiplier {c f q : Nat} (ih : ∀ c', c' < c → AbsorbAt c')
    (hr : 2 ^ f * (2 * q + 1) < c) :
    ∃ w, dot w (2 ^ (2 ^ f * (2 * q + 1))) = 2 ^ (2 ^ f * (2 * q + 1) + 2 ^ f) ∧
      ¬ 2 ^ (2 ^ f * (2 * q + 1)) ∣ w + 1 := by
  have hk := Nat.two_pow_pos f
  have hc0 : 2 ^ f * (2 * q + 1) = 2 ^ (f + 1) * q + 2 ^ f := by
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  generalize hrr : 2 ^ f * (2 * q + 1) = r at *
  generalize hcc : 2 ^ (f + 1) * q = c0 at *
  generalize hkk : 2 ^ f = k at *
  have hY : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
  have hkp : k < 2 ^ k := Nat.lt_two_pow_self
  have rowY : ∀ j v, v + j = 2 ^ (k + 1) - 1 →
      dot (2 ^ r * (2 ^ (k + 1) - 1)) v = 2 ^ r * v := by
    intro j
    induction j with
    | zero =>
      intro v hv
      have : v = 2 ^ (k + 1) - 1 := by omega
      subst this
      exact ((Pc.of_lt (k + 1) (by omega)).shift r).lp.neg_one
    | succ j ihj =>
      intro v hv
      have h1 := ihj (v + 1) (by omega)
      have hrp := Nat.two_pow_pos r
      have hne : 2 ^ r * (v + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
      rw [dot_step_pos (by omega), h1]
      have e1 : 2 ^ r * (v + 1) - 1 = 2 ^ r * v + (2 ^ r - 1) := by rw [Nat.mul_add]; omega
      have hH : Hyp v r := (ih r hr).hyp (e := f) (by rw [hkk]; exact Pc.of_not_full k (by omega))
        (by rw [hkk]; exact ⟨2 * q + 1, hrr.symm⟩)
      have h2 := shift_formula hH (2 ^ (k + 1) - 1) 0 hrp
      simp only [Nat.add_zero] at h2
      rw [e1, h2]
      exact ((Pc.of_lt (k + 1) (by omega)).shift r).lp.neg_one
  have hH : Hyp (2 ^ k * (2 ^ (k + 1) - 1)) c0 := by
    apply (ih c0 (by omega)).hyp (e := f + 1)
    · refine Pc.mono ((Pc.of_lt (k + 1) (by omega)).shift k) ?_
      rw [Nat.pow_succ, hkk]; omega
    · exact ⟨q, hcc.symm⟩
  have h2 := shift_formula hH (2 ^ k) 0 (Nat.two_pow_pos c0)
  simp only [Nat.add_zero] at h2
  rw [← Nat.mul_assoc, ← Nat.pow_add, ← hc0, rowY (2 ^ (k + 1) - 1 - 2 ^ k) (2 ^ k) (by omega),
    ← Nat.pow_add] at h2
  refine ⟨_, h2, ?_⟩
  have hp0 := Nat.two_pow_pos c0
  have e3 : 2 ^ r * (2 ^ (k + 1) - 1) + (2 ^ c0 - 1) + 1 = 2 ^ r * (2 ^ (k + 1) - 1) + 2 ^ c0 := by
    omega
  rw [e3]
  intro hd
  have := (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 hd
  have := Nat.le_of_dvd hp0 this
  have : 2 ^ c0 < 2 ^ r := (Nat.pow_lt_pow_iff_right (by omega)).2 (by omega)
  omega

/-- Using a multiplier to bound a period. -/
theorem use_multiplier {y w r k h : Nat} (hw : dot w (2 ^ r) = 2 ^ (r + k))
    (hd : ¬ 2 ^ r ∣ w + 1) (hr : IsOrd (y % 2 ^ h) r)
    (hsmall : ∀ a, a < y → (∀ X ρ, a = 2 ^ h * X + ρ → ρ < 2 ^ h → 
      Sub (2 ^ h * X + (ρ + 1)) y ∧ ρ < 2 ^ h - 1) → Lp a h) : Lp y (r + k) := by
  have hp := Nat.two_pow_pos h
  have hm := dot_mod h y (w + 1)
  have hne : dot (y % 2 ^ h) (w + 1) ≠ 0 := by rw [Ne, hr.zero_iff]; exact hd
  have hl := dot_le y (w + 1)
  have hne2 : dot y (w + 1) ≠ 0 := by intro h0; rw [h0, Nat.zero_mod] at hm; exact hne hm.symm
  have hv := hr.zero_iff (2 ^ r) |>.2 (Nat.dvd_refl _)
  have hV := dot_mod h y (2 ^ r)
  rw [hv] at hV
  obtain ⟨V, hV⟩ := Nat.dvd_of_mod_eq_zero hV
  show dot y (2 ^ (r + k)) = 0
  rw [← hw, ← dot_assoc, dot_step_pos hne2, dot_assoc, hV]
  apply Lp.mul
  apply hsmall _ (by omega)
  intro X ρ e hρ
  have e2 : dot y (w + 1) = 2 ^ h * X + (ρ + 1) := by omega
  refine ⟨by rw [← e2]; exact sub_dot _ _, ?_⟩
  rcases Nat.lt_or_ge ρ (2 ^ h - 1) with h1 | h1
  · exact h1
  · exfalso
    have : ρ + 1 = 2 ^ h := by omega
    rw [e2, this, Nat.mul_add_mod, Nat.mod_self] at hm
    exact hne hm.symm

theorem mul_add_div_low {n X ρ : Nat} (h : ρ < 2 ^ n) : (2 ^ n * X + ρ) / 2 ^ n = X := by
  rw [Nat.mul_add_div (Nat.two_pow_pos n), Nat.div_eq_of_lt h, Nat.add_zero]

theorem mul_add_mod_low {n X ρ : Nat} (h : ρ < 2 ^ n) : (2 ^ n * X + ρ) % 2 ^ n = ρ := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem round_up {e c r f q : Nat} (hc : 2 ^ e ∣ c) (hr : r = 2 ^ f * (2 * q + 1)) (hf : f < e)
    (h : r < c) : r + 2 ^ f ≤ c := by
  obtain ⟨s, hs⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt hf)) hc
  have h1 : 2 ^ f * (2 * q + 1) < 2 ^ f * s := by rw [← hr, ← hs]; exact h
  have h2 : 2 * q + 1 < s := Nat.lt_of_mul_lt_mul_left h1
  have h3 : 2 ^ f * (2 * q + 1 + 1) ≤ 2 ^ f * s := Nat.mul_le_mul_left _ h2
  rw [hr, hs]; rw [Nat.mul_succ] at h3; exact h3

theorem round_up_dvd {n c r : Nat} (hc : n ∣ c) (hr : n ∣ r) (h : r < c) : r + n ≤ c := by
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hc hr); omega

/-- **Absorption theorem.** -/
theorem absorb : ∀ c, AbsorbAt c := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
  intro e X hX hc ρ hρ
  generalize hy : 2 ^ c * X + ρ = y
  induction y using Nat.strongRecOn generalizing X ρ with
  | ind y ihy =>
  have hp := Nat.two_pow_pos c
  obtain ⟨r, hr⟩ := isOrd_exists ρ
  have hrc := isOrd_lt hr hρ
  by_cases h1 : 2 ^ e ∣ r
  · have h2 : Lp ρ r := (hr.zero_iff _).2 (Nat.dvd_refl _)
    rw [← hy]
    exact (hX.lp_add (by omega) h2).mono (round_up_dvd hc h1 hrc)
  · obtain ⟨f, q, hf, hq⟩ := odd_part h1
    obtain ⟨w, hw, hd⟩ := multiplier (f := f) (q := q) ih (by omega)
    rw [← hq] at hw hd
    refine Lp.mono ?_ (round_up hc hq hf hrc)
    apply use_multiplier hw hd (h := c)
    · rw [← hy, mul_add_mod_low (by omega)]; exact hr
    · intro a ha hform
      have hdm := Nat.div_add_mod a (2 ^ c)
      have hml := Nat.mod_lt a hp
      obtain ⟨hs, hnf⟩ := hform (a / 2 ^ c) (a % 2 ^ c) hdm.symm hml
      refine ihy a ha (a / 2 ^ c) ?_ (a % 2 ^ c) hnf hdm
      apply hX.sub
      have := hs.div c
      rwa [mul_add_div_low (by omega), ← hy, mul_add_div_low (by omega)] at this

/-- Two-level absorption. -/
theorem absorb_two {e c X E : Nat} (hX : Pc (2 ^ e) X) (hE : E < 2 ^ 2 ^ e - 1) (hc : 2 ^ e ∣ c)
    (ρ : Nat) (hρ : ρ < 2 ^ c - 1) : Lp (2 ^ c * (2 ^ 2 ^ e * X + E) + ρ) c := by
  generalize hy : 2 ^ c * (2 ^ 2 ^ e * X + E) + ρ = y
  induction y using Nat.strongRecOn generalizing X E ρ with
  | ind y ihy =>
  have hp := Nat.two_pow_pos c
  have hn := Nat.two_pow_pos (2 ^ e)
  have he := Nat.two_pow_pos e
  obtain ⟨r, hr⟩ := isOrd_exists ρ
  have hrc := isOrd_lt hr hρ
  -- the exponent of the lower two levels
  have hlow : 2 ^ c * E + ρ < 2 ^ (c + 2 ^ e) := by
    have : 2 ^ c * (E + 1) ≤ 2 ^ c * 2 ^ 2 ^ e := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.pow_add]; rw [Nat.mul_add] at this; omega
  by_cases h1 : 2 ^ e ∣ r
  · -- then the two lower levels together have exponent `< c`
    obtain ⟨n', hn'⟩ : ∃ n', 2 ^ e = n' + 1 := ⟨2 ^ e - 1, by omega⟩
    have hEp : Pc n' E := Pc.of_not_full n' (by rw [← hn']; exact hE)
    have h2 : Lp ρ r := (hr.zero_iff _).2 (Nat.dvd_refl _)
    have h3 := hEp.lp_add (c := c) (by omega) h2
    have h4 := round_up_dvd hc h1 hrc
    obtain ⟨r1, hr1⟩ := isOrd_exists (2 ^ c * E + ρ)
    have hr1c : r1 < c := by have := h3.le hr1; omega
    have ey : y = 2 ^ (c + 2 ^ e) * X + (2 ^ c * E + ρ) := by
      rw [← hy, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]; omega
    by_cases h5 : 2 ^ e ∣ r1
    · have h6 : Lp (2 ^ c * E + ρ) r1 := (hr1.zero_iff _).2 (Nat.dvd_refl _)
      rw [ey]
      exact (hX.lp_add hlow h6).mono (round_up_dvd hc h5 hr1c)
    · obtain ⟨f, q, hf, hq⟩ := odd_part h5
      obtain ⟨w, hw, hd⟩ :=
        multiplier (c := c) (f := f) (q := q) (fun c' _ => absorb c') (by omega)
      rw [← hq] at hw hd
      refine Lp.mono ?_ (round_up hc hq hf hr1c)
      apply use_multiplier hw hd (h := c + 2 ^ e)
      · rw [ey, mul_add_mod_low hlow]; exact hr1
      · intro a ha hform
        have hdm := Nat.div_add_mod a (2 ^ (c + 2 ^ e))
        have hml := Nat.mod_lt a (Nat.two_pow_pos (c + 2 ^ e))
        obtain ⟨hs, hnf⟩ := hform _ _ hdm.symm hml
        rw [← hdm]
        refine absorb (c + 2 ^ e) e _ (hX.sub ?_) (Nat.dvd_add hc (Nat.dvd_refl _)) _ hnf
        have := hs.div (c + 2 ^ e)
        rwa [mul_add_div_low (by omega), ey, mul_add_div_low hlow] at this
  · obtain ⟨f, q, hf, hq⟩ := odd_part h1
    obtain ⟨w, hw, hd⟩ :=
        multiplier (c := c) (f := f) (q := q) (fun c' _ => absorb c') (by omega)
    rw [← hq] at hw hd
    refine Lp.mono ?_ (round_up hc hq hf hrc)
    apply use_multiplier hw hd (h := c)
    · rw [← hy, mul_add_mod_low (by omega)]; exact hr
    · intro a ha hform
      have hdm := Nat.div_add_mod a (2 ^ c)
      have hml := Nat.mod_lt a hp
      obtain ⟨hs, hnf⟩ := hform (a / 2 ^ c) (a % 2 ^ c) hdm.symm hml
      have hs1 := hs.div c
      rw [mul_add_div_low (by omega), ← hy, mul_add_div_low (by omega)] at hs1
      have hs2 := hs1.div (2 ^ e)
      rw [mul_add_div_low (by omega)] at hs2
      have hdm2 := Nat.div_add_mod (a / 2 ^ c) (2 ^ 2 ^ e)
      have hle := hs1.mod_le (2 ^ e)
      rw [mul_add_mod_low (by omega)] at hle
      refine ihy a ha (X := a / 2 ^ c / 2 ^ 2 ^ e) (E := a / 2 ^ c % 2 ^ 2 ^ e)
        (hX.sub hs2) (by omega) (a % 2 ^ c) hnf ?_
      rw [hdm2]; exact hdm

/-- The same mask without low bits. -/
theorem absorb_shift {e c X E : Nat} (hX : Pc (2 ^ e) X) (hE : E < 2 ^ 2 ^ e - 1) (hc : 2 ^ e ∣ c) :
    Lp (2 ^ c * (2 ^ 2 ^ e * X + E)) (2 ^ e) := by
  have hp := Nat.two_pow_pos c
  have he := Nat.two_pow_pos e
  have hlow : 2 ^ c * E < 2 ^ (c + 2 ^ e) := by
    rw [Nat.pow_add]; exact (Nat.mul_lt_mul_left hp).2 (by omega)
  have ey : 2 ^ c * (2 ^ 2 ^ e * X + E) = 2 ^ (c + 2 ^ e) * X + 2 ^ c * E := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add]
  obtain ⟨n', hn'⟩ : ∃ n', 2 ^ e = n' + 1 := ⟨2 ^ e - 1, by omega⟩
  have hEp : Pc n' E := Pc.of_not_full n' (by rw [← hn']; exact hE)
  obtain ⟨r, hr⟩ := isOrd_exists (2 ^ c * E)
  have hrn : r < 2 ^ e := by have := (hEp.shift c).lp.le hr; omega
  by_cases h1 : 2 ^ e ∣ r
  · have : r = 0 := by
      rcases Nat.eq_zero_or_pos r with h | h
      · exact h
      · have := Nat.le_of_dvd h h1; omega
    subst this
    have h2 : Lp (2 ^ c * E) 0 := (hr.zero_iff _).2 (Nat.dvd_refl _)
    rw [ey]
    exact (hX.lp_add hlow h2).mono (by omega)
  · obtain ⟨f, q, hf, hq⟩ := odd_part h1
    obtain ⟨w, hw, hd⟩ :=
        multiplier (c := r + 1) (f := f) (q := q) (fun c' _ => absorb c') (by omega)
    rw [← hq] at hw hd
    refine Lp.mono ?_ (round_up (Nat.dvd_refl (2 ^ e)) hq hf hrn)
    apply use_multiplier hw hd (h := c + 2 ^ e)
    · rw [ey, mul_add_mod_low hlow]; exact hr
    · intro a ha hform
      have hdm := Nat.div_add_mod a (2 ^ (c + 2 ^ e))
      have hml := Nat.mod_lt a (Nat.two_pow_pos (c + 2 ^ e))
      obtain ⟨hs, hnf⟩ := hform _ _ hdm.symm hml
      rw [← hdm]
      refine absorb (c + 2 ^ e) e _ (hX.sub ?_) (Nat.dvd_add hc (Nat.dvd_refl _)) _ hnf
      have := hs.div (c + 2 ^ e)
      rwa [mul_add_div_low (by omega), ey, mul_add_div_low hlow] at this

end LaverTablesTower
