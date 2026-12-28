import LaverInverseLimit.Table

/-!
# Period bounds

The key bound `absorb`: if `N` is a power of two dividing `c`, `X` has at most `N` ones and
`ρ < 2 ^ c - 1`, then the period of `2 ^ c * X + ρ` divides `2 ^ c`.
-/
namespace LaverInverseLimit

/-- Inclusion of binary masks. -/
def Sub (a b : Nat) : Prop := ∀ i, a.testBit i = true → b.testBit i = true

/-- `Pc n y`: the mask `y` has at most `n` ones. -/
inductive Pc : Nat → Nat → Prop
  | zero (n : Nat) : Pc n 0
  | top {n y M : Nat} : Pc n y → y < 2 ^ M → Pc (n + 1) (2 ^ M + y)

/-- The period of `y` divides `2 ^ n`. -/
def Lp (y n : Nat) : Prop := dot y (2 ^ n) = 0

theorem bit_iff (z i : Nat) : z.testBit i = true ↔ 2 ^ i ≤ z % 2 ^ (i + 1) := by
  have hp := Nat.two_pow_pos i
  have h1 : z % (2 ^ i * 2) / 2 ^ i = z / 2 ^ i % 2 := Nat.mod_mul_right_div_self ..
  have h2 := Nat.mod_lt z (Nat.two_pow_pos (i + 1))
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← h1, ← Nat.pow_succ]
  generalize z % 2 ^ (i + 1) = r at *
  rw [Nat.pow_succ] at h2
  constructor
  · intro h
    rcases Nat.lt_or_ge r (2 ^ i) with h3 | h3
    · rw [Nat.div_eq_of_lt h3] at h; omega
    · exact h3
  · intro h
    apply Nat.div_eq_of_lt_le <;> omega

theorem sub_dot (z w : Nat) : Sub (dot z w) z := by
  intro i h
  rw [bit_iff] at *
  rw [dot_mod] at h
  exact Nat.le_trans h (dot_le _ _)

theorem Sub.div {a b : Nat} (h : Sub a b) (c : Nat) : Sub (a / 2 ^ c) (b / 2 ^ c) := by
  intro i hi
  rw [Nat.testBit_div_two_pow] at *
  exact h _ hi

theorem Sub.mod {a b : Nat} (h : Sub a b) (c : Nat) : Sub (a % 2 ^ c) (b % 2 ^ c) := by
  intro i hi
  rw [Nat.testBit_mod_two_pow] at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨hi.1, h i hi.2⟩

theorem Sub.le {a b : Nat} (h : Sub a b) : a ≤ b := by
  have key : ∀ n, ∀ a b, a < 2 ^ n → b < 2 ^ n → Sub a b → a ≤ b := by
    intro n
    induction n with
    | zero => intro a b ha _ _; simp at ha; omega
    | succ n ih =>
      intro a b ha hb h
      have hp := Nat.two_pow_pos n
      have h1 := ih _ _ (Nat.mod_lt a hp) (Nat.mod_lt b hp) (h.mod n)
      have h2 := h n
      rw [bit_iff, bit_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
      rw [Nat.pow_succ] at ha hb
      by_cases h3 : 2 ^ n ≤ a
      · have h4 := h2 h3
        rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · by_cases h4 : 2 ^ n ≤ b
        · omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
  obtain ⟨n, hn⟩ : ∃ n, a + b < 2 ^ n := ⟨_, Nat.lt_two_pow_self⟩
  exact key n a b (by omega) (by omega) h

theorem Sub.mod_le {a b : Nat} (h : Sub a b) (c : Nat) : a % 2 ^ c ≤ b % 2 ^ c := (h.mod c).le

theorem Sub.trans {a b c : Nat} (h : Sub a b) (h' : Sub b c) : Sub a c := fun i hi => h' i (h i hi)

theorem Pc.mono {n y : Nat} (h : Pc n y) : ∀ {k}, n ≤ k → Pc k y := by
  induction h with
  | zero n => intro k _; exact .zero k
  | top h hy ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .top (ih (by omega)) hy

theorem Pc.sub {n y : Nat} (h : Pc n y) : ∀ {y'}, Sub y' y → Pc n y' := by
  induction h with
  | zero n =>
    intro y' h
    have : y' = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      cases hi : y'.testBit i with
      | false => simp
      | true => have := h i hi; simp at this
    rw [this]; exact .zero n
  | @top n y M h hy ih =>
    intro y' hs
    have hp := Nat.two_pow_pos M
    have hM : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [Nat.pow_succ]; omega
    have hlt : y' < 2 ^ (M + 1) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      cases h1 : y'.testBit i with
      | false => rfl
      | true =>
        have h2 := hs i h1
        have : 2 ^ (M + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
        rw [Nat.testBit_lt_two_pow (by omega)] at h2
        exact absurd h2 (by simp)
    have hsub : Sub (y' % 2 ^ M) y := by
      intro i hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have h2 := hs i hi.2
      have h3 : (2 ^ M + y) % 2 ^ M = y := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hy]
      rw [← h3, Nat.testBit_mod_two_pow]
      simp [hi.1, h2]
    have hr := ih hsub
    by_cases hc : y' < 2 ^ M
    · rw [Nat.mod_eq_of_lt hc] at hr; exact hr.mono (by omega)
    · have : y' % 2 ^ M = y' - 2 ^ M := by
        rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [this] at hr
      have h4 : y' = 2 ^ M + (y' - 2 ^ M) := by omega
      rw [h4]; exact .top hr (by omega)

theorem Pc.of_lt : ∀ c {y}, y < 2 ^ c → Pc c y := by
  intro c
  induction c with
  | zero => intro y h; have : y = 0 := by simpa using h
            subst this; exact .zero 0
  | succ c ih =>
    intro y h
    by_cases hc : y < 2 ^ c
    · exact (ih hc).mono (by omega)
    · rw [Nat.pow_succ] at h
      have h4 : y = 2 ^ c + (y - 2 ^ c) := by omega
      rw [h4]; exact .top (ih (by omega)) (by omega)

theorem Pc.of_not_full : ∀ c {y}, y < 2 ^ (c + 1) - 1 → Pc c y := by
  intro c
  induction c with
  | zero => intro y h; have : y = 0 := by simp at h; exact h
            subst this; exact .zero 0
  | succ c ih =>
    intro y h
    by_cases hc : y < 2 ^ (c + 1)
    · exact Pc.of_lt _ hc
    · rw [Nat.pow_succ] at h
      have h4 : y = 2 ^ (c + 1) + (y - 2 ^ (c + 1)) := by omega
      rw [h4]; exact .top (ih (by omega)) (by omega)

theorem Pc.shift {n y : Nat} (h : Pc n y) (r : Nat) : Pc n (2 ^ r * y) := by
  induction h with
  | zero n => exact .zero n
  | top h hy ih =>
    rw [Nat.mul_add, ← Nat.pow_add]
    refine .top ih ?_
    rw [Nat.pow_add]
    exact (Nat.mul_lt_mul_left (Nat.two_pow_pos r)).2 hy

/-! ### Periods -/

theorem Lp.le {y n o : Nat} (h : Lp y n) (ho : IsOrd y o) : o ≤ n := by
  have := (ho.zero_iff _).1 h
  exact (Nat.pow_dvd_pow_iff_le_right (by omega)).1 this

theorem Lp.congr {y n w w' : Nat} (h : Lp y n) (e : w % 2 ^ n = w' % 2 ^ n) :
    dot y w = dot y w' := by
  obtain ⟨o, ho⟩ := isOrd_exists y
  have h2 := Nat.pow_dvd_pow 2 (h.le ho)
  apply ho.congr
  rw [← Nat.mod_mod_of_dvd w h2, ← Nat.mod_mod_of_dvd w' h2, e]

theorem Lp.mul {y n : Nat} (h : Lp y n) (t : Nat) : dot y (2 ^ n * t) = 0 := by
  rw [h.congr (w' := 0) (by rw [Nat.mul_mod_right, Nat.zero_mod]), dot_zero]

theorem Lp.mono {y n k : Nat} (h : Lp y n) (hk : n ≤ k) : Lp y k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = n + d := ⟨k - n, by omega⟩
  show dot y (2 ^ (n + d)) = 0
  rw [Nat.pow_add]; exact h.mul _

theorem Lp.neg_one {y n : Nat} (h : Lp y n) : dot y (2 ^ n - 1) = y := by
  have h1 : y < 2 ^ (n + y) :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 := dot_neg_one h1
  have hp := Nat.two_pow_pos n
  have hq := Nat.two_pow_pos y
  have h3 : 2 ^ (n + y) - 1 = (2 ^ n - 1) + 2 ^ n * (2 ^ y - 1) := by
    rw [Nat.pow_add, Nat.mul_sub, Nat.mul_one]
    have : 2 ^ n * 1 ≤ 2 ^ n * 2 ^ y := Nat.mul_le_mul_left _ hq
    omega
  rw [h3] at h2
  rw [← h.congr (w := (2 ^ n - 1) + 2 ^ n * (2 ^ y - 1)) (by rw [Nat.add_mul_mod_self_left])]
  exact h2

theorem dot_down {z a b : Nat} (i : Nat) (h : dot z (a + i) = dot z (b + i)) :
    dot z a = dot z b := by
  induction i with
  | zero => exact h
  | succ i ih =>
    apply ih
    rw [dot_step z (a + i), dot_step z (b + i)]
    have : dot z (a + i + 1) = dot z (b + i + 1) := h
    rw [this]

/-- Adding a top bit at most doubles the period. -/
theorem Lp.top {n y M : Nat} (h : Lp y n) (hy : y < 2 ^ M) : Lp (2 ^ M + y) (n + 1) := by
  have hv : ∀ t, dot (2 ^ M + y) (2 ^ n * t) = 0 ∨ dot (2 ^ M + y) (2 ^ n * t) = 2 ^ M := by
    intro t
    have h1 := dot_mod_top hy (2 ^ n * t)
    rw [h.mul] at h1
    have h2 := dot_le (2 ^ M + y) (2 ^ n * t)
    obtain ⟨s, hs⟩ := Nat.dvd_of_mod_eq_zero h1
    rcases s with _ | _ | s
    · left; rw [hs, Nat.mul_zero]
    · right; rw [hs, Nat.zero_add, Nat.mul_one]
    · exfalso
      have : 2 ^ M * (s + 1 + 1) = 2 ^ M * s + 2 ^ M + 2 ^ M := by
        rw [Nat.mul_succ, Nat.mul_succ]
      omega
  rcases hv 1 with h1 | h1
  · rw [Nat.mul_one] at h1; exact Lp.mono (n := n) h1 (by omega)
  · rcases hv 2 with h2 | h2
    · show dot _ _ = 0
      rw [Nat.pow_succ]; exact h2
    · exfalso
      have h3 : dot (2 ^ M + y) (0 + 2 ^ n) = dot (2 ^ M + y) (2 ^ n + 2 ^ n) := by
        rw [Nat.zero_add]
        rw [Nat.mul_one] at h1; rw [h1, ← Nat.mul_two, h2]
      have h4 := dot_down _ h3
      rw [dot_zero] at h4
      rw [Nat.mul_one] at h1
      have := Nat.two_pow_pos M
      omega

theorem Lp.zero (n : Nat) : Lp 0 n := zero_dot _

theorem Pc.lp {n y : Nat} (h : Pc n y) : Lp y n := by
  induction h with
  | zero n => exact Lp.zero n
  | top _ hy ih => exact ih.top hy

theorem Pc.lp_add {n X : Nat} (h : Pc n X) {ρ c r : Nat} (hρ : ρ < 2 ^ c) (hr : Lp ρ r) :
    Lp (2 ^ c * X + ρ) (r + n) := by
  induction h with
  | zero n => rw [Nat.mul_zero, Nat.zero_add]; exact hr.mono (by omega)
  | @top n y M h hy ih =>
    have e : 2 ^ c * (2 ^ M + y) + ρ = 2 ^ (c + M) + (2 ^ c * y + ρ) := by
      rw [Nat.mul_add, Nat.pow_add]; omega
    rw [e]
    apply Lp.top ih
    have : 2 ^ c * (y + 1) ≤ 2 ^ c * 2 ^ M := Nat.mul_le_mul_left _ hy
    rw [Nat.mul_add] at this
    rw [Nat.pow_add]; omega

end LaverInverseLimit
