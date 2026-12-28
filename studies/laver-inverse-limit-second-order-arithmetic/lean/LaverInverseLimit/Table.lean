import LaverInverseLimit.Row

/-!
# The composition product on masks, and the finite Laver tables

`dot z w` is composition in complement form.  It does not depend on the width.
Its associativity gives left distributivity of every finite Laver table.
-/
namespace LaverInverseLimit

/-- Composition in complement form. -/
def dot (z w : Nat) : Nat := row (2 ^ z) z (2 ^ z - 1 - w % 2 ^ z)

/-- `2 ^ o` is the exact period of `dot z`. -/
def IsOrd (z o : Nat) : Prop := Ord (2 ^ z) z o

theorem row_wide {m z : Nat} (hz : z < 2 ^ m) (d j : Nat) :
    row (2 ^ (m + d)) z j = row (2 ^ m) z j := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have : 2 ^ m ≤ 2 ^ (m + d) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← Nat.add_assoc, row_widen (good_all _) z (by omega), ih]

theorem row_same {m z : Nat} (hz : z < 2 ^ m) (j : Nat) :
    row (2 ^ m) z j = row (2 ^ z) z j := by
  rw [← row_wide hz z j, Nat.add_comm, row_wide Nat.lt_two_pow_self]

theorem isOrd_exists (z : Nat) : ∃ o, IsOrd z o := by
  obtain ⟨o, _, h⟩ := good_all z z Nat.lt_two_pow_self
  exact ⟨o, h⟩

theorem isOrd_le {z o m : Nat} (h : IsOrd z o) (hz : z < 2 ^ m) : o ≤ m := by
  obtain ⟨o', ho', h'⟩ := good_all m z hz
  have hp := Nat.two_pow_pos o'
  have h1 := (h' (2 ^ o' - 1)).2 ⟨1, by omega⟩
  rw [row_same hz] at h1
  have h2 := Nat.le_of_dvd (by omega) ((h _).1 h1)
  have h3 : 2 ^ o ≤ 2 ^ o' := by omega
  exact Nat.le_trans ((Nat.pow_le_pow_iff_right (by omega)).1 h3) ho'

theorem row_congr {M z o : Nat} (h : Ord M z o) {j k w : Nat}
    (hj : 2 ^ o ∣ j + w + 1) (hk : 2 ^ o ∣ k + w + 1) : row M z j = row M z k := by
  rcases Nat.le_total j k with hle | hle
  · have hd := Nat.dvd_sub hk hj
    obtain ⟨t, ht⟩ := hd
    have : k = j + 2 ^ o * t := by omega
    rw [this, h.period]
  · have hd := Nat.dvd_sub hj hk
    obtain ⟨t, ht⟩ := hd
    have : j = k + 2 ^ o * t := by omega
    rw [this, h.period]

theorem dvd_index (m w : Nat) : 2 ^ m ∣ (2 ^ m - 1 - w % 2 ^ m) + w + 1 := by
  have hp := Nat.two_pow_pos m
  have h1 := Nat.mod_lt w hp
  have h2 := Nat.div_add_mod w (2 ^ m)
  exact ⟨w / 2 ^ m + 1, by rw [Nat.mul_add]; omega⟩

theorem row_eq_dot {m z j w : Nat} (hz : z < 2 ^ m) (h : 2 ^ m ∣ j + w + 1) :
    row (2 ^ m) z j = dot z w := by
  obtain ⟨o, ho⟩ := isOrd_exists z
  rw [row_same hz]
  have h1 := isOrd_le ho hz
  have h2 := isOrd_le ho Nat.lt_two_pow_self
  exact row_congr ho (Nat.dvd_trans (Nat.pow_dvd_pow 2 h1) h)
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 h2) (dvd_index z w))

theorem IsOrd.zero_iff {z o : Nat} (h : IsOrd z o) (w : Nat) : dot z w = 0 ↔ 2 ^ o ∣ w := by
  unfold dot
  rw [h]
  have h2 := Nat.pow_dvd_pow 2 (isOrd_le h Nat.lt_two_pow_self)
  have h1 := Nat.dvd_trans h2 (dvd_index z w)
  rw [Nat.add_right_comm] at h1
  constructor
  · intro h3; exact (Nat.dvd_add_right h3).1 h1
  · intro h3; exact (Nat.dvd_add_left h3).1 h1

theorem IsOrd.congr {z o : Nat} (h : IsOrd z o) {w w' : Nat} (e : w % 2 ^ o = w' % 2 ^ o) :
    dot z w = dot z w' := by
  have h2 := Nat.pow_dvd_pow 2 (isOrd_le h Nat.lt_two_pow_self)
  have h1 := Nat.dvd_trans h2 (dvd_index z w)
  have h3 := Nat.dvd_trans h2 (dvd_index z w')
  apply row_congr h h1
  have a := Nat.div_add_mod w (2 ^ o)
  have b := Nat.div_add_mod w' (2 ^ o)
  have c : 2 ^ o ∣ (2 ^ z - 1 - w' % 2 ^ z) + w' % 2 ^ o + 1 := by
    have : (2 ^ z - 1 - w' % 2 ^ z) + w' + 1 =
      ((2 ^ z - 1 - w' % 2 ^ z) + w' % 2 ^ o + 1) + 2 ^ o * (w' / 2 ^ o) := by omega
    rw [this] at h3
    exact (Nat.dvd_add_left (Nat.dvd_mul_right _ _)).1 h3
  have : (2 ^ z - 1 - w' % 2 ^ z) + w + 1 =
      ((2 ^ z - 1 - w' % 2 ^ z) + w' % 2 ^ o + 1) + 2 ^ o * (w / 2 ^ o) := by omega
  rw [this]
  exact Nat.dvd_add c (Nat.dvd_mul_right _ _)

theorem IsOrd.unique {z o o' : Nat} (h : IsOrd z o) (h' : IsOrd z o') : o = o' := by
  have h1 := (h'.zero_iff (2 ^ o)).1 ((h.zero_iff _).2 (Nat.dvd_refl _))
  have h2 := (h.zero_iff (2 ^ o')).1 ((h'.zero_iff _).2 (Nat.dvd_refl _))
  have h3 := Nat.dvd_antisymm h1 h2
  exact ((Nat.pow_right_inj (by omega)).1 h3).symm

theorem dot_le (z w : Nat) : dot z w ≤ z := row_le _ _ _

theorem dot_zero (z : Nat) : dot z 0 = 0 := by
  obtain ⟨o, h⟩ := isOrd_exists z
  exact (h.zero_iff 0).2 (Nat.dvd_zero _)

theorem zero_dot (w : Nat) : dot 0 w = 0 := Nat.le_zero.1 (dot_le 0 w)

theorem dot_congr {m z w w' : Nat} (hz : z < 2 ^ m) (e : w % 2 ^ m = w' % 2 ^ m) :
    dot z w = dot z w' := by
  obtain ⟨o, h⟩ := isOrd_exists z
  apply h.congr
  have h2 := Nat.pow_dvd_pow 2 (isOrd_le h hz)
  rw [← Nat.mod_mod_of_dvd w h2, ← Nat.mod_mod_of_dvd w' h2, e]

theorem dot_neg_one {m z : Nat} (hz : z < 2 ^ m) : dot z (2 ^ m - 1) = z := by
  have hp := Nat.two_pow_pos m
  rw [← row_eq_dot hz (j := 0) ⟨1, by omega⟩, row_zero]

/-- The defining recursion. -/
theorem dot_step (z w : Nat) :
    dot z w = if dot z (w + 1) = 0 then z else dot (dot z (w + 1) - 1) z := by
  obtain ⟨m, h1⟩ : ∃ m, z + w + 1 < 2 ^ m := ⟨_, Nat.lt_two_pow_self⟩
  have e1 : row (2 ^ m) z (2 ^ m - 1 - (w + 1)) = dot z (w + 1) :=
    row_eq_dot (by omega) ⟨1, by omega⟩
  have e2 : row (2 ^ m) z (2 ^ m - 1 - (w + 1) + 1) = dot z w :=
    row_eq_dot (by omega) ⟨1, by omega⟩
  rw [← e2, row_succ, e1]
  split
  · rfl
  · have := dot_le z (w + 1)
    exact row_eq_dot (by omega) ⟨1, by omega⟩

theorem dot_step_pos {z w : Nat} (h : dot z (w + 1) ≠ 0) :
    dot z w = dot (dot z (w + 1) - 1) z := by
  rw [dot_step, ite_eq_right h]

theorem dot_assoc : ∀ z w u, dot (dot z w) u = dot z (dot w u) := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ihz =>
  intro w
  induction w using Nat.strongRecOn with
  | ind w ihw =>
  intro u
  obtain ⟨B, hB⟩ : ∃ B, z + w + u < 2 ^ B := ⟨_, Nat.lt_two_pow_self⟩
  have key : ∀ j u, u + j + 1 = 2 ^ B → dot (dot z w) u = dot z (dot w u) := by
    intro j
    induction j with
    | zero =>
      intro u hu
      have : u = 2 ^ B - 1 := by omega
      have := dot_le z w
      subst u
      rw [dot_neg_one (by omega), dot_neg_one (by omega)]
    | succ j ihj =>
      intro u hu
      have ih := ihj (u + 1) (by omega)
      rw [dot_step (dot z w) u, dot_step w u, ih]
      by_cases hv : dot w (u + 1) = 0
      · rw [hv, dot_zero]; simp
      · rw [ite_eq_right hv]
        have hvl := dot_le w (u + 1)
        generalize dot w (u + 1) = v at *
        rw [← ihw (v - 1) (by omega) w]
        obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
        rw [Nat.add_sub_cancel, dot_step z v]
        split
        · rfl
        · have := dot_le z (v + 1)
          rw [ihz _ (by omega)]
  exact key (2 ^ B - 1 - u) u (by omega)

theorem dot_mod_top {m z0 : Nat} (hz : z0 < 2 ^ m) (w : Nat) :
    dot (2 ^ m + z0) w % 2 ^ m = dot z0 w := by
  have hM : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
  have h := dvd_index (m + 1) w
  rw [← row_eq_dot (m := m + 1) (by omega) h, row_reduce (good_all m) z0 hz]
  exact row_eq_dot hz (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h)

/-- Reduction modulo powers of two is a homomorphism in the left argument. -/
theorem dot_mod (m z w : Nat) : dot z w % 2 ^ m = dot (z % 2 ^ m) w := by
  have key : ∀ d z, z < 2 ^ (m + d) → dot z w % 2 ^ m = dot (z % 2 ^ m) w := by
    intro d
    induction d with
    | zero =>
      intro z hz
      have := dot_le z w
      rw [Nat.add_zero] at hz
      rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt (by omega)]
    | succ d ih =>
      intro z hz
      by_cases h : z < 2 ^ (m + d)
      · exact ih z h
      · have hM : 2 ^ (m + (d + 1)) = 2 ^ (m + d) + 2 ^ (m + d) := by
          rw [← Nat.add_assoc, Nat.pow_succ]; omega
        obtain ⟨z0, rfl⟩ : ∃ z0, z = 2 ^ (m + d) + z0 := ⟨z - 2 ^ (m + d), by omega⟩
        have hz0 : z0 < 2 ^ (m + d) := by omega
        have hd : 2 ^ m ∣ 2 ^ (m + d) := Nat.pow_dvd_pow 2 (by omega)
        rw [← Nat.mod_mod_of_dvd (dot _ w) hd, dot_mod_top hz0, ih z0 hz0]
        obtain ⟨t, ht⟩ := hd
        rw [ht, Nat.mul_add_mod]
  apply key z z
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))

theorem full_dot (m w : Nat) : dot (2 ^ m - 1) w = w % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have hl := Nat.mod_lt w hp
  rw [← row_eq_dot (m := m) (by omega) (dvd_index m w), row_full _ _ (by omega)]
  omega

/-! ### The finite tables -/

/-- The `m`-th Laver table on `{0, …, 2 ^ m - 1}`, with `0` standing for `2 ^ m`. -/
def laverMul (m a b : Nat) : Nat :=
  (2 ^ m - row (2 ^ m) (2 ^ m - 1 - a % 2 ^ m) ((b + (2 ^ m - 1)) % 2 ^ m)) % 2 ^ m

theorem laverMul_eq (m a b : Nat) :
    laverMul m a b = (2 ^ m - dot (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - b % 2 ^ m)) % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  unfold laverMul
  rw [row_eq_dot (by omega)]
  have hb := Nat.mod_lt b hp
  by_cases h : b % 2 ^ m = 0
  · have : (b + (2 ^ m - 1)) % 2 ^ m = 2 ^ m - 1 := by
      rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]; exact Nat.mod_eq_of_lt (by omega)
    rw [this, h]; exact ⟨2, by omega⟩
  · have : (b + (2 ^ m - 1)) % 2 ^ m = b % 2 ^ m - 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 2 ^ m - 1) (by omega)]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [this]; exact ⟨1, by omega⟩

theorem laverMul_lt (m a b : Nat) : laverMul m a b < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)

theorem laverMul_one (m a : Nat) : laverMul m a 1 = (a + 1) % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have ha := Nat.mod_lt a hp
  have e : (1 + (2 ^ m - 1)) % 2 ^ m = 0 := by
    have : 1 + (2 ^ m - 1) = 2 ^ m := by omega
    rw [this, Nat.mod_self]
  unfold laverMul
  rw [e, row_zero, Nat.add_mod a 1]
  have : 2 ^ m - (2 ^ m - 1 - a % 2 ^ m) = a % 2 ^ m + 1 := by omega
  rw [this, Nat.add_mod (a % 2 ^ m) 1, Nat.mod_mod]

theorem laverMul_zero_left (m b : Nat) : laverMul m 0 b = b % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have hb := Nat.mod_lt b hp
  rw [laverMul_eq, Nat.zero_mod, Nat.sub_zero, full_dot]
  by_cases h : b % 2 ^ m = 0
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (a := 2 ^ m - b % 2 ^ m) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem laverMul_zero_right (m a : Nat) : laverMul m a 0 = 0 := by
  have hp := Nat.two_pow_pos m
  have : dot (2 ^ m - 1 - a % 2 ^ m) (2 ^ m) = dot (2 ^ m - 1 - a % 2 ^ m) 0 :=
    dot_congr (m := m) (by omega) (by rw [Nat.mod_self, Nat.zero_mod])
  rw [laverMul_eq, Nat.zero_mod, Nat.sub_zero, this, dot_zero, Nat.sub_zero, Nat.mod_self]

/-- Left distributivity of every finite Laver table. -/
theorem laverMul_leftDistrib (m a b c : Nat) :
    laverMul m a (laverMul m b c) = laverMul m (laverMul m a b) (laverMul m a c) := by
  have hp := Nat.two_pow_pos m
  have ha := Nat.mod_lt a hp
  have hb := Nat.mod_lt b hp
  -- negation of a product
  have neg : ∀ x y, (2 ^ m - laverMul m x y % 2 ^ m) % 2 ^ m =
      dot (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m) % 2 ^ m := by
    intro x y
    have hl := dot_le (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m)
    rw [laverMul_eq]
    generalize dot (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m) = d at *
    rw [Nat.mod_mod]
    by_cases h : d = 0
    · rw [h, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
    · rw [Nat.mod_eq_of_lt (a := 2 ^ m - d) (by omega)]
      congr 1; omega
  rw [laverMul_eq m a, laverMul_eq m (laverMul m a b)]
  congr 2
  rw [dot_congr (m := m) (by omega) (neg b c)]
  have hl2 := Nat.mod_lt (laverMul m a b) hp
  rw [dot_congr (m := m) (by omega) (neg a c)]
  rw [← dot_assoc]
  have hstep := dot_step (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - 1 - b % 2 ^ m)
  have e : 2 ^ m - 1 - b % 2 ^ m + 1 = 2 ^ m - b % 2 ^ m := by omega
  rw [e] at hstep
  have hD := laverMul_eq m a b
  have hl := dot_le (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - b % 2 ^ m)
  rw [hstep]
  by_cases h : dot (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - b % 2 ^ m) = 0
  · rw [ite_eq_left h]
    rw [h, Nat.sub_zero, Nat.mod_self] at hD
    have hk := dot_le (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - c % 2 ^ m)
    rw [hD, Nat.zero_mod, Nat.sub_zero, full_dot]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [ite_eq_right h, dot_assoc]
    rw [Nat.mod_eq_of_lt (by omega)] at hD
    congr 1
    have hL : laverMul m a b % 2 ^ m =
        2 ^ m - dot (2 ^ m - 1 - a % 2 ^ m) (2 ^ m - b % 2 ^ m) := by
      rw [hD]; exact Nat.mod_eq_of_lt (by omega)
    rw [hL]; omega

/-- Reduction `A_{m+1} → A_m` is a homomorphism. -/
theorem laverMul_reduce (m a b : Nat) :
    laverMul (m + 1) a b % 2 ^ m = laverMul m (a % 2 ^ m) (b % 2 ^ m) := by
  have hM : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
  have hp := Nat.two_pow_pos m
  have hd : 2 ^ m ∣ 2 ^ (m + 1) := Nat.pow_dvd_pow 2 (by omega)
  have cm : ∀ x, (2 ^ (m + 1) - 1 - x % 2 ^ (m + 1)) % 2 ^ m = 2 ^ m - 1 - x % 2 ^ m := by
    intro x
    have h1 := Nat.mod_lt x (Nat.two_pow_pos (m + 1))
    have h2 := Nat.mod_mod_of_dvd x hd
    generalize x % 2 ^ (m + 1) = y at *
    rw [← h2]
    have h3 := Nat.mod_lt y hp
    by_cases h : y < 2 ^ m
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · have : y % 2 ^ m = y - 2 ^ m := by
        rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
      rw [this, Nat.mod_eq_of_lt (by omega)]; omega
  have sm : ∀ d, d ≤ 2 ^ (m + 1) → (2 ^ (m + 1) - d) % 2 ^ m = (2 ^ m - d % 2 ^ m) % 2 ^ m := by
    intro d hdl
    have h3 := Nat.mod_lt d hp
    have h4 := Nat.div_add_mod d (2 ^ m)
    have h5 : (2 ^ (m + 1) - d) + 2 ^ m * (d / 2 ^ m) = (2 ^ m - d % 2 ^ m) + 2 ^ m * 1 := by omega
    have h6 := congrArg (· % 2 ^ m) h5
    simpa [Nat.add_mul_mod_self_left] using h6
  have hk := dot_le (2 ^ (m + 1) - 1 - a % 2 ^ (m + 1)) (2 ^ (m + 1) - b % 2 ^ (m + 1))
  rw [laverMul_eq, laverMul_eq, Nat.mod_mod_of_dvd _ hd, sm _ (by omega), dot_mod, cm,
    Nat.mod_mod, Nat.mod_mod]
  congr 2
  apply dot_congr (m := m) (by omega)
  have h1 := Nat.mod_lt b (Nat.two_pow_pos (m + 1))
  rw [sm _ (by omega), Nat.mod_mod_of_dvd _ hd]

end LaverInverseLimit
