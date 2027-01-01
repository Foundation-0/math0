import LaverTablesTower.Algebra
import LaverTablesTower.Mask

/-!
# Exact periods, and what happens to them under `A_{m+1} → A_m`

`per m a` is the first `b ≥ 1` with `a * b = 0`, where `0` stands for `2 ^ m`.
-/
namespace LaverTablesTower

/-- First zero of `f` at or after `b`, looking at `n` places. -/
def firstZero (f : Nat → Nat) : Nat → Nat → Nat
  | 0, b => b
  | n + 1, b => if f b = 0 then b else firstZero f n (b + 1)

theorem firstZero_eq {f : Nat → Nat} {p : Nat} (hp : f p = 0) : ∀ n b, b ≤ p → p < b + n →
    (∀ i, b ≤ i → i < p → f i ≠ 0) → firstZero f n b = p := by
  intro n
  induction n with
  | zero => intro b h1 h2; omega
  | succ n ih =>
    intro b h1 h2 h3
    unfold firstZero
    by_cases hb : b = p
    · subst hb; rw [ite_eq_left hp]
    · rw [ite_eq_right (h3 b (Nat.le_refl _) (by omega))]
      exact ih (b + 1) (by omega) (by omega) (fun i hi => h3 i (by omega))

/-- The period of the row of `a` in `A_m`. -/
def per (m a : Nat) : Nat := firstZero (laverMul m a) (2 ^ m) 1

/-- The mask of the row of `a`: the complement of `a` in `m` bits. -/
def cmask (m a : Nat) : Nat := 2 ^ m - 1 - a % 2 ^ m

theorem cmask_lt (m a : Nat) : cmask m a < 2 ^ m := by
  have := Nat.two_pow_pos m; unfold cmask; omega

theorem laverMul_zero_iff_ord {m a o : Nat} (h : IsOrd (cmask m a) o) (b : Nat) :
    laverMul m a b = 0 ↔ 2 ^ o ∣ b := by
  have hp := Nat.two_pow_pos m
  have hb := Nat.mod_lt b hp
  have hl := dot_le (cmask m a) (2 ^ m - b % 2 ^ m)
  have hz := cmask_lt m a
  have ho : 2 ^ o ∣ 2 ^ m := Nat.pow_dvd_pow 2 (isOrd_le h hz)
  rw [laverMul_eq]
  change (2 ^ m - dot (cmask m a) (2 ^ m - b % 2 ^ m)) % 2 ^ m = 0 ↔ _
  have e1 : (2 ^ m - dot (cmask m a) (2 ^ m - b % 2 ^ m)) % 2 ^ m = 0 ↔
      dot (cmask m a) (2 ^ m - b % 2 ^ m) = 0 := by
    generalize dot (cmask m a) (2 ^ m - b % 2 ^ m) = d at *
    constructor
    · intro h1
      apply Classical.byContradiction
      intro h2; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · intro h1; rw [h1, Nat.sub_zero, Nat.mod_self]
  rw [e1, h.zero_iff]
  have e2 : b = 2 ^ m * (b / 2 ^ m) + b % 2 ^ m := (Nat.div_add_mod b _).symm
  have h1 : 2 ^ o ∣ b ↔ 2 ^ o ∣ b % 2 ^ m := (Nat.dvd_mod_iff ho).symm
  rw [h1]
  constructor
  · intro h2
    have h3 := Nat.dvd_sub ho h2
    have : 2 ^ m - (2 ^ m - b % 2 ^ m) = b % 2 ^ m := by omega
    rwa [this] at h3
  · intro h2; exact Nat.dvd_sub ho h2

theorem per_of_ord {m a o : Nat} (h : IsOrd (cmask m a) o) : per m a = 2 ^ o := by
  have hp := Nat.two_pow_pos o
  have hle : 2 ^ o ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (isOrd_le h (cmask_lt m a))
  refine firstZero_eq ((laverMul_zero_iff_ord h _).2 (Nat.dvd_refl _)) _ _ (by omega) (by omega) ?_
  intro i h1 h2 h3
  have := Nat.le_of_dvd (by omega) ((laverMul_zero_iff_ord h _).1 h3)
  omega

/-- **Periods are powers of two**, for all `m` and `a`. -/
theorem per_two_pow (m a : Nat) : ∃ o, o ≤ m ∧ per m a = 2 ^ o := by
  obtain ⟨o, h⟩ := isOrd_exists (cmask m a)
  exact ⟨o, isOrd_le h (cmask_lt m a), per_of_ord h⟩

theorem per_pos (m a : Nat) : 0 < per m a := by
  obtain ⟨o, _, h⟩ := per_two_pow m a; rw [h]; exact Nat.two_pow_pos o

theorem per_dvd (m a : Nat) : per m a ∣ 2 ^ m := by
  obtain ⟨o, h1, h⟩ := per_two_pow m a; rw [h]; exact Nat.pow_dvd_pow 2 h1

theorem per_le (m a : Nat) : per m a ≤ 2 ^ m := Nat.le_of_dvd (Nat.two_pow_pos m) (per_dvd m a)

/-- The row of `a` meets `0` exactly at the multiples of its period. -/
theorem laverMul_eq_zero_iff (m a b : Nat) : laverMul m a b = 0 ↔ per m a ∣ b := by
  obtain ⟨o, h⟩ := isOrd_exists (cmask m a)
  rw [per_of_ord h]; exact laverMul_zero_iff_ord h b

theorem laverMul_per (m a : Nat) : laverMul m a (per m a) = 0 :=
  (laverMul_eq_zero_iff _ _ _).2 (Nat.dvd_refl _)

theorem per_mod (m a : Nat) : per m (a % 2 ^ m) = per m a := by
  obtain ⟨o, h⟩ := isOrd_exists (cmask m a)
  rw [per_of_ord h]; apply per_of_ord
  have : cmask m (a % 2 ^ m) = cmask m a := by unfold cmask; rw [Nat.mod_mod]
  rw [this]; exact h

/-- **Periodicity of every row.** -/
theorem laverMul_periodic (m a b : Nat) : laverMul m a (b + per m a) = laverMul m a b := by
  induction b with
  | zero => rw [Nat.zero_add, laverMul_zero_right, laverMul_per]
  | succ b ih =>
    rw [Nat.add_right_comm, laverMul_succ, ih, ← laverMul_succ]

theorem laverMul_mod_per (m a b : Nat) : laverMul m a (b % per m a) = laverMul m a b := by
  have h : ∀ t c, laverMul m a (c + per m a * t) = laverMul m a c := by
    intro t c
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, ← Nat.add_assoc, laverMul_periodic, ih]
  have := h (b / per m a) (b % per m a)
  rw [Nat.mod_add_div] at this; exact this.symm

/-- One step up inside a period. -/
theorem laverMul_lt_succ (m a b : Nat) :
    laverMul m a (b + 1) = 0 ∨ laverMul m a b < laverMul m a (b + 1) := by
  rw [laverMul_succ]; exact laverMul_gt (laverMul_lt _ _ _) _

/-- **Rows increase strictly** on `1, …, per m a - 1`; the next value is `0`, i.e. `2 ^ m`. -/
theorem laverMul_strictMono {m a b c : Nat} (hb : 0 < b) (hbc : b < c) (hc : c < per m a) :
    0 < laverMul m a b ∧ laverMul m a b < laverMul m a c := by
  have nz : ∀ x, 0 < x → x < per m a → laverMul m a x ≠ 0 := by
    intro x h1 h2 h3
    have := Nat.le_of_dvd h1 ((laverMul_eq_zero_iff _ _ _).1 h3); omega
  refine ⟨Nat.pos_of_ne_zero (nz b hb (by omega)), ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, c = b + 1 + d := ⟨c - (b + 1), by omega⟩
  induction d with
  | zero =>
    rcases laverMul_lt_succ m a b with h | h
    · exact absurd h (nz _ (by omega) hc)
    · exact h
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    rcases laverMul_lt_succ m a (b + 1 + d) with h | h
    · exact absurd h (nz _ (by omega) hc)
    · exact Nat.lt_trans h1 h

/-- Two entries of a row agree exactly when their columns agree modulo the period. -/
theorem laverMul_eq_iff (m a b c : Nat) :
    laverMul m a b = laverMul m a c ↔ b % per m a = c % per m a := by
  have hp := per_pos m a
  constructor
  · intro h
    rw [← laverMul_mod_per m a b, ← laverMul_mod_per m a c] at h
    have h1 := Nat.mod_lt b hp
    have h2 := Nat.mod_lt c hp
    generalize b % per m a = x at *
    generalize c % per m a = y at *
    have z : ∀ {u v}, u < per m a → v < per m a → laverMul m a u = laverMul m a v → ¬ u < v := by
      intro u v _ h4 h5 h6
      rcases Nat.eq_zero_or_pos u with h7 | h7
      · subst h7
        rw [laverMul_zero_right] at h5
        have := Nat.le_of_dvd h6 ((laverMul_eq_zero_iff _ _ _).1 h5.symm); omega
      · have := (laverMul_strictMono h7 h6 h4).2; omega
    have a1 := z h1 h2 h
    have a2 := z h2 h1 h.symm
    omega
  · intro h; rw [← laverMul_mod_per m a b, ← laverMul_mod_per m a c, h]

/-! ### Extreme periods -/

theorem isOrd_full (m : Nat) : IsOrd (2 ^ m - 1) m := by
  have h := (full_ones m).isOrd m (z := 2 ^ m - 1) (by have := Nat.two_pow_pos m; omega)
  rwa [pop_full] at h

/-- `0` has the largest period. -/
theorem per_zero (m : Nat) : per m 0 = 2 ^ m := by
  apply per_of_ord
  have : cmask m 0 = 2 ^ m - 1 := by unfold cmask; rw [Nat.zero_mod, Nat.sub_zero]
  rw [this]; exact isOrd_full m

/-- Every other row has period at most half the order. -/
theorem per_le_half {m a : Nat} (h : a % 2 ^ m ≠ 0) : 2 * per m a ≤ 2 ^ m := by
  obtain ⟨o, ho⟩ := isOrd_exists (cmask m a)
  have h1 : o < m := isOrd_lt ho (by have := Nat.mod_lt a (Nat.two_pow_pos m); unfold cmask; omega)
  rw [per_of_ord ho, Nat.mul_comm, ← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) h1

theorem per_eq_top_iff (m a : Nat) : per m a = 2 ^ m ↔ a % 2 ^ m = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro h1
    have := per_le_half h1
    have := Nat.two_pow_pos m
    omega
  · intro h; rw [← per_mod, h, per_zero]

/-- The row of `2 ^ m - 2 ^ k` is `a * b = a + b` for `b ≤ 2 ^ k`, with period `2 ^ k`. -/
theorem per_code {m k : Nat} (h : k ≤ m) : per m (2 ^ m - 2 ^ k) = 2 ^ k := by
  apply per_of_ord
  have h1 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h
  have h2 := Nat.two_pow_pos k
  have : cmask m (2 ^ m - 2 ^ k) = 2 ^ k - 1 := by
    unfold cmask; rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [this]; exact isOrd_full k

/-- The period divides two to the number of zeros among the `m` binary digits of `a`. -/
theorem per_dvd_zeros (m a : Nat) : per m a ∣ 2 ^ pop m (cmask m a) := by
  obtain ⟨o, h⟩ := isOrd_exists (cmask m a)
  rw [per_of_ord h]
  exact Nat.pow_dvd_pow 2 ((Pc.of_pop m (cmask_lt m a)).lp.le h)

/-! ### One step of the tower -/

theorem cmask_low {m a : Nat} (ha : a < 2 ^ m) : cmask (m + 1) a = 2 ^ m + cmask m a := by
  unfold cmask
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega), Nat.pow_succ]; omega

theorem cmask_high {m a : Nat} (ha : a < 2 ^ m) : cmask (m + 1) (2 ^ m + a) = cmask m a := by
  unfold cmask
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega), Nat.pow_succ]; omega

/-- A lift by the new top digit keeps its period. -/
theorem per_high {m a : Nat} (ha : a < 2 ^ m) : per (m + 1) (2 ^ m + a) = per m a := by
  obtain ⟨o, h⟩ := isOrd_exists (cmask m a)
  rw [per_of_ord h]; apply per_of_ord; rw [cmask_high ha]; exact h

/-- Reduction in the second form: no reduction of the arguments is needed. -/
theorem laverMul_succ_mod (m a b : Nat) : laverMul (m + 1) a b % 2 ^ m = laverMul m a b := by
  rw [laverMul_reduce, laverMul_mod_left, laverMul_mod_right]

/-- **Period monotonicity**: the period in `A_m` divides the period of any lift. -/
theorem per_dvd_succ (m a : Nat) : per m a ∣ per (m + 1) a := by
  rw [← laverMul_eq_zero_iff, ← laverMul_succ_mod, laverMul_per, Nat.zero_mod]

/-- The next period divides twice the old one. -/
theorem per_succ_dvd (m a : Nat) : per (m + 1) a ∣ 2 * per m a := by
  have hp := Nat.two_pow_pos m
  have key : ∀ a, a < 2 ^ m → per (m + 1) a ∣ 2 * per m a := by
    intro a ha
    obtain ⟨o, h⟩ := isOrd_exists (cmask m a)
    obtain ⟨o', h'⟩ := isOrd_exists (cmask (m + 1) a)
    have h1 : Lp (cmask m a) o := (h.zero_iff _).2 (Nat.dvd_refl _)
    have h2 := h1.top (M := m) (cmask_lt m a)
    rw [← cmask_low ha] at h2
    rw [per_of_ord h, per_of_ord h', Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_dvd_pow 2 (h2.le h')
  have hlt := Nat.mod_lt a (Nat.two_pow_pos (m + 1))
  have hs : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
  have hd : a % 2 ^ (m + 1) % 2 ^ m = a % 2 ^ m :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  rw [← per_mod (m + 1) a, ← per_mod m a, ← hd, per_mod m]
  by_cases h : a % 2 ^ (m + 1) < 2 ^ m
  · exact key _ h
  · obtain ⟨c, hc⟩ : ∃ c, a % 2 ^ (m + 1) = 2 ^ m + c := ⟨a % 2 ^ (m + 1) - 2 ^ m, by omega⟩
    have hc2 : c < 2 ^ m := by omega
    rw [hc, per_high hc2, ← per_mod m (2 ^ m + c), Nat.add_mod_left, per_mod]
    exact Nat.dvd_mul_left _ _

/-- **Doubling dichotomy**: along every lift `A_{m+1} → A_m` the period stays or doubles. -/
theorem per_dichotomy (m a : Nat) : per (m + 1) a = per m a ∨ per (m + 1) a = 2 * per m a := by
  obtain ⟨t, ht⟩ := per_dvd_succ m a
  obtain ⟨s, hs⟩ := per_succ_dvd m a
  have h1 := per_pos m a
  have h2 := per_pos (m + 1) a
  rw [ht, Nat.mul_assoc, Nat.mul_comm 2] at hs
  have h3 := Nat.eq_of_mul_eq_mul_left h1 hs
  have h4 : t ≤ 2 := Nat.le_of_dvd (by omega) ⟨s, h3⟩
  rcases t with _ | _ | _ | t
  · omega
  · left; rw [ht, Nat.mul_one]
  · right; rw [ht, Nat.mul_comm]
  · omega

/-- The value at the old period decides: `0` means it stays, `2 ^ m` means it doubles. -/
theorem laverMul_at_per (m a : Nat) :
    laverMul (m + 1) a (per m a) = 0 ∨ laverMul (m + 1) a (per m a) = 2 ^ m := by
  have h1 := laverMul_succ_mod m a (per m a)
  have h2 := laverMul_lt (m + 1) a (per m a)
  rw [laverMul_per] at h1
  rw [Nat.pow_succ] at h2
  by_cases h : laverMul (m + 1) a (per m a) < 2 ^ m
  · left; rw [Nat.mod_eq_of_lt h] at h1; exact h1
  · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

theorem per_doubles_iff (m a : Nat) :
    per (m + 1) a = 2 * per m a ↔ laverMul (m + 1) a (per m a) = 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have h1 := per_pos m a
  constructor
  · intro h
    rcases laverMul_at_per m a with h2 | h2
    · have := Nat.le_of_dvd h1 ((laverMul_eq_zero_iff _ _ _).1 h2); omega
    · exact h2
  · intro h
    rcases per_dichotomy m a with h2 | h2
    · rw [← h2, laverMul_per] at h; omega
    · exact h2

theorem per_stays_iff (m a : Nat) :
    per (m + 1) a = per m a ↔ laverMul (m + 1) a (per m a) = 0 := by
  constructor
  · intro h; rw [← h]; exact laverMul_per _ _
  · intro h
    exact Nat.dvd_antisymm ((laverMul_eq_zero_iff _ _ _).1 h) (per_dvd_succ m a)

theorem per_dvd_of_le {m n : Nat} (h : m ≤ n) (a : Nat) : per m a ∣ per n a := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => exact Nat.dvd_refl _
  | succ d ih => exact Nat.dvd_trans (ih (by omega)) (per_dvd_succ (m + d) a)

/-- Periods grow by at most one doubling per level. -/
theorem per_add_dvd (m d a : Nat) : per (m + d) a ∣ 2 ^ d * per m a := by
  induction d with
  | zero => rw [Nat.pow_zero, Nat.one_mul]; exact Nat.dvd_refl _
  | succ d ih =>
    have h := Nat.dvd_trans (per_succ_dvd (m + d) a) (Nat.mul_dvd_mul_left 2 ih)
    rwa [← Nat.mul_assoc, ← Nat.pow_succ'] at h

/-! ### Thresholds -/

/-- Representative in `1, …, 2 ^ m`. -/
def top (m x : Nat) : Nat := if x = 0 then 2 ^ m else x

theorem top_mono {m a b c : Nat} (hb : 0 < b) (hbc : b < c) (hc : c ≤ per m a) :
    top m (laverMul m a b) < top m (laverMul m a c) := by
  have hnz : laverMul m a b ≠ 0 := fun h => by
    have := Nat.le_of_dvd hb ((laverMul_eq_zero_iff _ _ _).1 h); omega
  unfold top
  rw [ite_eq_right hnz]
  rcases Nat.lt_or_ge c (per m a) with h | h
  · have h1 := laverMul_strictMono hb hbc h
    rw [ite_eq_right (by omega)]; exact h1.2
  · have : c = per m a := by omega
    rw [this, laverMul_per, ite_eq_left rfl]; exact laverMul_lt _ _ _

/-- The two possible lifts of an entry. -/
theorem top_lift (m a b : Nat) :
    top (m + 1) (laverMul (m + 1) a b) = top m (laverMul m a b) ∨
    top (m + 1) (laverMul (m + 1) a b) = top m (laverMul m a b) + 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have h1 := laverMul_succ_mod m a b
  have h2 := laverMul_lt (m + 1) a b
  have h3 := laverMul_lt m a b
  rw [Nat.pow_succ] at h2
  unfold top
  rw [Nat.pow_succ]
  generalize laverMul (m + 1) a b = x at *
  by_cases h : x < 2 ^ m
  · rw [Nat.mod_eq_of_lt h] at h1
    rw [← h1]
    by_cases h0 : x = 0
    · right; rw [ite_eq_left h0, ite_eq_left h0]; omega
    · left; rw [ite_eq_right h0, ite_eq_right h0]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    rw [← h1, ite_eq_right (show ¬ x = 0 by omega)]
    by_cases h0 : x - 2 ^ m = 0
    · left; rw [ite_eq_left h0]; omega
    · right; rw [ite_eq_right h0]; omega

/-- **Threshold theorem.**  In representatives `1, …, 2 ^ m`, one period of the row of `a` in
`A_{m+1}` is the row in `A_m`, with `2 ^ m` added after a single threshold `t`. -/
theorem threshold (m a : Nat) : ∃ t, t ≤ per m a ∧ ∀ b, 0 < b → b ≤ per m a →
    top (m + 1) (laverMul (m + 1) a b) =
      top m (laverMul m a b) + (if b ≤ t then 0 else 2 ^ m) := by
  have hp := Nat.two_pow_pos m
  have hle := Nat.le_of_dvd (per_pos (m + 1) a) (per_dvd_succ m a)
  have bound : ∀ b, top m (laverMul m a b) ≤ 2 ^ m := by
    intro b; unfold top; split
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (laverMul_lt _ _ _)
  have pos : ∀ b, 0 < top m (laverMul m a b) := by
    intro b; unfold top; split <;> omega
  -- once the lift is high it stays high
  have up : ∀ b c, 0 < b → b < c → c ≤ per m a →
      top (m + 1) (laverMul (m + 1) a b) = top m (laverMul m a b) + 2 ^ m →
      top (m + 1) (laverMul (m + 1) a c) = top m (laverMul m a c) + 2 ^ m := by
    intro b c hb hbc hc h
    rcases top_lift m a c with h1 | h1
    · have h2 := top_mono (m := m + 1) (a := a) hb hbc (by omega)
      have := bound c; have := pos b; omega
    · exact h1
  have main : ∀ n, n ≤ per m a → ∃ t, t ≤ n ∧ ∀ b, 0 < b → b ≤ n →
      top (m + 1) (laverMul (m + 1) a b) =
        top m (laverMul m a b) + (if b ≤ t then 0 else 2 ^ m) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨0, Nat.le_refl _, fun b h1 h2 => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, ht, h⟩ := ih (by omega)
      by_cases htn : t = n
      · subst htn
        rcases top_lift m a (t + 1) with h1 | h1
        · refine ⟨t + 1, Nat.le_refl _, fun b h2 h3 => ?_⟩
          rw [ite_eq_left h3, Nat.add_zero]
          rcases Nat.lt_or_ge t b with h4 | h4
          · have : b = t + 1 := by omega
            rw [this]; exact h1
          · have h5 := h b h2 h4; rw [ite_eq_left h4, Nat.add_zero] at h5; exact h5
        · refine ⟨t, by omega, fun b h2 h3 => ?_⟩
          rcases Nat.lt_or_ge t b with h4 | h4
          · have : b = t + 1 := by omega
            rw [this, ite_eq_right (by omega)]; exact h1
          · exact h b h2 h4
      · refine ⟨t, by omega, fun b h2 h3 => ?_⟩
        rcases Nat.lt_or_ge n b with h4 | h4
        · have hb : b = n + 1 := by omega
          have h5 := h (t + 1) (by omega) (by omega)
          rw [ite_eq_right (by omega)] at h5
          rw [ite_eq_right (by omega), hb]
          exact up (t + 1) (n + 1) (by omega) (by omega) hn h5
        · exact h b h2 h4
  exact main _ (Nat.le_refl _)

/-- The threshold is unique. -/
theorem threshold_unique {m a s t : Nat} (hs : s ≤ per m a) (ht : t ≤ per m a)
    (h : ∀ b, 0 < b → b ≤ per m a →
      (if b ≤ s then 0 else 2 ^ m) = (if b ≤ t then 0 else 2 ^ m)) : s = t := by
  have hp := Nat.two_pow_pos m
  rcases Nat.lt_trichotomy s t with h1 | h1 | h1
  · have := h t (by omega) ht
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at this; omega
  · exact h1
  · have := h s (by omega) hs
    rw [ite_eq_left (by omega), ite_eq_right (by omega)] at this; omega

/-- The period doubles exactly when the threshold is the whole old period. -/
theorem threshold_doubles {m a t : Nat} (ht : t ≤ per m a)
    (h : ∀ b, 0 < b → b ≤ per m a → top (m + 1) (laverMul (m + 1) a b) =
      top m (laverMul m a b) + (if b ≤ t then 0 else 2 ^ m)) :
    per (m + 1) a = 2 * per m a ↔ t = per m a := by
  have hp := Nat.two_pow_pos m
  have h1 := h (per m a) (per_pos m a) (Nat.le_refl _)
  rw [laverMul_per] at h1
  have e0 : top m 0 = 2 ^ m := by unfold top; exact ite_eq_left rfl
  have e1 : top (m + 1) 0 = 2 ^ m + 2 ^ m := by
    unfold top; rw [ite_eq_left rfl, Nat.pow_succ]; omega
  have e2 : top (m + 1) (2 ^ m) = 2 ^ m := by unfold top; exact ite_eq_right (by omega)
  rw [per_doubles_iff]
  constructor
  · intro h2
    rw [h2, e0, e2] at h1
    apply Classical.byContradiction
    intro h3; rw [ite_eq_right (by omega)] at h1; omega
  · intro h2
    rw [ite_eq_left (by omega), e0] at h1
    rcases laverMul_at_per m a with h3 | h3
    · rw [h3, e1] at h1; omega
    · exact h3

end LaverTablesTower
