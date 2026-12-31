import Mathlib.Algebra.Order.Round
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic

/-!
# Unit vectors at the corners of grid cells

A unit vector `x` in dimension `d` is rounded coordinatewise to the grid `(1 / L) ℤ`. The squared
error is at most `d / (4 L ^ 2)`. The bound is attained exactly when every `2 L x i` is an odd
integer, so attainment means that `4 L ^ 2` is a sum of `d` odd squares.

* `attained_iff`: for `L, d ≥ 1` the bound is attained exactly when `d ≤ 4 L ^ 2` and
  `d ≡ 4 L ^ 2` modulo `8`. Sufficiency uses the four-square theorem.
* `gap_bound`: `4 L ^ 2 E ≤ d - g / (4 L - 1)`, where `g` is the larger of `d - 4 L ^ 2` and the
  distance from `d - 4 L ^ 2` to the multiples of `8`.
* `oddGrid_control`: `(L, d) = (1, 12)` satisfies the congruence and fails attainment.
-/

namespace ContractingMemory

open Finset

/-- The squared rounding error on the grid `(1 / L) ℤ`. -/
noncomputable def gridError {d : ℕ} (L : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, (x i - round (L * x i) / L) ^ 2

/-- The bound `d / (4 L ^ 2)` is attained by a unit vector. -/
def Attained (L d : ℕ) : Prop :=
  ∃ x : Fin d → ℝ, ∑ i, x i ^ 2 = 1 ∧ gridError L x = d / (4 * L ^ 2)

/-- The scaled error is the sum of squared distances of `2 L x i` to the even integers. -/
theorem four_mul_gridError {d L : ℕ} (hL : 0 < L) (x : Fin d → ℝ) :
    4 * (L : ℝ) ^ 2 * gridError L x = ∑ i, (2 * |L * x i - round (L * x i)|) ^ 2 := by
  have hL' : (L : ℝ) ≠ 0 := by positivity
  rw [gridError, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, sq_abs]
  field_simp
  ring

theorem two_abs_sub_round_le (y : ℝ) : 2 * |y - round y| ≤ 1 := by
  have := abs_sub_round y
  linarith

/-- **Cell bound.** -/
theorem gridError_le {d L : ℕ} (hL : 0 < L) (x : Fin d → ℝ) :
    gridError L x ≤ d / (4 * L ^ 2) := by
  have hL' : (0 : ℝ) < 4 * (L : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hL', mul_comm, four_mul_gridError hL]
  calc _ ≤ ∑ _i : Fin d, (1 : ℝ) := sum_le_sum fun i _ => by
        have h1 := two_abs_sub_round_le (L * x i)
        have h2 := abs_nonneg (L * x i - round (L * x i))
        nlinarith
    _ = d := by simp

/-- A point at distance `1 / 2` from its nearest integer is half an odd integer. -/
theorem exists_odd_of_abs_sub_round {y : ℝ} (h : 2 * |y - round y| = 1) :
    ∃ m : ℤ, Odd m ∧ (m : ℝ) = 2 * y := by
  rcases le_total 0 (y - round y) with h1 | h1
  · rw [abs_of_nonneg h1] at h
    exact ⟨2 * round y + 1, ⟨round y, rfl⟩, by push_cast; linarith⟩
  · rw [abs_of_nonpos h1] at h
    exact ⟨2 * round y - 1, ⟨round y - 1, by ring⟩, by push_cast; linarith⟩

theorem abs_sub_round_of_odd {y : ℝ} {m : ℤ} (hm : Odd m) (h : (m : ℝ) = 2 * y) :
    2 * |y - round y| = 1 := by
  obtain ⟨k, rfl⟩ := hm
  have hy : y = k + 1 / 2 := by push_cast at h; linarith
  have hr : round y = k + 1 := by
    rw [round_eq, Int.floor_eq_iff, hy]; push_cast; constructor <;> linarith
  rw [hr, hy]
  push_cast
  rw [show (k : ℝ) + 1 / 2 - (k + 1) = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]
  norm_num

/-- **Attainment as a sum of odd squares.** -/
theorem attained_iff_odd_squares {L d : ℕ} (hL : 0 < L) :
    Attained L d ↔ ∃ m : Fin d → ℤ, (∀ i, Odd (m i)) ∧ ∑ i, m i ^ 2 = 4 * (L : ℤ) ^ 2 := by
  have hL' : (0 : ℝ) < 4 * (L : ℝ) ^ 2 := by positivity
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨x, hx, he⟩
    rw [eq_div_iff hL'.ne', mul_comm, four_mul_gridError hL] at he
    have hone : ∀ i, 2 * |L * x i - round (L * x i)| = 1 := by
      have h1 : ∀ i ∈ (univ : Finset (Fin d)),
          (2 * |L * x i - round (L * x i)|) ^ 2 ≤ (1 : ℝ) := fun i _ => by
        have h1 := two_abs_sub_round_le (L * x i)
        have h2 := abs_nonneg (L * x i - round (L * x i))
        nlinarith
      have h2 := (sum_eq_sum_iff_of_le h1).1 (by rw [he]; simp)
      intro i
      have h3 := h2 i (mem_univ i)
      have h4 := abs_nonneg (L * x i - round (L * x i))
      nlinarith
    choose m hm1 hm2 using fun i => exists_odd_of_abs_sub_round (hone i)
    refine ⟨m, hm1, ?_⟩
    have : ((∑ i, m i ^ 2 : ℤ) : ℝ) = ((4 * (L : ℤ) ^ 2 : ℤ) : ℝ) := by
      push_cast
      calc ∑ i, (m i : ℝ) ^ 2 = ∑ i, 4 * (L : ℝ) ^ 2 * x i ^ 2 :=
            sum_congr rfl fun i _ => by rw [hm2]; ring
        _ = 4 * (L : ℝ) ^ 2 := by rw [← mul_sum, hx, mul_one]
    exact_mod_cast this
  · rintro ⟨m, hm, hs⟩
    refine ⟨fun i => m i / (2 * L), ?_, ?_⟩
    · have h1 : ∑ i, (m i : ℝ) ^ 2 = 4 * (L : ℝ) ^ 2 := by exact_mod_cast hs
      calc ∑ i, ((m i : ℝ) / (2 * L)) ^ 2 = ∑ i, (m i : ℝ) ^ 2 / (4 * (L : ℝ) ^ 2) :=
            sum_congr rfl fun i _ => by rw [div_pow]; ring
        _ = 1 := by rw [← sum_div, h1, div_self hL'.ne']
    · rw [eq_div_iff hL'.ne', mul_comm, four_mul_gridError hL]
      have h1 : ∀ i, 2 * |(L : ℝ) * (m i / (2 * L)) - round ((L : ℝ) * (m i / (2 * L)))| = 1 :=
        fun i => abs_sub_round_of_odd (hm i) (by field_simp)
      simp only [h1]
      simp

theorem odd_sq_mod_eight {m : ℤ} (hm : Odd m) : (8 : ℤ) ∣ m ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hm
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  exact ⟨j, by linear_combination 4 * hj⟩

theorem one_le_odd_sq {m : ℤ} (hm : Odd m) : 1 ≤ m ^ 2 := by
  have : m ≠ 0 := by rintro rfl; simp at hm
  have := Int.one_le_abs this
  nlinarith [sq_abs m, abs_nonneg m]

/-- A number that is `4` modulo `8` is a sum of four odd squares. -/
theorem four_odd_squares {n : ℕ} (hn : n % 8 = 4) :
    ∃ a b c d : ℤ, (Odd a ∧ Odd b ∧ Odd c ∧ Odd d) ∧ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  obtain ⟨x, y, z, w, h⟩ := Nat.sum_four_squares (n / 4)
  have hk : n = 4 * (n / 4) := by omega
  have hodd : (n / 4) % 2 = 1 := by omega
  have h' : (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n / 4 : ℕ) := by exact_mod_cast h
  have hsum : ((x : ℤ) + y + z + w) % 2 = 1 := by
    have h1 : ∀ t : ℤ, (t ^ 2 - t) % 2 = 0 := by
      intro t
      obtain ⟨j, hj⟩ := Int.even_mul_pred_self t
      have : t ^ 2 - t = 2 * j := by linear_combination hj
      omega
    have h2 := h1 x; have h3 := h1 y; have h4 := h1 z; have h5 := h1 w
    omega
  refine ⟨x - y - z - w, x + y + z - w, x - y + z + w, x + y - z + w, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Int.odd_iff]; omega
  · rw [Int.odd_iff]; omega
  · rw [Int.odd_iff]; omega
  · rw [Int.odd_iff]; omega
  · have h6 : (n : ℤ) = 4 * (n / 4 : ℕ) := by exact_mod_cast hk
    rw [h6, ← h']; ring

/-- **Attainment.** For `L, d ≥ 1` the bound is attained exactly when `d ≤ 4 L ^ 2` and
`d ≡ 4 L ^ 2` modulo `8`. -/
theorem attained_iff {L d : ℕ} (hL : 0 < L) (hd : 0 < d) :
    Attained L d ↔ d ≤ 4 * L ^ 2 ∧ d ≡ 4 * L ^ 2 [MOD 8] := by
  rw [attained_iff_odd_squares hL]
  constructor
  · rintro ⟨m, hm, hs⟩
    constructor
    · have : ∑ _i : Fin d, (1 : ℤ) ≤ ∑ i, m i ^ 2 := sum_le_sum fun i _ => one_le_odd_sq (hm i)
      rw [hs] at this
      simp at this
      exact_mod_cast this
    · have : (8 : ℤ) ∣ ∑ i, (m i ^ 2 - 1) := dvd_sum fun i _ => odd_sq_mod_eight (hm i)
      rw [sum_sub_distrib, hs] at this
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      rw [Nat.modEq_iff_dvd]
      exact_mod_cast this
  · rintro ⟨hle, hmod⟩
    have hsq : (4 * L ^ 2) % 8 = 0 ∨ (4 * L ^ 2) % 8 = 4 := by omega
    have hd4 : 4 ≤ d := by unfold Nat.ModEq at hmod; omega
    obtain ⟨a, b, c, e, ⟨ha, hb, hc, he⟩, hs⟩ := four_odd_squares (n := 4 * L ^ 2 - (d - 4)) (by
      unfold Nat.ModEq at hmod; omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd4
    refine ⟨Fin.append ![a, b, c, e] fun _ => 1, fun i => ?_, ?_⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        fin_cases j <;> assumption
      · rw [Fin.append_right]; exact odd_one
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_four]
      simp only [Matrix.cons_val, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      rw [hs]
      have h1 : 4 + k - 4 = k := by omega
      rw [h1, Nat.cast_sub (by omega)]
      push_cast; ring

/-! ## The gap -/

/-- The larger of `n = d - 4 L ^ 2` and the distance from `n` to the multiples of `8`. -/
def gap (L d : ℕ) : ℤ :=
  max (min (((d : ℤ) - 4 * L ^ 2) % 8) (8 - ((d : ℤ) - 4 * L ^ 2) % 8)) ((d : ℤ) - 4 * L ^ 2)

/-- An odd integer near a point of `[-2 L, 2 L]`. -/
theorem exists_near_odd {L : ℕ} (hL : 0 < L) {y : ℝ} (hy : |y| ≤ L) :
    ∃ m : ℤ, Odd m ∧ |(m : ℝ)| ≤ 2 * L - 1 ∧ |2 * y - m| ≤ 1 ∧
      2 * |y - round y| = 1 - |2 * y - m| := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  have hr := abs_sub_round y
  obtain ⟨h3, h4⟩ := abs_le.1 hr
  have hlo : -(L : ℤ) ≤ round y := by
    have : -(L : ℝ) - 1 < round y := by linarith
    have : -(L : ℤ) - 1 < round y := by exact_mod_cast this
    omega
  have hhi : round y ≤ L := by
    have : (round y : ℝ) < L + 1 := by linarith
    have : round y < (L : ℤ) + 1 := by exact_mod_cast this
    omega
  have hup : (round y < L → 0 ≤ y - round y → ∃ m : ℤ, Odd m ∧ |(m : ℝ)| ≤ 2 * L - 1 ∧
      |2 * y - m| ≤ 1 ∧ 2 * |y - round y| = 1 - |2 * y - m|) := by
    intro h5 h6
    have h5' : (round y : ℝ) + 1 ≤ L := by exact_mod_cast h5
    have hlo' : -(L : ℝ) ≤ round y := by exact_mod_cast hlo
    refine ⟨2 * round y + 1, ⟨round y, rfl⟩, ?_, ?_, ?_⟩
    · push_cast; rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_of_nonneg h6, abs_of_nonpos (by linarith)]; ring
  have hdown : (-(L : ℤ) < round y → y - round y ≤ 0 → ∃ m : ℤ, Odd m ∧ |(m : ℝ)| ≤ 2 * L - 1 ∧
      |2 * y - m| ≤ 1 ∧ 2 * |y - round y| = 1 - |2 * y - m|) := by
    intro h5 h6
    have h5' : -(L : ℝ) + 1 ≤ round y := by exact_mod_cast h5
    have hhi' : (round y : ℝ) ≤ L := by exact_mod_cast hhi
    refine ⟨2 * round y - 1, ⟨round y - 1, by ring⟩, ?_, ?_, ?_⟩
    · push_cast; rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_le]; constructor <;> linarith
    · push_cast; rw [abs_of_nonpos h6, abs_of_nonneg (by linarith)]; ring
  rcases le_total 0 (y - round y) with h6 | h6
  · rcases hhi.lt_or_eq with h5 | h5
    · exact hup h5 h6
    · have h7 : (round y : ℝ) = L := by exact_mod_cast h5
      exact hdown (by omega) (by linarith)
  · rcases hlo.lt_or_eq with h5 | h5
    · exact hdown h5 h6
    · have h7 : -(L : ℝ) = round y := by exact_mod_cast h5
      exact hup (by omega) (by linarith)

/-- **Gap bound.** For every unit vector `4 L ^ 2 E ≤ d - g / (4 L - 1)`. -/
theorem gap_bound {L d : ℕ} (hL : 0 < L) (x : Fin d → ℝ) (hx : ∑ i, x i ^ 2 = 1) :
    4 * (L : ℝ) ^ 2 * gridError L x ≤ d - gap L d / (4 * L - 1) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hxi : ∀ i, |(L : ℝ) * x i| ≤ L := by
    intro i
    have h1 : x i ^ 2 ≤ 1 := by
      rw [← hx]; exact single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
    have h2 : |x i| ≤ 1 := by rwa [← sq_le_one_iff_abs_le_one]
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < L)]
    nlinarith
  choose m hm1 hm2 hm3 hm4 using fun i => exists_near_odd hL (hxi i)
  let t : Fin d → ℝ := fun i => |2 * (L * x i) - m i|
  have hy : ∑ i, (2 * ((L : ℝ) * x i)) ^ 2 = 4 * (L : ℝ) ^ 2 := by
    calc _ = ∑ i, 4 * (L : ℝ) ^ 2 * x i ^ 2 := sum_congr rfl fun i _ => by ring
      _ = _ := by rw [← mul_sum, hx, mul_one]
  -- the sum of odd squares
  set M : ℤ := ∑ i, m i ^ 2 - 4 * (L : ℤ) ^ 2 with hM
  have hge : (d : ℤ) - 4 * (L : ℤ) ^ 2 ≤ M := by
    have : ∑ _i : Fin d, (1 : ℤ) ≤ ∑ i, m i ^ 2 := sum_le_sum fun i _ => one_le_odd_sq (hm1 i)
    simp at this
    omega
  have hmod : (8 : ℤ) ∣ M - ((d : ℤ) - 4 * (L : ℤ) ^ 2) := by
    have h1 : (8 : ℤ) ∣ ∑ i, (m i ^ 2 - 1) := dvd_sum fun i _ => odd_sq_mod_eight (hm1 i)
    rw [sum_sub_distrib] at h1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    rwa [show M - ((d : ℤ) - 4 * (L : ℤ) ^ 2) = ∑ i, m i ^ 2 - d by rw [hM]; ring]
  have hgap : gap L d ≤ |M| := by
    unfold gap
    generalize (d : ℤ) - 4 * (L : ℤ) ^ 2 = n at *
    have h1 := le_abs_self M
    have h2 := neg_abs_le M
    refine max_le ?_ (by omega)
    rcases abs_cases M with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  have habs : |(M : ℝ)| ≤ (4 * L - 1) * ∑ i, t i := by
    have h1 : (M : ℝ) = ∑ i, ((m i : ℝ) ^ 2 - (2 * ((L : ℝ) * x i)) ^ 2) := by
      rw [sum_sub_distrib, hy, hM]; push_cast; ring
    rw [h1, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have h2 : (m i : ℝ) ^ 2 - (2 * (L * x i)) ^ 2 =
        -(2 * (L * x i) - m i) * (m i + 2 * (L * x i)) := by ring
    rw [h2, abs_mul, abs_neg, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |(m i : ℝ) + 2 * (L * x i)| ≤ |(m i : ℝ)| + |2 * (L * x i)| := abs_add_le _ _
      _ ≤ (2 * L - 1) + 2 * L := by
          have h3 := hxi i
          rw [abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [hm2 i]
      _ = 4 * L - 1 := by ring
  have hdiv : (gap L d : ℝ) / (4 * L - 1) ≤ ∑ i, t i := by
    rw [div_le_iff₀ (by linarith), mul_comm]
    have : (gap L d : ℝ) ≤ |(M : ℝ)| := by exact_mod_cast hgap
    exact this.trans habs
  rw [four_mul_gridError hL]
  calc ∑ i, (2 * |(L : ℝ) * x i - round ((L : ℝ) * x i)|) ^ 2 = ∑ i, (1 - t i) ^ 2 :=
        sum_congr rfl fun i _ => by rw [hm4]
    _ ≤ ∑ i, (1 - t i) := sum_le_sum fun i _ => by
        have h1 : 0 ≤ t i := abs_nonneg _
        have h2 : t i ≤ 1 := hm3 i
        nlinarith
    _ = d - ∑ i, t i := by simp [sum_sub_distrib]
    _ ≤ _ := by linarith

/-- **Control.** The pair `(L, d) = (1, 12)` satisfies the congruence and fails attainment, while
`(1, 4)` is attained. -/
theorem oddGrid_control : 12 ≡ 4 * 1 ^ 2 [MOD 8] ∧ ¬Attained 1 12 ∧ Attained 1 4 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [attained_iff (by norm_num) (by norm_num)]; rintro ⟨h, _⟩; omega
  · rw [attained_iff (by norm_num) (by norm_num)]; exact ⟨by norm_num, by decide⟩

end ContractingMemory
