import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Fixed points of rounded contractions

For `0 < q < 1` consider the recurrence `x ↦ R (q * x)` on the integers. With `A = 1 / (2 (1 - q))`
the fixed points form the following intervals.

* ties away from zero: `[-⌊A⌋, ⌊A⌋]`
* ties to even: `[-E, E]`, where `E = ⌊A⌋ - 1` if `A` is an odd integer and `E = ⌊A⌋` otherwise
* ties toward `+∞`: `[-(⌈A⌉ - 1), ⌊A⌋]`
* rounding toward zero: `{0}`
* floor: `[-(⌈1 / (1 - q)⌉ - 1), 0]`

For unbiased stochastic rounding the probability of being nonzero after `t` steps is at most
`q ^ t * |x|`, with equality for `|x| = 1`, and it is positive for every `t` when `x ≠ 0`.
-/

namespace ContractingMemory

open Finset

/-! ## Rounding rules -/

/-- Nearest integer, ties away from zero. -/
noncomputable def roundAway (y : ℝ) : ℤ := if 0 ≤ y then ⌊y + 1 / 2⌋ else ⌈y - 1 / 2⌉

/-- Nearest integer, ties to even. -/
noncomputable def roundEven (y : ℝ) : ℤ :=
  if Int.fract y < 1 / 2 then ⌊y⌋
  else if 1 / 2 < Int.fract y then ⌊y⌋ + 1 else if Even ⌊y⌋ then ⌊y⌋ else ⌊y⌋ + 1

/-- Nearest integer, ties toward `+∞`. -/
noncomputable def roundUp (y : ℝ) : ℤ := ⌊y + 1 / 2⌋

/-- Rounding toward zero. -/
noncomputable def truncZ (y : ℝ) : ℤ := if 0 ≤ y then ⌊y⌋ else ⌈y⌉

theorem roundUp_eq_round (y : ℝ) : roundUp y = round y := (round_eq y).symm

/-- `roundAway y = z` in terms of inequalities. -/
theorem roundAway_eq_iff {y : ℝ} {z : ℤ} : roundAway y = z ↔
    (0 ≤ y ∧ (z : ℝ) - 1 / 2 ≤ y ∧ y < z + 1 / 2) ∨ (y < 0 ∧ (z : ℝ) - 1 / 2 < y ∧ y ≤ z + 1 / 2) := by
  unfold roundAway
  split_ifs with h
  · rw [Int.floor_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; left; exact ⟨h, by linarith, by linarith⟩
    · rintro (⟨_, h1, h2⟩ | ⟨h1, _⟩)
      · exact ⟨by linarith, by linarith⟩
      · linarith
  · rw [Int.ceil_eq_iff]
    push Not at h
    constructor
    · rintro ⟨h1, h2⟩; right; exact ⟨h, by linarith, by linarith⟩
    · rintro (⟨h1, _⟩ | ⟨_, h1, h2⟩)
      · linarith
      · exact ⟨by linarith, by linarith⟩

/-- `roundEven y = z` exactly when `z` is within `1 / 2` of `y`, with `z` even at distance
`1 / 2`. -/
theorem roundEven_eq_iff {y : ℝ} {z : ℤ} :
    roundEven y = z ↔ |y - z| < 1 / 2 ∨ |y - z| = 1 / 2 ∧ Even z := by
  have hf := Int.floor_add_fract y
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  have hz : ∀ w : ℤ, |y - w| ≤ 1 / 2 → w = ⌊y⌋ ∨ w = ⌊y⌋ + 1 := by
    intro w hw
    obtain ⟨h2, h3⟩ := abs_le.1 hw
    have h4 : (w : ℝ) < ⌊y⌋ + 2 := by linarith
    have h5 : (⌊y⌋ : ℝ) - 1 < w := by linarith
    have h4' : w < ⌊y⌋ + 2 := by exact_mod_cast h4
    have h5' : ⌊y⌋ - 1 < w := by exact_mod_cast h5
    omega
  have hd0 : |y - (⌊y⌋ : ℤ)| = Int.fract y := by
    rw [show y - (⌊y⌋ : ℤ) = Int.fract y by linarith, abs_of_nonneg h0]
  have hd1 : |y - ((⌊y⌋ + 1 : ℤ) : ℝ)| = 1 - Int.fract y := by
    push_cast
    rw [abs_of_nonpos (by linarith)]; linarith
  unfold roundEven
  constructor
  · intro h
    split_ifs at h with h2 h3 h4 <;> subst h
    · left; rw [hd0]; exact h2
    · left; rw [hd1]; linarith
    · right; rw [hd0]; exact ⟨by linarith, h4⟩
    · right; rw [hd1]
      exact ⟨by linarith, by rw [Int.even_add_one]; exact h4⟩
  · intro h
    have hle : |y - z| ≤ 1 / 2 := by rcases h with h | h <;> linarith [h]
    rcases hz z hle with rfl | rfl
    · rw [hd0] at h
      rcases h with h | ⟨h, he⟩
      · rw [ite_eq_left h]
      · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left he]
    · rw [hd1] at h
      rcases h with h | ⟨h, he⟩
      · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
      · rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right (by rwa [Int.even_add_one] at he)]

/-! ## The five fixed-point sets -/

section Fixed

variable {q : ℝ}

/-- `A = 1 / (2 (1 - q))`. -/
noncomputable def tieRadius (q : ℝ) : ℝ := 1 / (2 * (1 - q))

/-- `R = ⌊A⌋`. -/
noncomputable def radiusAway (q : ℝ) : ℤ := ⌊tieRadius q⌋

open Classical in
/-- `E = R - 1` when `A = R` is odd and `E = R` otherwise. -/
noncomputable def radiusEven (q : ℝ) : ℤ :=
  radiusAway q - if tieRadius q = radiusAway q ∧ Odd (radiusAway q) then 1 else 0

/-- `N = ⌈A⌉ - 1`. -/
noncomputable def radiusUp (q : ℝ) : ℤ := ⌈tieRadius q⌉ - 1

/-- `J = ⌈1 / (1 - q)⌉ - 1`. -/
noncomputable def radiusFloor (q : ℝ) : ℤ := ⌈1 / (1 - q)⌉ - 1

theorem tieRadius_pos (hq : q < 1) : 0 < tieRadius q := by
  unfold tieRadius
  have : 0 < 1 - q := by linarith
  positivity

theorem radiusAway_nonneg (hq : q < 1) : 0 ≤ radiusAway q :=
  Int.floor_nonneg.2 (tieRadius_pos hq).le

theorem le_tieRadius_iff (hq : q < 1) (x : ℝ) : x ≤ tieRadius q ↔ (1 - q) * x ≤ 1 / 2 := by
  have : 0 < 1 - q := by linarith
  rw [tieRadius, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem lt_tieRadius_iff (hq : q < 1) (x : ℝ) : x < tieRadius q ↔ (1 - q) * x < 1 / 2 := by
  have : 0 < 1 - q := by linarith
  rw [tieRadius, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem le_radiusAway_iff (hq : q < 1) (x : ℤ) :
    x ≤ radiusAway q ↔ (1 - q) * x ≤ 1 / 2 := by
  rw [radiusAway, Int.le_floor, le_tieRadius_iff hq]

theorem le_radiusUp_iff (hq : q < 1) (x : ℤ) : x ≤ radiusUp q ↔ (1 - q) * x < 1 / 2 := by
  rw [radiusUp, Int.le_sub_one_iff, Int.lt_ceil, lt_tieRadius_iff hq]

theorem le_radiusFloor_iff (hq : q < 1) (x : ℤ) : x ≤ radiusFloor q ↔ (1 - q) * x < 1 := by
  have : 0 < 1 - q := by linarith
  rw [radiusFloor, Int.le_sub_one_iff, Int.lt_ceil, lt_div_iff₀ this, mul_comm]

/-- Membership in the tie-to-even interval. -/
theorem le_radiusEven_iff (hq : q < 1) (x : ℤ) :
    x ≤ radiusEven q ↔ (1 - q) * x < 1 / 2 ∨ (1 - q) * x = 1 / 2 ∧ Even x := by
  have hpos : 0 < 1 - q := by linarith
  have hle := le_radiusAway_iff hq x
  have hR : (radiusAway q : ℝ) ≤ tieRadius q := Int.floor_le _
  have hA : ∀ y : ℝ, (1 - q) * y = 1 / 2 ↔ y = tieRadius q := by
    intro y
    have hne : 2 * (1 - q) ≠ 0 := by positivity
    rw [tieRadius, eq_div_iff hne]
    constructor <;> intro h <;> linarith
  unfold radiusEven
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    constructor
    · intro hx'
      left
      have h3 : (x : ℝ) < tieRadius q := by rw [h1]; exact_mod_cast (by omega : x < radiusAway q)
      exact (lt_tieRadius_iff hq _).1 h3
    · rintro (h3 | ⟨h3, h4⟩)
      · have h5 := (lt_tieRadius_iff hq _).2 h3
        rw [h1] at h5
        have : x < radiusAway q := by exact_mod_cast h5
        omega
      · have h5 := (hA _).1 h3
        rw [h1] at h5
        have h6 : x = radiusAway q := by exact_mod_cast h5
        rw [h6] at h4
        exact absurd h4 (Int.not_even_iff_odd.2 h2)
  · rw [sub_zero, hle, le_iff_lt_or_eq]
    refine or_congr_right ⟨fun h3 => ⟨h3, ?_⟩, fun h3 => h3.1⟩
    by_contra hodd
    have h4 := (hA _).1 h3
    have h5 : x = radiusAway q := by
      apply le_antisymm (hle.2 h3.le)
      have : (radiusAway q : ℝ) ≤ x := by rw [h4]; exact hR
      exact_mod_cast this
    exact h ⟨by rw [← h4, h5], by rw [← h5]; exact Int.not_even_iff_odd.1 hodd⟩

/-- **Ties away from zero.** -/
theorem fixed_roundAway (hq0 : 0 < q) (hq : q < 1) :
    {x : ℤ | roundAway (q * x) = x} = Set.Icc (-radiusAway q) (radiusAway q) := by
  ext x
  rw [Set.mem_ofPred_eq, roundAway_eq_iff, Set.mem_Icc, neg_le, le_radiusAway_iff hq,
    le_radiusAway_iff hq]
  push_cast
  rcases le_or_gt 0 x with h | h
  · have hx : (0 : ℝ) ≤ x := by exact_mod_cast h
    have h1 : 0 ≤ q * x := by positivity
    have h2 : 0 ≤ (1 - q) * x := mul_nonneg (by linarith) hx
    constructor
    · rintro (⟨_, h3, h4⟩ | ⟨h3, _⟩)
      · constructor <;> linarith
      · linarith
    · rintro ⟨h3, h4⟩; left; exact ⟨h1, by linarith, by linarith⟩
  · have hx : (x : ℝ) < 0 := by exact_mod_cast h
    have h1 : q * x < 0 := mul_neg_of_pos_of_neg hq0 hx
    have h2 : (1 - q) * x < 0 := mul_neg_of_pos_of_neg (by linarith) hx
    constructor
    · rintro (⟨h3, _⟩ | ⟨_, h3, h4⟩)
      · linarith
      · constructor <;> linarith
    · rintro ⟨h3, h4⟩; right; exact ⟨h1, by linarith, by linarith⟩

/-- **Ties to even.** -/
theorem fixed_roundEven (hq : q < 1) :
    {x : ℤ | roundEven (q * x) = x} = Set.Icc (-radiusEven q) (radiusEven q) := by
  have hR := radiusAway_nonneg hq
  have hE : 0 ≤ radiusEven q := (le_radiusEven_iff hq 0).2 (Or.inl (by simp))
  ext x
  rw [Set.mem_ofPred_eq, roundEven_eq_iff, Set.mem_Icc, ← abs_le,
    le_radiusEven_iff hq, even_abs]
  have : |q * x - x| = (1 - q) * ((|x| : ℤ) : ℝ) := by
    rw [show q * x - x = -((1 - q) * x) by ring, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < 1 - q)]
    push_cast; rfl
  rw [this]

/-- **Ties toward `+∞`.** -/
theorem fixed_roundUp (hq : q < 1) :
    {x : ℤ | roundUp (q * x) = x} = Set.Icc (-radiusUp q) (radiusAway q) := by
  ext x
  rw [Set.mem_ofPred_eq, roundUp, Int.floor_eq_iff, Set.mem_Icc, neg_le, le_radiusUp_iff hq,
    le_radiusAway_iff hq]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- **Rounding toward zero.** -/
theorem fixed_truncZ (hq0 : 0 < q) (hq : q < 1) : {x : ℤ | truncZ (q * x) = x} = {0} := by
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    unfold truncZ at h
    split_ifs at h with h1
    · have hx : 0 ≤ (x : ℝ) := nonneg_of_mul_nonneg_right h1 hq0
      have h2 := (Int.floor_eq_iff.1 h).1
      have h3 : (x : ℝ) ≤ 0 := by nlinarith
      exact_mod_cast le_antisymm h3 hx
    · push Not at h1
      have h2 := (Int.ceil_eq_iff.1 h).2
      have hx : (x : ℝ) < 0 := by
        by_contra hx; push Not at hx; exact absurd h1 (not_lt.2 (by positivity))
      nlinarith
  · rintro rfl; simp [truncZ]

/-- **Floor.** -/
theorem fixed_floor (hq : q < 1) :
    {x : ℤ | ⌊q * (x : ℝ)⌋ = x} = Set.Icc (-radiusFloor q) 0 := by
  have hpos : 0 < 1 - q := by linarith
  ext x
  rw [Set.mem_ofPred_eq, Int.floor_eq_iff, Set.mem_Icc, neg_le, le_radiusFloor_iff hq]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    have h3 : (x : ℝ) ≤ 0 := by nlinarith
    exact_mod_cast h3
  · rintro ⟨h1, h2⟩
    have h3 : (x : ℝ) ≤ 0 := by exact_mod_cast h2
    constructor <;> nlinarith

/-- The number of fixed points for ties away from zero is `2 R + 1`. -/
theorem ncard_fixed_roundAway (hq0 : 0 < q) (hq : q < 1) :
    ({x : ℤ | roundAway (q * x) = x}.ncard : ℤ) = 2 * radiusAway q + 1 := by
  have := radiusAway_nonneg hq
  rw [fixed_roundAway hq0 hq, ← coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  omega

end Fixed

/-! ### The factor `4 / 5` -/

theorem tieRadius_four_fifths : tieRadius (4 / 5) = 5 / 2 := by norm_num [tieRadius]

theorem radii_four_fifths : radiusAway (4 / 5) = 2 ∧ radiusEven (4 / 5) = 2 ∧
    radiusUp (4 / 5) = 2 ∧ radiusFloor (4 / 5) = 4 := by
  have h1 : radiusAway (4 / 5) = 2 := by
    rw [radiusAway, tieRadius_four_fifths, Int.floor_eq_iff]; norm_num
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [radiusEven, h1, tieRadius_four_fifths, ite_eq_right (by norm_num)]; norm_num
  · rw [radiusUp, tieRadius_four_fifths, show ⌈(5 / 2 : ℝ)⌉ = 3 by
      rw [Int.ceil_eq_iff]; norm_num]
    norm_num
  · rw [radiusFloor, show ⌈1 / (1 - 4 / 5 : ℝ)⌉ = 5 by rw [Int.ceil_eq_iff]; norm_num]
    norm_num

/-- At `q = 4 / 5` the three nearest rules fix exactly `-2, -1, 0, 1, 2`. -/
theorem fixed_four_fifths :
    {x : ℤ | roundAway (4 / 5 * x) = x} = Set.Icc (-2) 2 ∧
    {x : ℤ | roundEven (4 / 5 * x) = x} = Set.Icc (-2) 2 ∧
    {x : ℤ | roundUp (4 / 5 * x) = x} = Set.Icc (-2) 2 ∧
    {x : ℤ | truncZ (4 / 5 * x) = x} = {0} ∧
    {x : ℤ | ⌊(4 / 5 : ℝ) * x⌋ = x} = Set.Icc (-4) 0 ∧ (Set.Icc (-2 : ℤ) 2).ncard = 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := radii_four_fifths
  refine ⟨?_, ?_, ?_, fixed_truncZ (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [fixed_roundAway (by norm_num) (by norm_num), h1]
  · rw [fixed_roundEven (by norm_num), h2]
  · rw [fixed_roundUp (by norm_num), h1, h3]
  · rw [fixed_floor (by norm_num), h4]
  · rw [← coe_Icc, Set.ncard_coe_finset]; decide

/-- **Control.** The symmetric count `2 R + 1` fails for ties toward `+∞`. At `q = 1 / 2` the fixed
points are `0` and `1`, while `2 R + 1 = 3`. -/
theorem roundUp_not_symmetric :
    {x : ℤ | roundUp (1 / 2 * x) = x} = Set.Icc 0 1 ∧
      ({x : ℤ | roundUp (1 / 2 * x) = x}.ncard : ℤ) ≠ 2 * radiusAway (1 / 2) + 1 := by
  have hA : tieRadius (1 / 2) = 1 := by norm_num [tieRadius]
  have h1 : radiusAway (1 / 2) = 1 := by rw [radiusAway, hA]; simp
  have h2 : radiusUp (1 / 2) = 0 := by rw [radiusUp, hA]; simp
  have h3 : {x : ℤ | roundUp (1 / 2 * x) = x} = Set.Icc 0 1 := by
    rw [fixed_roundUp (by norm_num), h1, h2, neg_zero]
  refine ⟨h3, ?_⟩
  rw [h3, h1, ← coe_Icc, Set.ncard_coe_finset]
  decide

/-! ## Unbiased stochastic rounding -/

section Stochastic

variable {q : ℝ}

/-- The two-point law with weight `p` on `true`. -/
noncomputable def coin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by simpa using h0) (by simpa using h1)]
    simp)

/-- One step. The integer `⌊q x⌋ + 1` has probability equal to the fractional part of `q x`, and
`⌊q x⌋` has the remaining probability. -/
noncomputable def stochStep (q : ℝ) (x : ℤ) : PMF ℤ :=
  (coin (Int.fract (q * x)) (Int.fract_nonneg _) (Int.fract_lt_one _).le).map fun b =>
    if b then ⌊q * x⌋ + 1 else ⌊q * x⌋

/-- The law after `t` independent steps. -/
noncomputable def stochLaw (q : ℝ) : ℕ → ℤ → PMF ℤ
  | 0, x => PMF.pure x
  | t + 1, x => (stochStep q x).bind (stochLaw q t)

/-- The probability of being nonzero after `t` steps. -/
noncomputable def survival (q : ℝ) (t : ℕ) (x : ℤ) : ENNReal := (stochLaw q t x).toMeasure {0}ᶜ

theorem survival_zero (x : ℤ) : survival q 0 x = if x = 0 then 0 else 1 := by
  rw [survival, PMF.toMeasure_apply_eq_toOuterMeasure, stochLaw, PMF.toOuterMeasure_pure_apply]
  by_cases h : x = 0 <;> simp [h]

theorem survival_succ (t : ℕ) (x : ℤ) : survival q (t + 1) x =
    ENNReal.ofReal (Int.fract (q * x)) * survival q t (⌊q * x⌋ + 1) +
      ENNReal.ofReal (1 - Int.fract (q * x)) * survival q t ⌊q * x⌋ := by
  simp only [survival, PMF.toMeasure_apply_eq_toOuterMeasure]
  rw [stochLaw, stochStep, PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    Fintype.sum_bool]
  simp [coin]

/-- The mean of the absolute value contracts by the factor `q`. -/
theorem abs_mean (hq0 : 0 < q) (x : ℤ) :
    Int.fract (q * x) * |((⌊q * (x : ℝ)⌋ + 1 : ℤ) : ℝ)| +
      (1 - Int.fract (q * x)) * |((⌊q * (x : ℝ)⌋ : ℤ) : ℝ)| = q * |(x : ℝ)| := by
  have h := Int.floor_add_fract (q * (x : ℝ))
  have h0 := Int.fract_nonneg (q * (x : ℝ))
  have h1 := Int.fract_lt_one (q * (x : ℝ))
  rw [← abs_of_pos hq0, ← abs_mul, abs_of_pos hq0]
  rcases le_or_gt 0 (q * (x : ℝ)) with hx | hx
  · have h2 : (0 : ℝ) ≤ ⌊q * (x : ℝ)⌋ := by exact_mod_cast Int.floor_nonneg.2 hx
    rw [abs_of_nonneg hx, abs_of_nonneg h2, abs_of_nonneg (by push_cast; linarith)]
    push_cast
    linear_combination h
  · have h2 : ⌊q * (x : ℝ)⌋ < 0 := Int.floor_lt.2 (by simpa using hx)
    have h3 : ((⌊q * (x : ℝ)⌋ + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : ⌊q * (x : ℝ)⌋ + 1 ≤ 0)
    have h4 : (⌊q * (x : ℝ)⌋ : ℝ) ≤ 0 := by exact_mod_cast h2.le
    rw [abs_of_neg hx, abs_of_nonpos h4, abs_of_nonpos h3]
    push_cast
    linear_combination -h

/-- **Tail bound.** `Pr (X_t ≠ 0) ≤ q ^ t * |X_0|`. -/
theorem survival_le (hq0 : 0 < q) (t : ℕ) (x : ℤ) :
    survival q t x ≤ ENNReal.ofReal (q ^ t * |(x : ℝ)|) := by
  induction t generalizing x with
  | zero =>
    rw [survival_zero, pow_zero, one_mul]
    split_ifs with h
    · exact zero_le
    · rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      exact_mod_cast Int.one_le_abs h
  | succ t ih =>
    have h0 := Int.fract_nonneg (q * (x : ℝ))
    have h1 : 0 ≤ 1 - Int.fract (q * (x : ℝ)) := by linarith [Int.fract_lt_one (q * (x : ℝ))]
    rw [survival_succ]
    calc _ ≤ ENNReal.ofReal (Int.fract (q * x)) *
          ENNReal.ofReal (q ^ t * |((⌊q * (x : ℝ)⌋ + 1 : ℤ) : ℝ)|) +
          ENNReal.ofReal (1 - Int.fract (q * x)) *
          ENNReal.ofReal (q ^ t * |((⌊q * (x : ℝ)⌋ : ℤ) : ℝ)|) := by
            gcongr <;> exact ih _
      _ = ENNReal.ofReal (q ^ (t + 1) * |(x : ℝ)|) := by
          rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h1,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          have := abs_mean hq0 x
          rw [pow_succ, mul_assoc, ← this]; ring

theorem survival_at_zero (hq0 : 0 < q) (t : ℕ) : survival q t 0 = 0 := by
  have := survival_le hq0 t 0
  simpa using this

/-- **Equality at `|X_0| = 1`.** -/
theorem survival_unit (hq0 : 0 < q) (hq : q < 1) (t : ℕ) (x : ℤ) (hx : |x| = 1) :
    survival q t x = ENNReal.ofReal (q ^ t) := by
  induction t with
  | zero =>
    have : x ≠ 0 := by rintro rfl; simp at hx
    simp [survival_zero, this]
  | succ t ih =>
    rw [survival_succ]
    rcases (abs_eq zero_le_one).1 hx with rfl | rfl
    · have h1 : ⌊q * ((1 : ℤ) : ℝ)⌋ = 0 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have h2 : Int.fract (q * ((1 : ℤ) : ℝ)) = q := by
        rw [Int.fract, h1]; push_cast; ring
      rw [h1, h2, survival_at_zero hq0, mul_zero, add_zero, zero_add, ih,
        ← ENNReal.ofReal_mul hq0.le, pow_succ, mul_comm]
    · have h1 : ⌊q * ((-1 : ℤ) : ℝ)⌋ = -1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have h2 : Int.fract (q * ((-1 : ℤ) : ℝ)) = 1 - q := by
        rw [Int.fract, h1]; push_cast; ring
      rw [h1, h2, neg_add_cancel, survival_at_zero hq0, mul_zero, zero_add, sub_sub_cancel, ih,
        ← ENNReal.ofReal_mul hq0.le, pow_succ, mul_comm]

/-- From every nonzero start the process is nonzero with positive probability at every time. -/
theorem survival_pos (hq0 : 0 < q) (t : ℕ) (x : ℤ) (hx : x ≠ 0) : 0 < survival q t x := by
  induction t generalizing x with
  | zero => simp [survival_zero, hx]
  | succ t ih =>
    rw [survival_succ]
    have h := Int.floor_add_fract (q * (x : ℝ))
    have h0 := Int.fract_nonneg (q * (x : ℝ))
    have h1 := Int.fract_lt_one (q * (x : ℝ))
    rcases lt_or_gt_of_ne hx with hx | hx
    · have h2 : q * (x : ℝ) < 0 := mul_neg_of_pos_of_neg hq0 (by exact_mod_cast hx)
      have h3 : ⌊q * (x : ℝ)⌋ < 0 := Int.floor_lt.2 (by simpa using h2)
      refine lt_of_lt_of_le ?_ le_add_self
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' (ih _ h3.ne).ne'
    · have h2 : 0 < q * (x : ℝ) := mul_pos hq0 (by exact_mod_cast hx)
      have h3 : 0 ≤ ⌊q * (x : ℝ)⌋ := Int.floor_nonneg.2 h2.le
      rcases h0.eq_or_lt with h4 | h4
      · have h5 : ⌊q * (x : ℝ)⌋ ≠ 0 := by
          intro h5; rw [h5, ← h4, Int.cast_zero, add_zero] at h; linarith
        refine lt_of_lt_of_le ?_ le_add_self
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' (ih _ h5).ne'
      · refine lt_of_lt_of_le ?_ le_self_add
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 h4).ne' (ih _ (by omega)).ne'

/-- **Control.** No finite time bounds the absorption of any nonzero start. -/
theorem no_finite_deadline (hq0 : 0 < q) (x : ℤ) (hx : x ≠ 0) : ¬∃ t, survival q t x = 0 := by
  rintro ⟨t, ht⟩
  exact (survival_pos hq0 t x hx).ne' ht

/-- The probability of being nonzero tends to zero. -/
theorem survival_tendsto (hq0 : 0 < q) (hq : q < 1) (x : ℤ) :
    Filter.Tendsto (fun t => survival q t x) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℕ => ENNReal.ofReal (q ^ t * |(x : ℝ)|)) Filter.atTop
      (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq).mul_const |(x : ℝ)|
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun t => survival_le hq0 t x

end Stochastic

end ContractingMemory
