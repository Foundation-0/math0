/-!
Ozaki symmetric `AAᵀ` trichotomy at the Buckmaster stage-13 front.

Pure `Init`, Lean 4.37.1. The three schedules at `n = 152642`, `β = 17` are not the same
bound: a saturated slice dot sits under `2^52`, concat-fusion of a cross pair
(`2n` entries) sits under `2^53`, and sum-first pairing (`n · (2^{β+1}-2)^2`)
exceeds `2^53`.
-/

namespace OzakiSymmetricTrichotomy

def sliceMag (β : Nat) : Nat := 2 ^ β - 1

def oneSlice (n β : Nat) : Nat := n * sliceMag β ^ 2

def concatSlice (n β : Nat) : Nat := 2 * oneSlice n β

/-- Two saturated slices added before the product. The entry bound is `2·(2^β-1)`. -/
def sumFirst (n β : Nat) : Nat := n * (2 ^ (β + 1) - 2) ^ 2

def stageN : Nat := 152642
def stageBeta : Nat := 17
def stageSlices : Nat := 6
def pow52 : Nat := 2 ^ 52
def pow53 : Nat := 2 ^ 53
def fp64ExactMax : Nat := 2 ^ 53 - 1

theorem pow_two (a : Nat) : a ^ 2 = a * a := by
  rw [show (2 : Nat) = 1 + 1 from rfl, Nat.pow_add, Nat.pow_one]

theorem sliceMag_lt_pow (β : Nat) : sliceMag β < 2 ^ β := by
  unfold sliceMag
  exact Nat.pred_lt (Nat.ne_of_gt (Nat.two_pow_pos β))

theorem sliceMag_pos {β : Nat} (hβ : 1 ≤ β) : 0 < sliceMag β := by
  have h2 : (2 : Nat) ^ 1 ≤ 2 ^ β := Nat.pow_le_pow_right (by decide) hβ
  have : 2 ≤ 2 ^ β := by simpa using h2
  unfold sliceMag
  omega

theorem sq_lt_of_lt_pos {a b : Nat} (h : a < b) (ha : 0 < a) : a ^ 2 < b ^ 2 := by
  have hb : 0 < b := Nat.lt_trans ha h
  have h1 : a * a < b * a := Nat.mul_lt_mul_of_pos_right h ha
  have h2 : b * a < b * b := Nat.mul_lt_mul_of_pos_left h hb
  rw [pow_two, pow_two]
  exact Nat.lt_trans h1 h2

theorem pow_sq_shift (β : Nat) : (2 ^ β) ^ 2 = 2 ^ (2 * β) := by
  rw [← Nat.pow_mul, Nat.mul_comm]

/-- A single slice dot is strictly inside the power-of-two envelope. -/
theorem oneSlice_lt_loose {n β : Nat} (hn : 1 ≤ n) (hβ : 1 ≤ β) :
    oneSlice n β < n * 2 ^ (2 * β) := by
  unfold oneSlice
  have hsq : sliceMag β ^ 2 < (2 ^ β) ^ 2 :=
    sq_lt_of_lt_pos (sliceMag_lt_pow β) (sliceMag_pos hβ)
  rw [pow_sq_shift] at hsq
  exact Nat.mul_lt_mul_of_pos_left hsq hn

theorem two_pow_succ_sub (β : Nat) :
    2 ^ (β + 1) - 2 = 2 * (2 ^ β - 1) := by
  have hpow : 2 ^ (β + 1) = 2 * 2 ^ β := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hle : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hdist : 2 * (2 ^ β - 1) = 2 * 2 ^ β - 2 := by
    rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- Sum-first pairing is exactly four times the saturated one-slice dot. -/
theorem sumFirst_eq_four (n β : Nat) : sumFirst n β = 4 * oneSlice n β := by
  unfold sumFirst oneSlice sliceMag
  have hlin : 2 ^ (β + 1) - 2 = 2 * (2 ^ β - 1) := two_pow_succ_sub β
  have hsq : (2 * (2 ^ β - 1)) ^ 2 = 4 * (2 ^ β - 1) ^ 2 := by
    rw [Nat.mul_pow, show (2 : Nat) ^ 2 = 4 by decide]
  rw [hlin, hsq]
  exact Nat.mul_left_comm n 4 ((2 ^ β - 1) ^ 2)

/-- Symmetric `AAᵀ` launches the upper triangle; asymmetric `AB` launches the square. -/
theorem triangle_lt_square {s : Nat} (hs : 2 ≤ s) :
    s * (s + 1) / 2 < s * s := by
  have hs0 : 0 < s := Nat.lt_of_lt_of_le (by decide) hs
  have hcmp : s + 1 < 2 * s := by omega
  have hmul : s * (s + 1) < s * (2 * s) := Nat.mul_lt_mul_of_pos_left hcmp hs0
  have hre : s * (2 * s) = 2 * (s * s) := by ac_rfl
  have : s * (s + 1) < 2 * (s * s) := by rwa [hre] at hmul
  exact Nat.div_lt_of_lt_mul this

theorem stage_pow_bracket : 2 ^ 17 ≤ stageN ∧ stageN < 2 ^ 18 := by
  decide

theorem stage_log2 : Nat.log2 stageN = 17 := by
  decide

theorem stage_oneSlice_value : oneSlice stageN stageBeta = 2622329577952322 := by
  decide

theorem stage_oneSlice_lt_pow52 : oneSlice stageN stageBeta < pow52 := by
  decide

theorem pow52_lt_pow53 : pow52 < pow53 := by
  decide

theorem stage_oneSlice_headroom :
    pow52 - oneSlice stageN stageBeta = 1881270049418174 := by
  decide

theorem stage_concat_value : concatSlice stageN stageBeta = 5244659155904644 := by
  decide

theorem stage_concat_lt_pow53 : concatSlice stageN stageBeta < pow53 := by
  decide

theorem stage_concat_slack :
    pow53 - concatSlice stageN stageBeta = 3762540098836348 := by
  decide

theorem stage_sumFirst_value : sumFirst stageN stageBeta = 10489318311809288 := by
  decide

theorem stage_sumFirst_gt_pow53 : pow53 < sumFirst stageN stageBeta := by
  decide

theorem stage_excess_over_pow53 :
    sumFirst stageN stageBeta - pow53 = 1482119057068296 := by
  decide

theorem stage_excess_over_exactMax :
    sumFirst stageN stageBeta - fp64ExactMax = 1482119057068297 := by
  decide

theorem stage_excesses_differ_by_one :
    (sumFirst stageN stageBeta - fp64ExactMax) - (sumFirst stageN stageBeta - pow53) = 1 := by
  decide

theorem stage_paired_nmax :
    131074 * (2 ^ 18 - 2) ^ 2 ≤ fp64ExactMax ∧
      fp64ExactMax < 131075 * (2 ^ 18 - 2) ^ 2 := by
  decide

theorem stage_triangle_counts :
    stageSlices * (stageSlices + 1) / 2 = 21 ∧ stageSlices * stageSlices = 36 := by
  decide

theorem stage_savings_twelve_sevenths : 36 * 7 = 21 * 12 := by
  decide

def symDet (a b c : Int) : Int := a * c - b * b

/-- Leading entry `2^52+1`, off-diagonal `2^52`, corner `2^52`. Both Sylvester minors are positive. -/
theorem witness_det_pos :
    symDet ((2 : Int) ^ 52 + 1) (2 ^ 52) (2 ^ 52) = (2 : Int) ^ 52 := by
  decide

/-- One ULP down on the corner (`ULP = 1` on `[2^52, 2^53)`) makes the determinant `-1`. -/
theorem witness_det_neg :
    symDet ((2 : Int) ^ 52 + 1) (2 ^ 52) ((2 : Int) ^ 52 - 1) = -1 := by
  decide

theorem witness_leading_pos : (0 : Int) < (2 : Int) ^ 52 + 1 := by
  decide

/-- On `[2^52, 2^53)` the binary64 unit in the last place is `1`, so `2^52 - 1` is one ULP down. -/
theorem witness_corner_one_ulp :
    (2 : Nat) ^ 52 - (2 ^ 52 - 1) = 2 ^ (52 - 52) ∧
      2 ^ (52 - 52) = 1 ∧ 2 ^ 52 < 2 ^ 53 := by
  decide

def dotExact : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotExact xs ys

def eightXs : List Int :=
  [2 ^ 27, 2 ^ 27, 1, 1, 1, 2 ^ 27, 2 ^ 27, 1]

def eightYs : List Int :=
  [2 ^ 27, 2 ^ 27, -1, -1, -1, -(2 ^ 27), -(2 ^ 27), 1]

theorem eight_exact_sum : dotExact eightXs eightYs = -2 := by
  decide

theorem natAbs_dvd_of_int_dvd {m : Nat} {z : Int} (h : (m : Int) ∣ z) : m ∣ z.natAbs := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k.natAbs, ?_⟩
  rw [hk, Int.natAbs_mul, Int.natAbs_natCast]

theorem int_dvd_of_natAbs_dvd {d : Nat} {z : Int} (h : d ∣ z.natAbs) : (d : Int) ∣ z := by
  obtain ⟨t, ht⟩ := h
  rcases Int.natAbs_eq z with hz | hz
  · exact ⟨(t : Int), by rw [hz, ht]; simp⟩
  · exact ⟨-((t : Int)), by rw [hz, ht, Int.natCast_mul, Int.neg_mul_eq_mul_neg]⟩

/-- Coprime moduli: agreement modulo each factor is agreement modulo the product. -/
theorem crt_two {m n : Nat} (hcop : Nat.Coprime m n) {x y : Int}
    (hm : (m : Int) ∣ x - y) (hn : (n : Int) ∣ x - y) :
    ((m * n : Nat) : Int) ∣ x - y := by
  apply int_dvd_of_natAbs_dvd
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
    (natAbs_dvd_of_int_dvd hm) (natAbs_dvd_of_int_dvd hn)

theorem abs_sum_lt_of_half {P : Nat} {x y : Int}
    (hx : x.natAbs * 2 < P) (hy : y.natAbs * 2 < P) :
    x.natAbs + y.natAbs < P := by
  omega

/-- `|x| < P/2` and `|y| < P/2` plus congruence modulo `P` force `x = y`. -/
theorem centered_unique {P : Nat} {x y : Int}
    (hx : x.natAbs * 2 < P) (hy : y.natAbs * 2 < P)
    (hmod : (P : Int) ∣ x - y) : x = y := by
  obtain ⟨k, hk⟩ := hmod
  have habs : (x - y).natAbs = P * k.natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hlt : (x - y).natAbs < P :=
    Nat.lt_of_le_of_lt (Int.natAbs_sub_le x y) (abs_sum_lt_of_half hx hy)
  have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  have hk0 : k.natAbs = 0 := by
    have : k.natAbs < 1 := (Nat.mul_lt_mul_left hP).1 (by
      simpa [habs, Nat.mul_one] using hlt)
    omega
  have hkz : k = 0 := Int.natAbs_eq_zero.1 hk0
  have hsub : x - y = 0 := by simpa [hkz] using hk
  exact Int.eq_of_sub_eq_zero hsub

/-! Loose power-of-two envelopes. At stage 13 both `n·2^{2β}` and `2n·2^{2β}` fit.
The schedule that overflows is sum-first, which is four one-slice dots, not two. -/

theorem two_pow_split {e k : Nat} (hk : k ≤ e) : 2 ^ e = 2 ^ k * 2 ^ (e - k) := by
  have hsum : k + (e - k) = e := Nat.add_sub_of_le hk
  have hpow : 2 ^ (k + (e - k)) = 2 ^ k * 2 ^ (e - k) := Nat.pow_add 2 k (e - k)
  rw [← hpow]
  exact (congrArg (fun n => 2 ^ n) hsum).symm

theorem mul_two_pow_le_iff {n e k : Nat} (hk : k ≤ e) :
    n * 2 ^ k ≤ 2 ^ e ↔ n ≤ 2 ^ (e - k) := by
  rw [two_pow_split hk, Nat.mul_comm n (2 ^ k)]
  exact Nat.mul_le_mul_left_iff (Nat.two_pow_pos k)

theorem mul_two_pow_gt_iff {n e k : Nat} (hk : k ≤ e) :
    2 ^ e < n * 2 ^ k ↔ 2 ^ (e - k) < n := by
  rw [two_pow_split hk, Nat.mul_comm n (2 ^ k)]
  exact Nat.mul_lt_mul_left (Nat.two_pow_pos k)

theorem two_mul_shift (n k : Nat) : 2 * n * 2 ^ k = n * 2 ^ (k + 1) := by
  have h : 2 * 2 ^ k = 2 ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  calc
    2 * n * 2 ^ k = n * 2 * 2 ^ k := by ac_rfl
    _ = n * (2 * 2 ^ k) := by rw [Nat.mul_assoc]
    _ = n * 2 ^ (k + 1) := by rw [h]

theorem double_loose_gt_iff {n β : Nat} (hβ : 2 * β + 1 ≤ 53) :
    pow53 < 2 * n * 2 ^ (2 * β) ↔ 2 ^ (52 - 2 * β) < n := by
  unfold pow53
  rw [two_mul_shift]
  have hexp : 53 - (2 * β + 1) = 52 - 2 * β := by omega
  rw [← hexp]
  exact mul_two_pow_gt_iff hβ

theorem stage_loose_envelopes_fit :
    stageN * 2 ^ (2 * stageBeta) < pow52 ∧
      2 * stageN * 2 ^ (2 * stageBeta) < pow53 ∧
      stageN ≤ 2 ^ (52 - 2 * stageBeta) := by
  decide

theorem stage13_trichotomy :
    oneSlice stageN stageBeta < pow52 ∧
      pow52 < pow53 ∧
      concatSlice stageN stageBeta < pow53 ∧
      pow53 < sumFirst stageN stageBeta :=
  ⟨stage_oneSlice_lt_pow52, pow52_lt_pow53, stage_concat_lt_pow53, stage_sumFirst_gt_pow53⟩

/-! `ceil(log2 n) = floor(log2 (n-1)) + 1` whenever `n` is not a power of two. -/

def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

theorem log2_pred_of_gt_pow (n : Nat) (hn : 2 ≤ n) (hgt : 2 ^ n.log2 < n) :
    (n - 1).log2 = n.log2 := by
  have hn0 : n ≠ 0 := by omega
  have hspec := (Nat.log2_eq_iff hn0).mp rfl
  have hlo : 2 ^ n.log2 ≤ n - 1 := Nat.le_sub_one_of_lt hgt
  have hhi : n - 1 < 2 ^ (n.log2 + 1) := Nat.lt_of_le_of_lt (Nat.sub_le n 1) hspec.2
  have hpred0 : n - 1 ≠ 0 := by omega
  exact (Nat.log2_eq_iff hpred0).mpr ⟨hlo, hhi⟩

theorem ceilLog2_of_gt_pow {n : Nat} (hn : 2 ≤ n) (hgt : 2 ^ n.log2 < n) :
    ceilLog2 n = n.log2 + 1 := by
  unfold ceilLog2
  rw [ite_eq_right (by omega : ¬ n ≤ 1), log2_pred_of_gt_pow n hn hgt]

theorem stage_ceil_beta :
    ceilLog2 stageN = Nat.log2 stageN + 1 ∧
      ceilLog2 stageN = 18 ∧
      (53 - ceilLog2 stageN) / 2 = stageBeta := by
  have hgt : 2 ^ stageN.log2 < stageN := by
    rw [stage_log2]
    decide
  have hceil : ceilLog2 stageN = stageN.log2 + 1 :=
    ceilLog2_of_gt_pow (by decide) hgt
  refine ⟨hceil, ?_, ?_⟩
  · rw [stage_log2] at hceil
    exact hceil
  · rw [stage_log2] at hceil
    rw [hceil]
    decide

def treeN : Nat := 70568

theorem tree_schedule :
    Nat.log2 treeN = 16 ∧
      2 ^ 16 ≤ treeN ∧ treeN < 2 ^ 17 ∧
      ceilLog2 treeN = 17 ∧
      (53 - ceilLog2 treeN) / 2 = 18 ∧
      oneSlice treeN 18 ≤ fp64ExactMax ∧
      pow53 < sumFirst treeN 18 ∧
      32768 * (2 ^ 19 - 2) ^ 2 ≤ fp64ExactMax ∧
      fp64ExactMax < 32769 * (2 ^ 19 - 2) ^ 2 := by
  decide

theorem beta16_sumFirst_fits : sumFirst stageN 16 ≤ fp64ExactMax := by
  decide

theorem width_cover :
    stageSlices * stageBeta = 102 ∧
      stageSlices * stageBeta < 106 ∧
      106 ≤ 7 * stageBeta ∧
      7 * 7 = 49 ∧
      7 * (7 + 1) / 2 = 28 ∧
      6 * 16 < 102 ∧
      102 ≤ 7 * 16 ∧
      7 * 16 = 112 := by
  decide

theorem concat_shape :
    2 * stageN = 305284 ∧
      2 ^ 18 ≤ 2 * stageN ∧ 2 * stageN < 2 ^ 19 ∧
      ceilLog2 (2 * stageN) = 19 ∧
      (53 - ceilLog2 (2 * stageN)) / 2 = stageBeta ∧
      stageSlices * (stageSlices + 1) / 2 = 21 ∧
      21 - stageSlices = 15 ∧
      stageSlices + 2 * (21 - stageSlices) = stageSlices * stageSlices := by
  decide

theorem two_dvd_mul_succ (s : Nat) : 2 ∣ s * (s + 1) := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
    refine ⟨t * (s + 1), ?_⟩
    rw [ht, Nat.mul_assoc]
  · have h1 : (s + 1) % 2 = 0 := by omega
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h1
    refine ⟨s * t, ?_⟩
    rw [ht]
    exact Nat.mul_left_comm s 2 t

/-- Square count over triangle count is `2s/(s+1)`, as an integer cross-multiplication. -/
theorem dgemm_ratio (s : Nat) :
    (s * (s + 1) / 2) * (2 * s) = s * s * (s + 1) := by
  calc
    s * (s + 1) / 2 * (2 * s) = s * (s + 1) / 2 * 2 * s := by
      rw [← Nat.mul_assoc]
    _ = s * (s + 1) * s := by rw [Nat.div_mul_cancel (two_dvd_mul_succ s)]
    _ = s * s * (s + 1) := by ac_rfl

theorem symDet_ulptrip (a : Int) : symDet (a + 1) a a = a := by
  unfold symDet
  have hmul : (a + 1) * a = a * a + a := by
    rw [Int.add_mul, Int.one_mul, Int.add_comm]
  rw [hmul, Int.add_comm (a * a) a]
  exact Int.add_sub_cancel a (a * a)

theorem symDet_ulpflip (a : Int) : symDet (a + 1) a (a - 1) = -1 := by
  unfold symDet
  have hmul : (a + 1) * (a - 1) = a * a - 1 := by
    have hstep : a * (a - 1) = a * a - a := by
      rw [Int.mul_sub, Int.mul_one]
    calc
      (a + 1) * (a - 1) = a * (a - 1) + 1 * (a - 1) := by rw [Int.add_mul]
      _ = a * (a - 1) + (a - 1) := by rw [Int.one_mul]
      _ = (a * a - a) + (a - 1) := by rw [hstep]
      _ = (a * a + -a) + (a + -1) := by rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      _ = a * a + (-a + (a + -1)) := by rw [Int.add_assoc (a * a) (-a) (a + -1)]
      _ = a * a + ((-a + a) + -1) := by rw [← Int.add_assoc (-a) a (-1)]
      _ = a * a + (0 + -1) := by rw [Int.add_left_neg]
      _ = a * a + -1 := by rw [Int.zero_add]
      _ = a * a - 1 := by rw [← Int.sub_eq_add_neg]
  have hsub : a * a - 1 - a * a = -1 := by
    calc
      a * a - 1 - a * a = (a * a + -1) + -(a * a) := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      _ = (-1 + a * a) + -(a * a) := by rw [Int.add_comm (a * a) (-1)]
      _ = -1 + (a * a + -(a * a)) := by rw [← Int.add_assoc]
      _ = -1 + 0 := by rw [Int.add_right_neg]
      _ = -1 := by rw [Int.add_zero]
  rw [hmul]
  exact hsub

/-- Round a nonnegative integer to the nearest binary64 integer, ties to even. -/
def roundNearestEvenNat (z : Nat) : Nat :=
  if z ≤ 2 ^ 53 then
    z
  else
    let k := z.log2
    let u := 2 ^ (k - 52)
    let q := z / u
    let r := z % u
    let half := u / 2
    if r < half then
      q * u
    else if half < r then
      (q + 1) * u
    else if q % 2 = 0 then
      q * u
    else
      (q + 1) * u

def roundNearestEvenInt : Int → Int
  | Int.ofNat n => Int.ofNat (roundNearestEvenNat n)
  | Int.negSucc n => -(Int.ofNat (roundNearestEvenNat (n + 1)))

def fp64Dot : List Int → List Int → Int → Int
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, y :: ys, acc => fp64Dot xs ys (roundNearestEvenInt (acc + x * y))

theorem round_just_below_pow55 :
    roundNearestEvenNat (2 ^ 55 - 1) = 2 ^ 55 ∧
      roundNearestEvenNat (2 ^ 55 + 3) = 2 ^ 55 ∧
      roundNearestEvenNat (2 ^ 54) = 2 ^ 54 ∧
      roundNearestEvenNat (2 ^ 55) = 2 ^ 55 := by
  decide

theorem eight_sign_flip :
    dotExact eightXs eightYs < 0 ∧ fp64Dot eightXs eightYs 0 = 1 := by
  decide

def sixXs : List Int :=
  [2 ^ 27, 2 ^ 27, 1, 2 ^ 27, 2 ^ 27, 1]

def sixYs : List Int :=
  [2 ^ 27, 2 ^ 27, 3, -(2 ^ 27), -(2 ^ 27), -1]

theorem six_sign_flip :
    dotExact sixXs sixYs = 2 ∧ fp64Dot sixXs sixYs 0 = -1 := by
  decide

theorem bezout_of_coprime {m n : Nat} (h : Nat.Coprime m n) :
    ∃ a b : Int, (m : Int) * a + (n : Int) * b = 1 := by
  refine ⟨(Nat.extendedGcd m n).coeffA, (Nat.extendedGcd m n).coeffB, ?_⟩
  have hbez := Nat.extendedGcd_bezout m n
  rw [h.gcd_eq_one] at hbez
  exact hbez.symm

theorem crt_three {a b c : Nat}
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    {x y : Int}
    (ha : (a : Int) ∣ x - y) (hb : (b : Int) ∣ x - y) (hc : (c : Int) ∣ x - y) :
    ((a * b * c : Nat) : Int) ∣ x - y := by
  have habc : Nat.Coprime a (b * c) := Nat.Coprime.mul_right hab hac
  have hbcDvd : ((b * c : Nat) : Int) ∣ x - y := crt_two hbc hb hc
  simpa [Nat.mul_assoc] using crt_two habc ha hbcDvd

/-- Unaligned Kulisch width versus the exponent-aligned `2^131` window.
The large powers stay symbolic: only the exponent arithmetic is evaluated. -/
theorem kulisch_bit_budget :
    1024 + 1074 = 2098 ∧
      2098 + 2098 = 4196 ∧
      2098 + 2098 + Nat.log2 (2 ^ 24) = 4220 ∧
      Nat.log2 (2 ^ 24) = 24 ∧
      (2 ^ 53 - 1) ^ 2 * 2 ^ 4090 < 2 ^ 4196 ∧
      2 ^ 4219 ≤ 2 ^ 24 * ((2 ^ 53 - 1) ^ 2 * 2 ^ 4090) ∧
      2 ^ 24 * ((2 ^ 53 - 1) ^ 2 * 2 ^ 4090) < 2 ^ 4220 ∧
      2 ^ 4220 < 2 ^ 4221 := by
  have hlog : Nat.log2 (2 ^ 24) = 24 := Nat.log2_two_pow
  have hsq105 : (2 ^ 53 - 1) ^ 2 > 2 ^ 105 := by decide
  have hsq106 : (2 ^ 53 - 1) ^ 2 < 2 ^ 106 := by
    have hlt : sliceMag 53 ^ 2 < (2 ^ 53) ^ 2 :=
      sq_lt_of_lt_pos (sliceMag_lt_pow 53) (sliceMag_pos (by decide))
    have hp : (2 ^ 53) ^ 2 = 2 ^ 106 := by
      rw [pow_sq_shift, show (2 : Nat) * 53 = 106 by decide]
    unfold sliceMag at hlt
    rwa [hp] at hlt
  have hprod : (2 ^ 53 - 1) ^ 2 * 2 ^ 4090 < 2 ^ 4196 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hsq106 (Nat.two_pow_pos 4090)
    have hr : 2 ^ 106 * 2 ^ 4090 = 2 ^ 4196 := by
      rw [← show 106 + 4090 = 4196 by decide, Nat.pow_add]
    rwa [hr] at hmul
  have hlow : 2 ^ 4195 < (2 ^ 53 - 1) ^ 2 * 2 ^ 4090 := by
    have hmul := Nat.mul_lt_mul_of_pos_right hsq105 (Nat.two_pow_pos 4090)
    have hr : 2 ^ 105 * 2 ^ 4090 = 2 ^ 4195 := by
      rw [← show 105 + 4090 = 4195 by decide, Nat.pow_add]
    rwa [hr] at hmul
  have hsumLt : 2 ^ 24 * ((2 ^ 53 - 1) ^ 2 * 2 ^ 4090) < 2 ^ 4220 := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (Nat.two_pow_pos 24)
    have hr : 2 ^ 24 * 2 ^ 4196 = 2 ^ 4220 := by
      rw [← show 24 + 4196 = 4220 by decide, Nat.pow_add]
    rwa [hr] at hmul
  have hsumGt : 2 ^ 4219 < 2 ^ 24 * ((2 ^ 53 - 1) ^ 2 * 2 ^ 4090) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hlow (Nat.two_pow_pos 24)
    have hr : 2 ^ 24 * 2 ^ 4195 = 2 ^ 4219 := by
      rw [← show 24 + 4195 = 4219 by decide, Nat.pow_add]
    rwa [hr] at hmul
  have hwidth : 2098 + 2098 + Nat.log2 (2 ^ 24) = 4220 := by
    rw [hlog]
  exact ⟨by decide, by decide, hwidth, hlog, hprod, Nat.le_of_lt hsumGt, hsumLt,
    Nat.pow_lt_pow_right (by decide) (by decide)⟩

theorem aligned_under_131 :
    2 * 2 ^ 24 * (2 ^ 53 - 1) ^ 2 = 2 ^ 131 - 2 ^ 79 + 2 ^ 25 ∧
      2 * 2 ^ 24 * (2 ^ 53 - 1) ^ 2 < 2 ^ 131 := by
  decide

theorem sparse_limb_product :
    (2 ^ 85 + 1) * (2 ^ 85 + 3) = 2 ^ 170 + 2 ^ 87 + 3 := by
  decide

theorem signed_concat_product :
    (-3 + 5 * (2 : Int) ^ 17) * (7 - (2 : Int) ^ 17) = -85894365205 := by
  decide

def toyXs : List Int := [1000, -300, 50, -7, 19]
def toyYs : List Int := [-80, 400, -2, 19, 6]

theorem toy_negative_dot : dotExact toyXs toyYs = -200119 := by
  decide

theorem concat_ratio_reduced :
    concatSlice stageN stageBeta * 2251799813685248 =
      1311164788976161 * pow53 ∧
      Nat.gcd 1311164788976161 2251799813685248 = 1 := by
  decide

end OzakiSymmetricTrichotomy

