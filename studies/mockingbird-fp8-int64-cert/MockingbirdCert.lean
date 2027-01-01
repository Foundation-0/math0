import Init

/-!
# Exact A2 contraction, fixed-leaf wrapping sums and finite E4M3 checks

Standalone `import Init` Lean 4.37.1 formalization covering three linked
exactness certificates for low-precision polar iteration (`Mockingbird`):
1. Exact quintic `A_2` triple-critical contraction `f(s) = (15/8)s - (10/8)s^3 + (3/8)s^5`
   over arbitrary rational inputs `p / q` in `[0, 1]`, exact `CERT8` step-8
   dyadic jet offsets, and binary64/fp32 `1.0125` margin-rounding gaps.
2. Wrapping `int64` (`Z / 2^64 Z`) reduction trees with identical ordered
   leaf lists give identical sums; exact `B = 40` ceiling
   norm term bound `2^40 - 2^17 + 1`, sharp flat length `N_max = 2^23`,
   shifted/cap lengths, and universal ceiling-sum sandwich inequality.
3. Sharp 2-slice E4M3FN error `1/1024` on 513 grid points `x/1024` in
   `[1/2, 1]`, attained at `529/1024`; literal scaled arithmetic and
   `split_flags` cap comparisons. Scaled quantizer witnesses are Python
   point checks, not a universal peak-binade bound or scale-equivariance proof.
-/

namespace MockingbirdCert

/-! ## Section 1: Exact A_2 Quintic Contraction & CERT8 Dyadic Jets -/

/-- Cleared-denominator quintic `8 * q^5 * f(p/q)` for
`f(s) = (15/8) s - (10/8) s^3 + (3/8) s^5`. -/
def a2PolyCleared (p q : Int) : Int :=
  15 * p * q ^ 4 - 10 * p ^ 3 * q ^ 2 + 3 * p ^ 5

/-- Exact algebraic factorization proving `s = 1` is an `A_2` triple critical point. -/
theorem a2_cleared_factor (p q : Int) :
    8 * q ^ 5 - a2PolyCleared p q = (q - p) ^ 3 * (8 * q ^ 2 + 9 * p * q + 3 * p ^ 2) := by
  unfold a2PolyCleared
  grind

theorem a2_fixed_point_one (q : Int) : a2PolyCleared q q = 8 * q ^ 5 := by
  unfold a2PolyCleared
  grind

theorem a2_fixed_point_zero (q : Int) : a2PolyCleared 0 q = 0 := by
  unfold a2PolyCleared
  grind

/-- Formal polynomial derivatives of `8 f(s) = 15s - 10s^3 + 3s^5` at `s = 1`:
`f(1) = 1`, `f'(1) = 0`, `f''(1) = 0`, `f'''(1) = 15 = 120 / 8`. -/
theorem a2_jet_at_one :
    (15 : Int) - 10 + 3 = 8 ∧
      (15 : Int) - 30 + 15 = 0 ∧
      (-60 : Int) + 60 = 0 ∧
      (-60 : Int) + 180 = 120 := by decide

theorem a2_quad_nonneg (p q : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ 8 * q ^ 2 + 9 * p * q + 3 * p ^ 2 := by
  have hqq : 0 ≤ q * q := Int.mul_nonneg hq hq
  have hpq : 0 ≤ p * q := Int.mul_nonneg hp hq
  have hpp : 0 ≤ p * p := Int.mul_nonneg hp hp
  have hq2 : q ^ 2 = q * q := by grind
  have hp2 : p ^ 2 = p * p := by grind
  have h9 : 9 * p * q = 9 * (p * q) := Int.mul_assoc 9 p q
  rw [hq2, hp2, h9]
  omega

theorem a2_quad_le_20 (p q : Int) (hp : 0 ≤ p) (hpq : p ≤ q) :
    8 * q ^ 2 + 9 * p * q + 3 * p ^ 2 ≤ 20 * q ^ 2 := by
  have hq : 0 ≤ q := Int.le_trans hp hpq
  have h1 : p * q ≤ q * q := Int.mul_le_mul_of_nonneg_right hpq hq
  have h2 : p * p ≤ p * q := Int.mul_le_mul_of_nonneg_left hpq hp
  have hq2 : q ^ 2 = q * q := by grind
  have hp2 : p ^ 2 = p * p := by grind
  have h9 : 9 * p * q = 9 * (p * q) := Int.mul_assoc 9 p q
  rw [hq2, hp2, h9]
  omega

/-- Universal cubic contraction on `[0, 1]` for all rationals `s = p / q`:
`0 <= 1 - f(p/q) <= (5/2) (1 - p/q)^3` in cleared integer form. -/
theorem a2_cubic_contraction_cleared (p q : Int) (hp : 0 ≤ p) (hpq : p ≤ q) :
    0 ≤ 8 * q ^ 5 - a2PolyCleared p q ∧
      8 * q ^ 5 - a2PolyCleared p q ≤ 20 * q ^ 2 * (q - p) ^ 3 := by
  rw [a2_cleared_factor]
  have hq : 0 ≤ q := Int.le_trans hp hpq
  have hd : 0 ≤ q - p := by omega
  have hd3 : 0 ≤ (q - p) ^ 3 := by
    have h2 : 0 ≤ (q - p) * (q - p) := Int.mul_nonneg hd hd
    have h3 : 0 ≤ (q - p) * (q - p) * (q - p) := Int.mul_nonneg h2 hd
    have heq : (q - p) ^ 3 = (q - p) * (q - p) * (q - p) := by grind
    rw [heq]
    exact h3
  have hlo := a2_quad_nonneg p q hp hq
  have hhi := a2_quad_le_20 p q hp hpq
  constructor
  · exact Int.mul_nonneg hd3 hlo
  · have hm := Int.mul_le_mul_of_nonneg_left hhi hd3
    have hcomm : (q - p) ^ 3 * (20 * q ^ 2) = 20 * q ^ 2 * (q - p) ^ 3 := by grind
    rw [hcomm] at hm
    exact hm

/-- Exact CERT8 step-8 dyadic coefficients (denominators `2^52`, `2^52`, `2^54`)
minus exact `A_2` triple-root `(15/8, -10/8, 3/8)` and exact jet at `s = 1`. -/
def cert8A8Num : Int := 15 * (2 ^ 49) + 211058657
def cert8B8Num : Int := -10 * (2 ^ 49) - 234900081
def cert8C8Num : Int := 3 * (2 ^ 51) + 95365713

theorem cert8_step8_offsets :
    cert8A8Num - 15 * (2 ^ 49) = 211058657 ∧
      cert8B8Num - (-10 * (2 ^ 49)) = -234900081 ∧
      cert8C8Num - 3 * (2 ^ 51) = 95365713 := by decide

theorem cert8_step8_jet_at_one :
    4 * cert8A8Num + 4 * cert8B8Num + cert8C8Num - 2 ^ 54 = 17 ∧
      4 * cert8A8Num + 12 * cert8B8Num + 5 * cert8C8Num = -1497737779 ∧
      6 * cert8B8Num + 5 * cert8C8Num = -932571921 := by decide

/-- Exact rounding gaps of `ORTHO_MARGIN = 1.0125` against `81 / 80`:
binary64 sits `1 / (5 * 2^52)` below `81 / 80`; fp32 sits `1 / (5 * 2^22)` above. -/
theorem ortho_margin_binary64_gap :
    81 * (2 ^ 52 : Int) - 80 * 4559894622712627 = 16 ∧ 80 = 16 * 5 := by decide

theorem ortho_margin_fp32_gap :
    80 * 4246733 - 81 * (2 ^ 22 : Int) = 16 ∧ 80 = 16 * 5 := by decide

/-! ## Section 2: Fixed-Leaf int64 Ceiling Norm Sums & Sharp N_max -/

def mod64 : Nat := 2 ^ 64

def wrap64Add (a b : Nat) : Nat := (a + b) % mod64

theorem wrap64Add_comm (a b : Nat) : wrap64Add a b = wrap64Add b a := by
  unfold wrap64Add
  rw [Nat.add_comm]

theorem wrap64Add_assoc (a b c : Nat) :
    wrap64Add (wrap64Add a b) c = wrap64Add a (wrap64Add b c) := by
  unfold wrap64Add
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem wrap64Add_zero_left (a : Nat) : wrap64Add 0 a = a % mod64 := by
  unfold wrap64Add
  rw [Nat.zero_add]

theorem wrap64Add_zero_right (a : Nat) : wrap64Add a 0 = a % mod64 := by
  unfold wrap64Add
  rw [Nat.add_zero]

def foldWrap64 : List Nat → Nat
  | [] => 0
  | x :: xs => wrap64Add x (foldWrap64 xs)

theorem foldWrap64_mod (xs : List Nat) : foldWrap64 xs % mod64 = foldWrap64 xs := by
  cases xs with
  | nil => decide
  | cons x xs =>
      unfold foldWrap64 wrap64Add
      exact Nat.mod_mod _ _

theorem foldWrap64_append (xs ys : List Nat) :
    foldWrap64 (xs ++ ys) = wrap64Add (foldWrap64 xs) (foldWrap64 ys) := by
  induction xs with
  | nil =>
      simp only [List.nil_append, foldWrap64, wrap64Add_zero_left, foldWrap64_mod]
  | cons x xs ih =>
      simp only [List.cons_append, foldWrap64]
      rw [ih, wrap64Add_assoc]

theorem foldWrap64_swap (a b : Nat) (xs : List Nat) :
    foldWrap64 (a :: b :: xs) = foldWrap64 (b :: a :: xs) := by
  simp only [foldWrap64]
  rw [← wrap64Add_assoc, wrap64Add_comm a b, wrap64Add_assoc]

theorem foldWrap64_reverse (xs : List Nat) :
    foldWrap64 xs.reverse = foldWrap64 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.reverse_cons, foldWrap64_append, ih]
      simp only [foldWrap64, wrap64Add_zero_right]
      rw [wrap64Add_comm, show wrap64Add (x % mod64) (foldWrap64 xs) = wrap64Add x (foldWrap64 xs) from by
        unfold wrap64Add; exact Nat.mod_add_mod _ _ _]

/-- Arbitrary binary reduction tree over unsigned 64-bit lanes. -/
inductive SumTree where
  | leaf (x : Nat) : SumTree
  | node (l r : SumTree) : SumTree

def treeEvalWrap64 : SumTree → Nat
  | SumTree.leaf x => x % mod64
  | SumTree.node l r => wrap64Add (treeEvalWrap64 l) (treeEvalWrap64 r)

def treeFlatten : SumTree → List Nat
  | SumTree.leaf x => [x]
  | SumTree.node l r => treeFlatten l ++ treeFlatten r

/-- Each binary reduction tree evaluates to the wrapping sum of its ordered
leaf list; hence parenthesization with fixed leaf order is immaterial. -/
theorem treeEvalWrap64_eq_foldWrap64 (t : SumTree) :
    treeEvalWrap64 t = foldWrap64 (treeFlatten t) := by
  induction t with
  | leaf x =>
      simp only [treeEvalWrap64, treeFlatten, foldWrap64, wrap64Add_zero_right]
  | node l r ihl ihr =>
      simp only [treeEvalWrap64, treeFlatten]
      rw [foldWrap64_append, ihl, ihr]

/-- Exact ceiling-norm maximum single term at `B = 40` (`2^40 - 2^17 + 1`),
sharp flat `int64` length `N_max = 2^23 = 8,388,608`, shifted chunk-4096
length `8,589,935,615`, `T < 2^62` length `4,294,967,807`, and `2^41` cap
length `4,194,303`. -/
def termMax40 : Nat := 2 ^ 40 - 2 ^ 17 + 1

theorem termMax40_val : termMax40 = 1099511496705 := by decide

theorem int64_nmax_flat_exact :
    (2 ^ 63 - 1) / termMax40 = 2 ^ 23 ∧
      termMax40 * (2 ^ 23) < 2 ^ 63 ∧
      2 ^ 63 ≤ termMax40 * (2 ^ 23 + 1) := by decide

def shiftedChunk40 : Nat := 4 * termMax40

theorem int64_nmax_shifted_and_caps :
    shiftedChunk40 = 4398045986820 ∧
      (2 ^ 63 - 1) / shiftedChunk40 = 2097152 ∧
      2097152 * shiftedChunk40 + (1023 * termMax40 + 1023) / 1024 < 2 ^ 63 ∧
      2 ^ 63 ≤ 2097152 * shiftedChunk40 + (1024 * termMax40 + 1023) / 1024 ∧
      2097152 * 4096 + 1023 = 8589935615 ∧
      (2 ^ 62 - 1) / shiftedChunk40 = 1048576 ∧
      1048576 * shiftedChunk40 + (511 * termMax40 + 1023) / 1024 < 2 ^ 62 ∧
      2 ^ 62 ≤ 1048576 * shiftedChunk40 + (512 * termMax40 + 1023) / 1024 ∧
      1048576 * 4096 + 511 = 4294967807 ∧
      (2 ^ 63 - 1) / (2 ^ 41) = 4194303 := by decide

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

inductive CeilPair : List Nat → List Nat → Prop where
  | nil : CeilPair [] []
  | cons {x c : Nat} {xs cs : List Nat} :
      x ≤ c ∧ c ≤ x + 1 → CeilPair xs cs → CeilPair (x :: xs) (c :: cs)

/-- Universal exact ceiling-sum sandwich: if every term satisfies
`x <= c <= x + 1`, then `sum xs <= sum cs <= sum xs + length xs`. -/
theorem ceilSum_sandwich :
    ∀ {xs cs : List Nat},
      CeilPair xs cs →
        listSum xs ≤ listSum cs ∧ listSum cs ≤ listSum xs + xs.length
  | [], [], CeilPair.nil => by simp [listSum]
  | x :: xs, c :: cs, CeilPair.cons hhead htail => by
      have ih := ceilSum_sandwich htail
      simp only [listSum, List.length_cons]
      omega

/-! ## Section 3: Exact 2-Slice E4M3 Unit Grid and Scaled Literal Arithmetic -/

/-- Exact E4M3FN round-ties-to-even on `[1/2, 1]` scaled by `2^10` (`x ∈ [512, 1024]`):
codepoints are multiples of `64` (`1/16`); midpoints `64k + 32` tie to even `k`. -/
def q1Unit1024 (x : Nat) : Nat :=
  let q := x / 64
  let r := x % 64
  if r < 32 then q * 64
  else if r > 32 then (q + 1) * 64
  else if q % 2 = 0 then q * 64 else (q + 1) * 64

/-- Exact E4M3FN round-ties-to-even for the `64x`-scaled signed residual
`d = x - q1Unit1024 x ∈ [-32, 32]` (representing `y = d / 16 ∈ [-2, 2]`):
exact on `|d| <= 16` (`|y| <= 1`, ulp `<= 1/16`), rounded to even integer
(ties to multiples of 4) on `16 < |d| <= 32` (`|y| ∈ (1, 2]`, ulp `1/8`). -/
def roundEvenTies4 (u : Nat) : Nat :=
  if u % 2 = 0 then u
  else if ((u - 1) / 2) % 2 = 0 then u - 1 else u + 1

def qResid1024 (d : Int) : Int :=
  let u := d.natAbs
  let r : Nat := if u ≤ 16 then u else roundEvenTies4 u
  if d < 0 then -(r : Int) else (r : Int)

def q2Unit1024 (x : Nat) : Int :=
  let q1 : Int := (q1Unit1024 x : Int)
  q1 + qResid1024 ((x : Int) - q1)

def err1024 (x : Nat) : Nat :=
  ((x : Int) - q2Unit1024 x).natAbs

def allRangeB (lo : Nat) (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => p (lo + n) && allRangeB lo p n

theorem allRangeB_sound (lo : Nat) (p : Nat → Bool) :
    ∀ len : Nat, allRangeB lo p len = true → ∀ k : Nat, lo ≤ k → k < lo + len → p k = true
  | 0, _, k, hlo, hhi => by omega
  | n + 1, h, k, hlo, hhi => by
      simp only [allRangeB, Bool.and_eq_true] at h
      cases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hhi) with
      | inl heq =>
          subst heq
          exact h.1
      | inr hlt =>
          exact allRangeB_sound lo p n h.2 k hlo hlt

/-- Exhaustive proof over all `513` grid points `x/1024 ∈ [1/2, 1]`:
2-slice E4M3 error never exceeds `1/1024 = 2^-10`. -/
theorem two_slice_e4m3_unit_bound (x : Nat) (hlo : 512 ≤ x) (hhi : x ≤ 1024) :
    err1024 x ≤ 1 := by
  have h1 : allRangeB 512 (fun t => decide (err1024 t ≤ 1)) 129 = true := by decide
  have h2 : allRangeB 641 (fun t => decide (err1024 t ≤ 1)) 128 = true := by decide
  have h3 : allRangeB 769 (fun t => decide (err1024 t ≤ 1)) 128 = true := by decide
  have h4 : allRangeB 897 (fun t => decide (err1024 t ≤ 1)) 128 = true := by decide
  by_cases c1 : x < 641
  · exact of_decide_eq_true (allRangeB_sound 512 _ 129 h1 x hlo c1)
  · by_cases c2 : x < 769
    · exact of_decide_eq_true (allRangeB_sound 641 _ 128 h2 x (by omega) c2)
    · by_cases c3 : x < 897
      · exact of_decide_eq_true (allRangeB_sound 769 _ 128 h3 x (by omega) c3)
      · exact of_decide_eq_true (allRangeB_sound 897 _ 128 h4 x (by omega) (by omega))

/-- Exact attainment at `x = 529 / 1024`: `q1 = 1/2`, `q2 = 33/64`, error `= 1/1024`. -/
theorem two_slice_e4m3_attained_529 :
    q1Unit1024 529 = 512 ∧ q2Unit1024 529 = 528 ∧ err1024 529 = 1 := by decide

/-- Strict refutation of `9.75e-4 = 39/40000` (sits `1/640000` below `1/1024`)
and strict improvement over BF16 (`1/1024 < 1/512`). -/
theorem two_slice_vs_975e4_and_bf16 :
    39 * 1024 < 40000 * 1 ∧
      40000 - 39 * 1024 = 64 ∧
      64 * 10000 = 640000 ∧
      1 * 512 < 1 * 1024 := by decide

/-- Scaled literal arithmetic: the difference between scaled integers
529 and 528 is the scale itself. No quantizer or error bound is stated. -/
theorem two_slice_binade_scaling (k : Nat) :
    2 ^ k * 529 - 2 ^ k * 528 = 2 ^ k ∧
      (2 ^ k) * 529 = 1 * (2 ^ k * 529) := by
  constructor
  · have : 2 ^ k * 529 = 2 ^ k * 528 + 2 ^ k := by omega
    omega
  · omega

/-- Literal comparisons involving the scaled witness constants, not a
quantizer evaluation or an upper bound on a binade. -/
theorem peak_binade_witness_529_256 :
    529 * 1000 < 2089 * 256 ∧
      4 * 1 = 4 ∧
      529 * 1 > 512 * 1 := by decide

/-- Exact `split_flags` BAND-exit falsifiers against class cap `102 / 100000`:
(a) `3.3 * 2^-10 = 33 / 10240 > 102 / 100000`,
(b) `1x` peak-binade error `1 / 256 > 102 / 100000`,
(c) `1x` plain E4M3 error `1 / 32 > 102 / 100000`. -/
theorem split_flags_band_exit_falsifiers :
    102 * 10240 < 33 * 100000 ∧
      102 * 256 < 1 * 100000 ∧
      102 * 32 < 1 * 100000 := by decide

end MockingbirdCert
