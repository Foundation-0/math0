/-
  GeneralSphericalLPGap.lean
  Exact General (d, k) Balanced-Simplex vs. Continuous Welch/LP Integrality Gap
  and Global Positive-Integer Partition Optimality Theorem

  Pure-`Init` Lean 4.36.0 (`packages = []`, zero Mathlib, zero Std,
  zero `sorry`, zero `native_decide`, zero custom axioms).

  Certifies for EVERY k >= 1, q >= 1, 0 <= rho < k, d = q * k + rho:
  1. Exact Gram Frobenius squared of balanced k-block simplices (N = d + k):
     F_bal(d, k) = rho * (q + 2) / (q + 1) + (k - rho) * (q + 1) / q + (d + k)
                 = d + 2k + (k - rho)/q + rho/(q + 1).
  2. Exact integrality gap over the continuous Welch / pair-LP bound F_LP(d, k) = (d + k)^2 / d:
     F_bal(d, k) - F_LP(d, k) = rho * (k - rho) / (d * q * (q + 1)).
  3. Exact vanishing dichotomy: Delta_LP(d, k) >= 0, vanishing iff rho = 0 (k | d),
     strictly positive iff 0 < rho < k.
  4. Exact two-stage discrete convexity identity & global partition optimality over
     ALL positive integer partitions d = sum_{i < k} r_i (r_i >= 1):
     F_part(r) - F_bal(d, k) = sum_{i < k} (r_i - q)(r_i - (q + 1)) / (r_i * q * (q + 1)) >= 0,
     with equality iff forall i < k, r_i = q \/ r_i = q + 1 (equiv. forall i j, r_i <= r_j + 1).
  5. Complete Welch attainment iff: F_part(r) = F_LP(d, k) <-> (rho = 0 /\ forall i < k, r_i = q).
  6. Unbounded linear scaling family: Delta_LP(3m, 2m) = m / 6 for all m >= 1,
     concrete witnesses (3,2)->1/6, (5,2)->1/30, (5,3)->1/5, (7,4)->3/14, (6,3)->0,
     and exact cubic determinant gap at (3,2).
-/

namespace GeneralSphericalLPGap

/-! ## Section 1: Pure-`Init` Rational & Finite-Sum Primitives -/

/-- Rational embedding of a natural number via `Int.ofNat`. -/
def natRat (n : Nat) : Rat := (Int.ofNat n : Rat)

/-- Finite rational sum `∑_{i=0}^{n-1} f i`. -/
def sumFin : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Finite natural-number sum `∑_{i=0}^{n-1} r i`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, r => sumNat n r + r n

theorem natRat_nonneg (n : Nat) : 0 ≤ natRat n := by
  induction n with
  | zero => simp [natRat]
  | succ k ih =>
    simp only [natRat] at ih ⊢
    grind

theorem natRat_pos {n : Nat} (hn : 0 < n) : 0 < natRat n := by
  cases n with
  | zero => omega
  | succ k =>
    have hk := natRat_nonneg k
    simp only [natRat] at hk ⊢
    grind

theorem natRat_add (a b : Nat) : natRat (a + b) = natRat a + natRat b := by
  induction b with
  | zero => simp [natRat]; grind
  | succ k ih =>
    change natRat ((a + k) + 1) = natRat a + natRat (k + 1)
    simp only [natRat] at ih ⊢
    grind

theorem natRat_sub {a b : Nat} (h : b ≤ a) : natRat (a - b) = natRat a - natRat b := by
  have hadd : (a - b) + b = a := Nat.sub_add_cancel h
  have hr := natRat_add (a - b) b
  rw [hadd] at hr
  grind

theorem natRat_mul (a b : Nat) : natRat (a * b) = natRat a * natRat b := by
  induction b with
  | zero => simp [natRat]
  | succ k ih =>
    change natRat (a * k + a) = natRat a * natRat (k + 1)
    rw [natRat_add, ih]
    simp only [natRat]
    grind

theorem natRat_eq_of_eq {a b : Nat} (h : natRat a = natRat b) : a = b := by
  by_cases hlt : a < b
  · have hs := natRat_sub (Nat.le_of_lt hlt)
    have hp : 0 < natRat (b - a) := natRat_pos (by omega)
    grind
  · by_cases hgt : b < a
    · have hs := natRat_sub (Nat.le_of_lt hgt)
      have hp : 0 < natRat (a - b) := natRat_pos (by omega)
      grind
    · omega

theorem sumFin_congr {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFin_add (n : Nat) (f g : Nat → Rat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    grind

theorem sumFin_sub (n : Nat) (f g : Nat → Rat) :
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    grind

theorem sumFin_const (n : Nat) (c : Rat) : sumFin n (fun _ => c) = natRat n * c := by
  induction n with
  | zero => simp [sumFin, natRat]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    simp only [natRat]
    grind

theorem sumFin_mul_right (n : Nat) (f : Nat → Rat) (c : Rat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    grind

theorem sumFin_nonneg (n : Nat) (f : Nat → Rat) (hf : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf k (Nat.lt_succ_self k)
    grind

theorem sumFin_eq_zero_of_nonneg (n : Nat) (f : Nat → Rat)
    (hf : ∀ i, i < n → 0 ≤ f i) (hsum : sumFin n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [sumFin] at hsum
    have h1 : 0 ≤ sumFin k f := sumFin_nonneg k f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : 0 ≤ f k := hf k (Nat.lt_succ_self k)
    have hfk : f k = 0 := by grind
    have hsk : sumFin k f = 0 := by grind
    intro i hi
    by_cases hik : i = k
    · subst hik; exact hfk
    · exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) hsk i (by omega)

theorem sumFin_natRat_eq (n : Nat) (r : Nat → Nat) :
    sumFin n (fun i => natRat (r i)) = natRat (sumNat n r) := by
  induction n with
  | zero => simp [sumFin, sumNat, natRat]
  | succ k ih =>
    simp only [sumFin, sumNat]
    rw [ih, natRat_add]

theorem rat_eq_zero_of_mul_eq_zero_right {x y : Rat} (hy : y ≠ 0) (h : x * y = 0) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  · have hxsq : 0 < x * x := by
      by_cases hxp : 0 < x
      · exact Rat.mul_pos hxp hxp
      · have hxn : 0 < -x := by grind
        have hp := Rat.mul_pos hxn hxn
        grind
    have hysq : 0 < y * y := by
      by_cases hyp : 0 < y
      · exact Rat.mul_pos hyp hyp
      · have hyn : 0 < -y := by grind
        have hp := Rat.mul_pos hyn hyn
        grind
    have hpos : 0 < (x * x) * (y * y) := Rat.mul_pos hxsq hysq
    have hzero : (x * x) * (y * y) = (x * y) * (x * y) := by grind
    rw [h] at hzero
    grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h : 0 ≤ a / b
  · exact h
  · have hneg : 0 < -(a / b) := by grind
    have hmul : 0 < (-(a / b)) * b := Rat.mul_pos hneg hb
    have hcan : (a / b) * b = a := Rat.div_mul_cancel (by grind)
    grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  by_cases h : 0 < a / b
  · exact h
  · have hle : a / b ≤ 0 := by grind
    have hcan : (a / b) * b = a := Rat.div_mul_cancel (by grind)
    have hmul := Rat.mul_le_mul_of_nonneg_left hle (by grind : 0 ≤ b)
    grind

/-! ## Section 2: Simplex Partition Frobenius Energy & Continuous Welch/LP Floor -/

/-- Gram Frobenius squared `tr(S^2)` of an `r`-dimensional regular simplex (`r + 1` vectors
with `r` eigenvalues equal to `1 + 1/r`). -/
def simplexFrob (r : Nat) : Rat :=
  natRat r * (1 + 1 / natRat r) * (1 + 1 / natRat r)

/-- Total Gram Frobenius squared `F_part(r_0..r_{k-1})` of `k` mutually orthogonal regular
simplices of integer dimensions `r 0, ..., r (k - 1)`. -/
def partFrob (k : Nat) (r : Nat → Nat) : Rat :=
  sumFin k (fun i => simplexFrob (r i))

/-- Balanced `k`-block integer partition Gram Frobenius squared (`N = d + k`; `rho` blocks
of size `q + 1`, `k - rho` blocks of size `q`, with `d = q * k + rho`). -/
def balFrob (d k q rho : Nat) : Rat :=
  natRat rho * ((natRat q + 2) / (natRat q + 1)) +
  natRat (k - rho) * ((natRat q + 1) / natRat q) +
  (natRat d + natRat k)

/-- Continuous Welch / all-degree pair-LP lower bound `F_LP(d, k) = (d + k)^2 / d`. -/
def lpWelch (d k : Nat) : Rat :=
  (natRat d + natRat k) * (natRat d + natRat k) / natRat d

/-- Closed-form general `(d, k)` integrality gap `Delta_LP = rho * (k - rho) / (d * q * (q + 1))`. -/
def deltaLP (d k q rho : Nat) : Rat :=
  natRat rho * natRat (k - rho) / (natRat d * natRat q * natRat (q + 1))

/-- **Theorem 1a (Single Simplex Frobenius Expansion):**
For every `r >= 1`, `r * (1 + 1/r)^2 = r + 2 + 1/r`. -/
theorem simplex_block_frob_eq (r : Nat) (hr : 1 ≤ r) :
    simplexFrob r = natRat r + 2 + 1 / natRat r := by
  unfold simplexFrob
  have hrpos : 0 < natRat r := natRat_pos (by omega)
  have hcan : (1 / natRat r) * natRat r = 1 := Rat.div_mul_cancel (by grind)
  grind

/-- **Theorem 1b (General Integer Partition Frobenius Expansion):**
For every positive integer partition `r` of `d` into `k` parts (`sumNat k r = d`),
`F_part(k, r) = d + 2k + ∑_{i < k} (1 / r_i)`. -/
theorem part_frob_eq_sum_inv (k d : Nat) (r : Nat → Nat)
    (hpos : ∀ i, i < k → 1 ≤ r i) (hsum : sumNat k r = d) :
    partFrob k r = natRat d + 2 * natRat k + sumFin k (fun i => 1 / natRat (r i)) := by
  unfold partFrob
  have hc := sumFin_congr (n := k)
    (f := fun i => simplexFrob (r i))
    (g := fun i => (natRat (r i) + 2) + 1 / natRat (r i))
    (fun i hi => simplex_block_frob_eq (r i) (hpos i hi))
  rw [hc, sumFin_add, sumFin_add, sumFin_natRat_eq, hsum, sumFin_const]
  grind

/-- **Theorem 1c (Balanced `k`-Block Frobenius Equivalence):**
Both the simplex-sum form `rho * simplexFrob (q + 1) + (k - rho) * simplexFrob q`
and the closed form `rho * (q + 2)/(q + 1) + (k - rho) * (q + 1)/q + (d + k)` equal
`d + 2k + (k - rho)/q + rho/(q + 1)`. -/
theorem bal_frob_forms_eq (d k q rho : Nat)
    (hq : 1 ≤ q) (hrho : rho ≤ k) (hd : d = q * k + rho) :
    balFrob d k q rho =
      natRat rho * simplexFrob (q + 1) + natRat (k - rho) * simplexFrob q ∧
    balFrob d k q rho =
      natRat d + 2 * natRat k + natRat (k - rho) / natRat q + natRat rho / natRat (q + 1) := by
  have hqpos : 0 < natRat q := natRat_pos (by omega)
  have hq1pos : 0 < natRat (q + 1) := natRat_pos (by omega)
  have hq1eq : natRat (q + 1) = natRat q + 1 := by simp only [natRat]; grind
  have hsub : natRat (k - rho) = natRat k - natRat rho := natRat_sub hrho
  have hdeq : natRat d = natRat q * natRat k + natRat rho := by
    rw [hd, natRat_add, natRat_mul]
  have hc1 : (((natRat q + 2) / (natRat q + 1))) * (natRat q + 1) = natRat q + 2 :=
    Rat.div_mul_cancel (by grind)
  have hc2 : (((natRat q + 1) / natRat q)) * natRat q = natRat q + 1 :=
    Rat.div_mul_cancel (by grind)
  have hc3 : (natRat (k - rho) / natRat q) * natRat q = natRat (k - rho) :=
    Rat.div_mul_cancel (by grind)
  have hc4 : (natRat rho / natRat (q + 1)) * natRat (q + 1) = natRat rho :=
    Rat.div_mul_cancel (by grind)
  have hc5 : (1 / natRat q) * natRat q = 1 := Rat.div_mul_cancel (by grind)
  have hc6 : (1 / natRat (q + 1)) * natRat (q + 1) = 1 := Rat.div_mul_cancel (by grind)
  have hprod_ne : natRat q * natRat (q + 1) ≠ 0 := by
    have hp := Rat.mul_pos hqpos hq1pos
    grind
  have h2 :
      balFrob d k q rho =
        natRat d + 2 * natRat k + natRat (k - rho) / natRat q + natRat rho / natRat (q + 1) := by
    unfold balFrob
    have hmul :
        (natRat rho * ((natRat q + 2) / (natRat q + 1)) +
          natRat (k - rho) * ((natRat q + 1) / natRat q) + (natRat d + natRat k) -
          (natRat d + 2 * natRat k + natRat (k - rho) / natRat q +
            natRat rho / natRat (q + 1))) * (natRat q * natRat (q + 1)) = 0 := by
      grind
    have hz := rat_eq_zero_of_mul_eq_zero_right hprod_ne hmul
    grind
  have h1 :
      balFrob d k q rho =
        natRat rho * simplexFrob (q + 1) + natRat (k - rho) * simplexFrob q := by
    rw [h2, simplex_block_frob_eq (q + 1) (by omega), simplex_block_frob_eq q hq]
    have hmul :
        (natRat d + 2 * natRat k + natRat (k - rho) / natRat q + natRat rho / natRat (q + 1) -
          (natRat rho * (natRat (q + 1) + 2 + 1 / natRat (q + 1)) +
            natRat (k - rho) * (natRat q + 2 + 1 / natRat q))) * (natRat q * natRat (q + 1)) = 0 := by
      grind
    have hz := rat_eq_zero_of_mul_eq_zero_right hprod_ne hmul
    grind
  exact ⟨h1, h2⟩

/-! ## Section 3: Headline Exact General `(d, k)` Integrality Gap Identity & Dichotomy -/

/-- **Theorem 2 (Exact General `(d, k)` Balanced-Simplex vs. Continuous Welch/LP Gap Identity):**
For EVERY `k >= 1`, `q >= 1`, `0 <= rho <= k`, `d = q * k + rho`:
`F_bal(d, k) - F_LP(d, k) = rho * (k - rho) / (d * q * (q + 1))`. -/
theorem general_dk_integrality_gap_eq (d k q rho : Nat)
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hrho : rho ≤ k) (hd : d = q * k + rho) :
    balFrob d k q rho - lpWelch d k = deltaLP d k q rho := by
  have hdpos_nat : 0 < d := by
    have h1 : 1 ≤ q * k := Nat.mul_le_mul hq hk
    omega
  have hdpos : 0 < natRat d := natRat_pos hdpos_nat
  have hqpos : 0 < natRat q := natRat_pos (by omega)
  have hq1pos : 0 < natRat (q + 1) := natRat_pos (by omega)
  have hq1eq : natRat (q + 1) = natRat q + 1 := by simp only [natRat]; grind
  have hsub : natRat (k - rho) = natRat k - natRat rho := natRat_sub hrho
  have hdeq : natRat d = natRat q * natRat k + natRat rho := by
    rw [hd, natRat_add, natRat_mul]
  rw [(bal_frob_forms_eq d k q rho hq hrho hd).2]
  unfold lpWelch deltaLP
  have hden_pos : 0 < natRat d * natRat q * natRat (q + 1) :=
    Rat.mul_pos (Rat.mul_pos hdpos hqpos) hq1pos
  have hden_ne : natRat d * natRat q * natRat (q + 1) ≠ 0 := by grind
  have hc1 : (natRat (k - rho) / natRat q) * natRat q = natRat (k - rho) :=
    Rat.div_mul_cancel (by grind)
  have hc2 : (natRat rho / natRat (q + 1)) * natRat (q + 1) = natRat rho :=
    Rat.div_mul_cancel (by grind)
  have hc3 : ((natRat d + natRat k) * (natRat d + natRat k) / natRat d) * natRat d =
      (natRat d + natRat k) * (natRat d + natRat k) := Rat.div_mul_cancel (by grind)
  have hc4 : (natRat rho * natRat (k - rho) / (natRat d * natRat q * natRat (q + 1))) *
      (natRat d * natRat q * natRat (q + 1)) = natRat rho * natRat (k - rho) :=
    Rat.div_mul_cancel hden_ne
  have hterm1 : (natRat (k - rho) / natRat q) * (natRat d * natRat q * natRat (q + 1)) =
      natRat (k - rho) * (natRat d * natRat (q + 1)) := by
    have hassoc : (natRat (k - rho) / natRat q) * (natRat d * natRat q * natRat (q + 1)) =
        ((natRat (k - rho) / natRat q) * natRat q) * (natRat d * natRat (q + 1)) := by grind
    rw [hassoc, hc1]
  have hterm2 : (natRat rho / natRat (q + 1)) * (natRat d * natRat q * natRat (q + 1)) =
      natRat rho * (natRat d * natRat q) := by
    have hassoc : (natRat rho / natRat (q + 1)) * (natRat d * natRat q * natRat (q + 1)) =
        ((natRat rho / natRat (q + 1)) * natRat (q + 1)) * (natRat d * natRat q) := by grind
    rw [hassoc, hc2]
  have hterm3 : ((natRat d + natRat k) * (natRat d + natRat k) / natRat d) *
      (natRat d * natRat q * natRat (q + 1)) =
      (natRat d + natRat k) * (natRat d + natRat k) * (natRat q * natRat (q + 1)) := by
    have hassoc : ((natRat d + natRat k) * (natRat d + natRat k) / natRat d) *
        (natRat d * natRat q * natRat (q + 1)) =
        (((natRat d + natRat k) * (natRat d + natRat k) / natRat d) * natRat d) *
          (natRat q * natRat (q + 1)) := by grind
    rw [hassoc, hc3]
  have hexp :
      ((natRat d + 2 * natRat k + natRat (k - rho) / natRat q + natRat rho / natRat (q + 1) -
          (natRat d + natRat k) * (natRat d + natRat k) / natRat d) -
        natRat rho * natRat (k - rho) / (natRat d * natRat q * natRat (q + 1))) *
        (natRat d * natRat q * natRat (q + 1)) =
      (natRat d + 2 * natRat k) * (natRat d * natRat q * natRat (q + 1)) +
        natRat (k - rho) * (natRat d * natRat (q + 1)) +
        natRat rho * (natRat d * natRat q) -
        (natRat d + natRat k) * (natRat d + natRat k) * (natRat q * natRat (q + 1)) -
        natRat rho * natRat (k - rho) := by
    have hdist :
        ((natRat d + 2 * natRat k + natRat (k - rho) / natRat q + natRat rho / natRat (q + 1) -
            (natRat d + natRat k) * (natRat d + natRat k) / natRat d) -
          natRat rho * natRat (k - rho) / (natRat d * natRat q * natRat (q + 1))) *
          (natRat d * natRat q * natRat (q + 1)) =
        (natRat d + 2 * natRat k) * (natRat d * natRat q * natRat (q + 1)) +
          (natRat (k - rho) / natRat q) * (natRat d * natRat q * natRat (q + 1)) +
          (natRat rho / natRat (q + 1)) * (natRat d * natRat q * natRat (q + 1)) -
          ((natRat d + natRat k) * (natRat d + natRat k) / natRat d) *
            (natRat d * natRat q * natRat (q + 1)) -
          (natRat rho * natRat (k - rho) / (natRat d * natRat q * natRat (q + 1))) *
            (natRat d * natRat q * natRat (q + 1)) := by grind
    rw [hdist, hterm1, hterm2, hterm3, hc4]
  have hpoly :
      (natRat d + 2 * natRat k) * (natRat d * natRat q * natRat (q + 1)) +
        natRat (k - rho) * (natRat d * natRat (q + 1)) +
        natRat rho * (natRat d * natRat q) -
        (natRat d + natRat k) * (natRat d + natRat k) * (natRat q * natRat (q + 1)) -
        natRat rho * natRat (k - rho) = 0 := by
    rw [hdeq, hsub, hq1eq]
    grind
  have hmul :
      ((natRat d + 2 * natRat k + natRat (k - rho) / natRat q + natRat rho / natRat (q + 1) -
          (natRat d + natRat k) * (natRat d + natRat k) / natRat d) -
        natRat rho * natRat (k - rho) / (natRat d * natRat q * natRat (q + 1))) *
        (natRat d * natRat q * natRat (q + 1)) = 0 := by
    rw [hexp, hpoly]
  have hz := rat_eq_zero_of_mul_eq_zero_right hden_ne hmul
  grind

/-- **Theorem 3 (Exact Vanishing & Strict-Positivity Dichotomy):**
For EVERY `k >= 1`, `q >= 1`, `0 <= rho < k`, `d = q * k + rho`:
- `0 <= Delta_LP(d, k)`,
- `Delta_LP(d, k) = 0 <-> rho = 0` (i.e. `k | d`),
- `0 < Delta_LP(d, k) <-> 0 < rho` (i.e. `¬(k | d)`). -/
theorem general_dk_gap_dichotomy (d k q rho : Nat)
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hrho : rho < k) (hd : d = q * k + rho) :
    0 ≤ deltaLP d k q rho ∧
    (deltaLP d k q rho = 0 ↔ rho = 0) ∧
    (0 < deltaLP d k q rho ↔ 0 < rho) := by
  have hdpos_nat : 0 < d := by
    have h1 : 1 ≤ q * k := Nat.mul_le_mul hq hk
    omega
  have hdpos : 0 < natRat d := natRat_pos hdpos_nat
  have hqpos : 0 < natRat q := natRat_pos (by omega)
  have hq1pos : 0 < natRat (q + 1) := natRat_pos (by omega)
  have hden_pos : 0 < natRat d * natRat q * natRat (q + 1) :=
    Rat.mul_pos (Rat.mul_pos hdpos hqpos) hq1pos
  have hkrho_pos : 0 < natRat (k - rho) := natRat_pos (by omega)
  have hrho_nn : 0 ≤ natRat rho := natRat_nonneg rho
  have hnn : 0 ≤ deltaLP d k q rho := by
    unfold deltaLP
    exact rat_div_nonneg (Rat.mul_nonneg hrho_nn (by grind)) hden_pos
  have hpos_iff : 0 < deltaLP d k q rho ↔ 0 < rho := by
    constructor
    · intro hgt
      by_cases h0 : rho = 0
      · subst h0
        unfold deltaLP at hgt
        simp [natRat] at hgt
        grind
      · omega
    · intro hrp
      unfold deltaLP
      exact rat_div_pos (Rat.mul_pos (natRat_pos hrp) hkrho_pos) hden_pos
  have hzero_iff : deltaLP d k q rho = 0 ↔ rho = 0 := by
    constructor
    · intro hz
      by_cases h0 : rho = 0
      · exact h0
      · have hgt := hpos_iff.mpr (by omega)
        grind
    · intro h0
      subst h0
      unfold deltaLP
      simp [natRat]
      grind
  exact ⟨hnn, hzero_iff, hpos_iff⟩

/-! ## Section 4: Global Optimality Over ALL Positive Integer Partitions `d = ∑_{i < k} r_i` -/

/-- Exact discrete convexity excess term `(r - q)(r - (q + 1)) / (r * q * (q + 1))`. -/
def secantExcess (q r : Nat) : Rat :=
  (natRat r - natRat q) * (natRat r - natRat (q + 1)) / (natRat r * natRat q * natRat (q + 1))

theorem secant_excess_eq (q r : Nat) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    1 / natRat r - (2 * natRat q + 1 - natRat r) / (natRat q * natRat (q + 1)) =
      secantExcess q r := by
  unfold secantExcess
  have hrpos : 0 < natRat r := natRat_pos (by omega)
  have hqpos : 0 < natRat q := natRat_pos (by omega)
  have hq1pos : 0 < natRat (q + 1) := natRat_pos (by omega)
  have hq1eq : natRat (q + 1) = natRat q + 1 := by simp only [natRat]; grind
  have hqq1_pos : 0 < natRat q * natRat (q + 1) := Rat.mul_pos hqpos hq1pos
  have hden_pos : 0 < natRat r * natRat q * natRat (q + 1) := Rat.mul_pos (Rat.mul_pos hrpos hqpos) hq1pos
  have hden_ne : natRat r * natRat q * natRat (q + 1) ≠ 0 := by grind
  have hc1 : (1 / natRat r) * natRat r = 1 := Rat.div_mul_cancel (by grind)
  have hc2 : ((2 * natRat q + 1 - natRat r) / (natRat q * natRat (q + 1))) *
      (natRat q * natRat (q + 1)) = 2 * natRat q + 1 - natRat r := Rat.div_mul_cancel (by grind)
  have hc3 : ((natRat r - natRat q) * (natRat r - natRat (q + 1)) /
      (natRat r * natRat q * natRat (q + 1))) * (natRat r * natRat q * natRat (q + 1)) =
      (natRat r - natRat q) * (natRat r - natRat (q + 1)) := Rat.div_mul_cancel hden_ne
  have hmul :
      ((1 / natRat r - (2 * natRat q + 1 - natRat r) / (natRat q * natRat (q + 1))) -
        (natRat r - natRat q) * (natRat r - natRat (q + 1)) /
          (natRat r * natRat q * natRat (q + 1))) *
        (natRat r * natRat q * natRat (q + 1)) = 0 := by
    grind
  have hz := rat_eq_zero_of_mul_eq_zero_right hden_ne hmul
  grind

theorem secant_excess_nonneg (q r : Nat) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    0 ≤ secantExcess q r := by
  unfold secantExcess
  have hden_pos : 0 < natRat r * natRat q * natRat (q + 1) :=
    Rat.mul_pos (Rat.mul_pos (natRat_pos (by omega)) (natRat_pos (by omega))) (natRat_pos (by omega))
  have hnum_nn : 0 ≤ (natRat r - natRat q) * (natRat r - natRat (q + 1)) := by
    by_cases hle : r ≤ q
    · have h1 : natRat r ≤ natRat q := by
        have hs := natRat_sub hle
        have hnn := natRat_nonneg (q - r)
        grind
      have hq1 : natRat (q + 1) = natRat q + 1 := by simp only [natRat]; grind
      have hn1 : 0 ≤ -(natRat r - natRat q) := by grind
      have hn2 : 0 ≤ -(natRat r - natRat (q + 1)) := by grind
      have hp := Rat.mul_nonneg hn1 hn2
      grind
    · have hge : q + 1 ≤ r := by omega
      have h1 : natRat (q + 1) ≤ natRat r := by
        have hs := natRat_sub hge
        have hnn := natRat_nonneg (r - (q + 1))
        grind
      have hq1 : natRat (q + 1) = natRat q + 1 := by simp only [natRat]; grind
      exact Rat.mul_nonneg (by grind) (by grind)
  exact rat_div_nonneg hnum_nn hden_pos

theorem secant_excess_eq_zero_iff (q r : Nat) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    secantExcess q r = 0 ↔ r = q ∨ r = q + 1 := by
  unfold secantExcess
  have hden_pos : 0 < natRat r * natRat q * natRat (q + 1) :=
    Rat.mul_pos (Rat.mul_pos (natRat_pos (by omega)) (natRat_pos (by omega))) (natRat_pos (by omega))
  have hden_ne : natRat r * natRat q * natRat (q + 1) ≠ 0 := by grind
  constructor
  · intro hz
    have hcan : ((natRat r - natRat q) * (natRat r - natRat (q + 1)) /
        (natRat r * natRat q * natRat (q + 1))) * (natRat r * natRat q * natRat (q + 1)) =
        (natRat r - natRat q) * (natRat r - natRat (q + 1)) := Rat.div_mul_cancel hden_ne
    have hmul0 : (natRat r - natRat q) * (natRat r - natRat (q + 1)) = 0 := by
      rw [hz] at hcan; grind
    by_cases h1 : natRat r - natRat (q + 1) = 0
    · right
      exact natRat_eq_of_eq (by grind)
    · left
      have h2 := rat_eq_zero_of_mul_eq_zero_right h1 hmul0
      exact natRat_eq_of_eq (by grind)
  · intro hcases
    rcases hcases with rfl | rfl
    · have h0 : natRat r - natRat r = 0 := by grind
      rw [h0]; grind
    · have h0 : natRat (q + 1) - natRat (q + 1) = 0 := by grind
      rw [h0]; grind

/-- **Theorem 4a (Exact Discrete Convexity Excess Identity, Arbitrary Partition `r`):**
For EVERY `k >= 1, q >= 1, 0 <= rho <= k, d = q * k + rho`, and EVERY positive integer
partition `r` of `d` into `k` parts (`sumNat k r = d`):
`F_part(k, r) - F_bal(d, k) = ∑_{i < k} (r_i - q)(r_i - (q + 1)) / (r_i * q * (q + 1))`. -/
theorem part_frob_excess_eq (d k q rho : Nat) (r : Nat → Nat)
    (hq : 1 ≤ q) (hrho : rho ≤ k) (hd : d = q * k + rho)
    (hpos : ∀ i, i < k → 1 ≤ r i) (hsum : sumNat k r = d) :
    partFrob k r - balFrob d k q rho = sumFin k (fun i => secantExcess q (r i)) := by
  rw [part_frob_eq_sum_inv k d r hpos hsum, (bal_frob_forms_eq d k q rho hq hrho hd).2]
  have hsum_sec :
      sumFin k (fun i => secantExcess q (r i)) =
        sumFin k (fun i => 1 / natRat (r i)) -
        sumFin k (fun i => (2 * natRat q + 1 - natRat (r i)) / (natRat q * natRat (q + 1))) := by
    rw [← sumFin_sub]
    exact sumFin_congr (fun i hi => (secant_excess_eq q (r i) hq (hpos i hi)).symm)
  rw [hsum_sec]
  have hlin :
      sumFin k (fun i => (2 * natRat q + 1 - natRat (r i)) / (natRat q * natRat (q + 1))) =
        natRat (k - rho) / natRat q + natRat rho / natRat (q + 1) := by
    have hqpos : 0 < natRat q := natRat_pos (by omega)
    have hq1pos : 0 < natRat (q + 1) := natRat_pos (by omega)
    have hq1eq : natRat (q + 1) = natRat q + 1 := by simp only [natRat]; grind
    have hqq1_ne : natRat q * natRat (q + 1) ≠ 0 := by
      have hp := Rat.mul_pos hqpos hq1pos; grind
    have hsub : natRat (k - rho) = natRat k - natRat rho := natRat_sub hrho
    have hdeq : natRat d = natRat q * natRat k + natRat rho := by
      rw [hd, natRat_add, natRat_mul]
    have hfactor :
        sumFin k (fun i => (2 * natRat q + 1 - natRat (r i)) / (natRat q * natRat (q + 1))) *
          (natRat q * natRat (q + 1)) =
          natRat k * (2 * natRat q + 1) - natRat d := by
      rw [← sumFin_mul_right]
      have hc := sumFin_congr (n := k)
        (f := fun i => (2 * natRat q + 1 - natRat (r i)) / (natRat q * natRat (q + 1)) *
          (natRat q * natRat (q + 1)))
        (g := fun i => (2 * natRat q + 1) - natRat (r i))
        (fun i _ => Rat.div_mul_cancel hqq1_ne)
      rw [hc, sumFin_sub, sumFin_const, sumFin_natRat_eq, hsum]
    have hc1 : (natRat (k - rho) / natRat q) * natRat q = natRat (k - rho) :=
      Rat.div_mul_cancel (by grind)
    have hc2 : (natRat rho / natRat (q + 1)) * natRat (q + 1) = natRat rho :=
      Rat.div_mul_cancel (by grind)
    have hmul :
        (sumFin k (fun i => (2 * natRat q + 1 - natRat (r i)) / (natRat q * natRat (q + 1))) -
          (natRat (k - rho) / natRat q + natRat rho / natRat (q + 1))) *
          (natRat q * natRat (q + 1)) = 0 := by
      grind
    have hz := rat_eq_zero_of_mul_eq_zero_right hqq1_ne hmul
    grind
  rw [hlin]
  grind

/-- Helper: if every `r_i ≤ m`, then `sumNat k r ≤ k * m`. -/
private theorem sumNat_le_const (k m : Nat) (r : Nat → Nat) (h : ∀ i, i < k → r i ≤ m) :
    sumNat k r ≤ k * m := by
  induction k with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    have hmul : (n + 1) * m = n * m + m := by grind
    omega

/-- Helper: if every `m ≤ r_i`, then `k * m ≤ sumNat k r`. -/
private theorem const_le_sumNat (k m : Nat) (r : Nat → Nat) (h : ∀ i, i < k → m ≤ r i) :
    k * m ≤ sumNat k r := by
  induction k with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    have hmul : (n + 1) * m = n * m + m := by grind
    omega

/-- Helper: if `r_i ≥ m` for all `i < k` and `r_{i0} ≥ m + 1` for some `i0 < k`, then `k * m + 1 ≤ sumNat k r`. -/
private theorem strict_le_sumNat (k m i0 : Nat) (r : Nat → Nat)
    (hi0 : i0 < k) (hge : ∀ i, i < k → m ≤ r i) (hgt : m + 1 ≤ r i0) :
    k * m + 1 ≤ sumNat k r := by
  induction k with
  | zero => omega
  | succ n ih =>
    simp only [sumNat]
    have hmul : (n + 1) * m = n * m + m := by grind
    by_cases heq : i0 = n
    · rw [heq] at hgt
      have h1 := const_le_sumNat n m r (fun i hi => hge i (Nat.lt_succ_of_lt hi))
      omega
    · have h1 := ih (by omega) (fun i hi => hge i (Nat.lt_succ_of_lt hi))
      have h2 := hge n (Nat.lt_succ_self n)
      omega

/-- Helper: if `r_i ≤ m` for all `i < k` and `r_{i0} + 1 ≤ m` for some `i0 < k`, then `sumNat k r + 1 ≤ k * m`. -/
private theorem sumNat_le_strict (k m i0 : Nat) (r : Nat → Nat)
    (hi0 : i0 < k) (hle : ∀ i, i < k → r i ≤ m) (hlt : r i0 + 1 ≤ m) :
    sumNat k r + 1 ≤ k * m := by
  induction k with
  | zero => omega
  | succ n ih =>
    simp only [sumNat]
    have hmul : (n + 1) * m = n * m + m := by grind
    by_cases heq : i0 = n
    · rw [heq] at hlt
      have h1 := sumNat_le_const n m r (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      omega
    · have h1 := ih (by omega) (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      have h2 := hle n (Nat.lt_succ_self n)
      omega

/-- **Theorem 4b (Global Integer Partition Optimality & Balanced `↔` Characterization):**
For EVERY positive integer partition `r` of `d = q * k + rho` (`0 <= rho < k`):
1. `F_bal(d, k) <= F_part(k, r)` (balanced partitions minimize `tr(S^2)` globally!),
2. `F_part(k, r) = F_bal(d, k) <-> (forall i < k, r i = q \/ r i = q + 1)`,
3. `(forall i < k, r i = q \/ r i = q + 1) <-> (forall i j < k, r i <= r j + 1)` (`|r_i - r_j| <= 1`). -/
theorem part_frob_ge_bal_and_iff (d k q rho : Nat) (r : Nat → Nat)
    (hq : 1 ≤ q) (hrho : rho < k) (hd : d = q * k + rho)
    (hpos : ∀ i, i < k → 1 ≤ r i) (hsum : sumNat k r = d) :
    balFrob d k q rho ≤ partFrob k r ∧
    (partFrob k r = balFrob d k q rho ↔ ∀ i, i < k → r i = q ∨ r i = q + 1) ∧
    ((∀ i, i < k → r i = q ∨ r i = q + 1) ↔ ∀ i j, i < k → j < k → r i ≤ r j + 1) := by
  have hex := part_frob_excess_eq d k q rho r hq (Nat.le_of_lt hrho) hd hpos hsum
  have hnn : 0 ≤ sumFin k (fun i => secantExcess q (r i)) :=
    sumFin_nonneg k _ (fun i hi => secant_excess_nonneg q (r i) hq (hpos i hi))
  have hge : balFrob d k q rho ≤ partFrob k r := by grind
  have heq_iff : partFrob k r = balFrob d k q rho ↔ ∀ i, i < k → r i = q ∨ r i = q + 1 := by
    constructor
    · intro heq i hi
      have h0 : sumFin k (fun j => secantExcess q (r j)) = 0 := by grind
      have hterm := sumFin_eq_zero_of_nonneg k (fun j => secantExcess q (r j))
        (fun j hj => secant_excess_nonneg q (r j) hq (hpos j hj)) h0 i hi
      exact (secant_excess_eq_zero_iff q (r i) hq (hpos i hi)).mp hterm
    · intro hbal
      have h0 : sumFin k (fun j => secantExcess q (r j)) = 0 := by
        have hc := sumFin_congr (n := k)
          (f := fun j => secantExcess q (r j))
          (g := fun _ => (0 : Rat))
          (fun j hj => (secant_excess_eq_zero_iff q (r j) hq (hpos j hj)).mpr (hbal j hj))
        rw [hc, sumFin_const]; grind
      grind
  have hdiff_iff :
      (∀ i, i < k → r i = q ∨ r i = q + 1) ↔ ∀ i j, i < k → j < k → r i ≤ r j + 1 := by
    constructor
    · intro hbal i j hi hj
      rcases hbal i hi with hiq | hiq <;> rcases hbal j hj with hjq | hjq <;> omega
    · intro hdiff i hi
      by_cases hlt : r i < q
      · -- Then every r j <= r i + 1 <= q, so sumNat <= k * q, and strictly < k * q since r i <= q - 1!
        have hle_all : ∀ j, j < k → r j ≤ q := fun j hj => by
          have := hdiff j i hj hi; omega
        have hstrict := sumNat_le_strict k q i r hi hle_all (by omega)
        have hmul : k * q = q * k := Nat.mul_comm k q
        omega
      · by_cases hgt : q + 1 < r i
        · -- Then every r j >= r i - 1 >= q + 1, so sumNat >= k * (q + 1) = q * k + k > q * k + rho!
          have hge_all : ∀ j, j < k → q + 1 ≤ r j := fun j hj => by
            have := hdiff i j hi hj; omega
          have hbig := const_le_sumNat k (q + 1) r hge_all
          have hmul : k * (q + 1) = q * k + k := by grind
          omega
        · omega
  exact ⟨hge, heq_iff, hdiff_iff⟩

/-- **Theorem 5 (Complete Two-Stage Welch/LP Attainment `↔` Characterization):**
For EVERY positive integer partition `r` of `d = q * k + rho` (`0 <= rho < k`):
`F_part(k, r) >= F_LP(d, k)`, and equality holds IF AND ONLY IF `rho = 0` (`k | d`) AND
every block has equal rank `r_i = q = d / k`. -/
theorem part_frob_eq_lp_welch_iff (d k q rho : Nat) (r : Nat → Nat)
    (hk : 1 ≤ k) (hq : 1 ≤ q) (hrho : rho < k) (hd : d = q * k + rho)
    (hpos : ∀ i, i < k → 1 ≤ r i) (hsum : sumNat k r = d) :
    lpWelch d k ≤ partFrob k r ∧
    (partFrob k r = lpWelch d k ↔ rho = 0 ∧ ∀ i, i < k → r i = q) := by
  have hgap := general_dk_integrality_gap_eq d k q rho hk hq (Nat.le_of_lt hrho) hd
  have hdich := general_dk_gap_dichotomy d k q rho hk hq hrho hd
  have hpart := part_frob_ge_bal_and_iff d k q rho r hq hrho hd hpos hsum
  have hge : lpWelch d k ≤ partFrob k r := by grind
  constructor
  · exact hge
  · constructor
    · intro heq
      have hbal_eq : partFrob k r = balFrob d k q rho := by grind
      have hgap0 : deltaLP d k q rho = 0 := by grind
      have hrho0 : rho = 0 := hdich.2.1.mp hgap0
      have hbal := hpart.2.1.mp hbal_eq
      refine ⟨hrho0, fun i hi => ?_⟩
      rcases hbal i hi with hiq | hiq1
      · exact hiq
      · -- If some r i = q + 1 while all r j >= q, then sumNat >= k * q + 1 > q * k = d!
        have hge_all : ∀ j, j < k → q ≤ r j := fun j hj => by
          rcases hbal j hj with h1 | h2 <;> omega
        have hstr := strict_le_sumNat k q i r hi hge_all (by omega)
        have hmul : k * q = q * k := Nat.mul_comm k q
        omega
    · intro ⟨hrho0, hall⟩
      have hgap0 : deltaLP d k q rho = 0 := hdich.2.1.mpr hrho0
      have hbal_eq : partFrob k r = balFrob d k q rho :=
        hpart.2.1.mpr (fun i hi => Or.inl (hall i hi))
      grind

/-! ## Section 5: Unbounded Linear Scaling Family & Concrete Exact Witnesses -/

/-- **Theorem 6 (Unbounded Linear Integrality-Gap Family `Delta_LP(3m, 2m) = m / 6`):**
Scaling `(d, k) = (3m, 2m)` (`m >= 1`) scales Theorem 6's `1/6` gap linearly to `m / 6 -> +inf`! -/
theorem linear_gap_scaling_family (m : Nat) (hm : 1 ≤ m) :
    balFrob (3 * m) (2 * m) 1 m - lpWelch (3 * m) (2 * m) = natRat m / 6 := by
  rw [general_dk_integrality_gap_eq (3 * m) (2 * m) 1 m (by omega) (by omega) (by omega) (by omega)]
  unfold deltaLP
  have hsub : 2 * m - m = m := by omega
  rw [hsub]
  have hmpos : 0 < natRat m := natRat_pos (by omega)
  have h3m : natRat (3 * m) = 3 * natRat m := by
    rw [natRat_mul]; simp only [natRat]; grind
  have h1 : natRat 1 = 1 := rfl
  have h2 : natRat 2 = 2 := rfl
  rw [h3m, h1, h2]
  have hden_ne : 3 * natRat m * 1 * 2 ≠ 0 := by grind
  have hc1 : (natRat m * natRat m / (3 * natRat m * 1 * 2)) * (3 * natRat m * 1 * 2) =
      natRat m * natRat m := Rat.div_mul_cancel hden_ne
  have hc2 : (natRat m / 6) * 6 = natRat m := Rat.div_mul_cancel (by grind)
  have hmul : (natRat m * natRat m / (3 * natRat m * 1 * 2) - natRat m / 6) *
      (3 * natRat m * 1 * 2) = 0 := by grind
  have hz := rat_eq_zero_of_mul_eq_zero_right hden_ne hmul
  grind

/-- **Theorem 7 (Concrete Exact Witnesses & `(3, 2)` Cubic Determinant Gap):**
Recovers `(3, 2) -> 1/6`, `(5, 2) -> 1/30`, `(5, 3) -> 1/5`, `(7, 4) -> 3/14`, `(6, 3) -> 0`,
and exact positive cubic determinant gap `(1 + 5/3 * lam)^3 - (1 + 2 lam)(1 + 3/2 * lam)^2 = (1/12) lam^2 + (7/54) lam^3`. -/
theorem concrete_dk_gap_witnesses (lam : Rat) :
    deltaLP 3 2 1 1 = 1 / 6 ∧
    deltaLP 5 2 2 1 = 1 / 30 ∧
    deltaLP 5 3 1 2 = 1 / 5 ∧
    deltaLP 7 4 1 3 = 3 / 14 ∧
    deltaLP 6 3 2 0 = 0 ∧
    (1 + (5 : Rat) / 3 * lam) * (1 + (5 : Rat) / 3 * lam) * (1 + (5 : Rat) / 3 * lam) -
      (1 + 2 * lam) * (1 + (3 : Rat) / 2 * lam) * (1 + (3 : Rat) / 2 * lam) =
      (1 / 12) * lam * lam + (7 / 54) * lam * lam * lam := by
  unfold deltaLP
  simp only [natRat]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

end GeneralSphericalLPGap
