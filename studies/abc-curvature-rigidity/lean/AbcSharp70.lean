import New.Vojta.Abc.AuxiliaryPolynomial
import Theorems.Bridge.GeneralizedFermat
import Theorems.Bridge.Radical
import New.WittVanishing.Atlas.OrderWithModulus
import New.WittVanishing.Interpolant.Subrings
import New.WittVanishing.OneDenominator.Main
import New.WittVanishing.Atlas.Basic
import New.WittVanishing.Gluing.PartitionOfUnity
import New.WittVanishing.JetElimination.Main
import New.Vojta.Abc.Chart

/-!
# Slope-two rational abc and Fermat at 2^(2^70), relative to the pinned upstream development

The first section proves the strict Gibbs count for the sharp parameters by a discrete
first-moment estimate. The middle sections include the tightened vanishing argument
(Range through OnLine), so this file can be checked against the original repo alone.
The last section specializes the chart estimate to ℚ and derives the integer consequences.

Adapted from abc-lean, copyright 2026 Anthropic, PBC, Apache-2.0 (see repo/LICENSE and
repo/NOTICE), the staged sharpening, the chart proof and FermatSharp.
-/

open JetCount Real
open ENNReal (ofReal)
open scoped ENNReal
noncomputable section
namespace Abc.Sharp70
set_option maxHeartbeats 1500000

/-- Count the positive part in unit layers, including the first integer above the cut. -/
private lemma layers (z n : ℕ) :
    ((n - z : ℕ) : ℝ≥0∞) = ∑' j : ℕ, if z + (j + 1) ≤ n then (1 : ℝ≥0∞) else 0 := by
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := n - z)]
  have first : ∀ j ∈ Finset.range (n - z), z + (j + 1) ≤ n := by
    simp only [Finset.mem_range]; intros; omega
  have last (j : ℕ) : ¬ z + (j + (n - z) + 1) ≤ n := by omega
  simp [last, Finset.sum_congr (s₂ := Finset.range (n-z)) (g := fun _ ↦ (1 : ℝ≥0∞))
    rfl (fun j hj ↦ ite_eq_left (first j hj))]

private lemma series {t : ℝ} (ht : 0 < t) :
    ∑' j : ℕ, ofReal (exp (-t)) ^ (j + 1) = ofReal (1 / (exp t - 1)) := by
  have h : exp (-t) < 1 := by simpa
  rw [ENNReal.tsum_geometric_add_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (exp_nonneg _),
    ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (sub_pos.mpr h)]
  congr 1
  rw [exp_neg]
  field_simp

private lemma geometricMean {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, geometricProb t n * n = ofReal (1 / (exp t - 1)) := by
  have count (n : ℕ) : (n : ℝ≥0∞) =
      ∑' j : ℕ, if j + 1 ≤ n then (1 : ℝ≥0∞) else 0 := by simpa using layers 0 n
  simp_rw [count, ← ENNReal.tsum_mul_left, mul_ite, mul_one, mul_zero]
  rw [tsum_comm]
  simp_rw [tsum_ite_geometricProb_eq ht]
  exact series ht

variable {p m : ℕ} [NeZero p] {β : ℝ}

def excess (p m : ℕ) (β : ℝ) (z : ℕ) : ℝ≥0∞ :=
  gibbsMean p m β fun n ↦ (n - z : ℕ)

/-- Summing the discrete tail starting at z+1 avoids an endpoint error. -/
theorem excess_le (hb : 0 < β) (hm : 0 < m) (z : ℕ) :
    excess p m β z ≤ ofReal (m * exp (-β * z) / β) := by
  have tail (j : ℕ) :
      gibbsMean p m β (fun n ↦ if z + (j+1) ≤ n then 1 else 0) ≤
        ofReal (m * exp (-β * z)) * ofReal (exp (-β)) ^ (j+1) := by
    have e : -β * ((z : ℝ) + (↑(j+1 : ℕ) : ℝ)) =
        -β * z + (↑(j+1 : ℕ) : ℝ) * -β := by ring
    have h := gibbsMean_tail_le_tailBound (p := p) hb hm (↑(z + (j+1)) : ℤ)
    rw [tailBound, Int.cast_natCast, Nat.cast_add (R := ℝ) z, e, exp_add, exp_nat_mul, ← mul_assoc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (exp_nonneg _)] at h
    simpa only [Int.ofNat_le] using h
  calc
    _ = ∑' j : ℕ, gibbsMean p m β (fun n ↦ if z + (j+1) ≤ n then 1 else 0) := by
      simp only [excess, gibbsMean, layers, ← ENNReal.tsum_mul_left]
      exact tsum_comm
    _ ≤ _ := by
      refine (tsum_le_tsum tail).trans ?_
      rw [ENNReal.tsum_mul_left, series hb, ← ENNReal.ofReal_mul (by positivity), mul_one_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hb
        (by linarith [add_one_le_exp β]))

private lemma harmonic128 : (543 : ℝ) / 100 ≤ harmonic 128 := by
  have h : (543 : ℚ) / 100 ≤ harmonic 128 := by
    norm_num [harmonic, Finset.sum_range_succ]
  simpa using (Rat.cast_le (K := ℝ)).mpr h

def moment (p m : ℕ) (β : ℝ) : ℝ≥0∞ := gibbsMean p m β fun n ↦ n

private lemma step (hb : 0 < β) :
    moment p (m+1) β = moment p m β +
      (p : ℝ≥0∞) ^ (m+1) * ofReal (1 / (exp ((m+1) * (β * p ^ (m+1))) - 1)) := by
  let t := ((m : ℝ)+1) * (β * p ^ (m+1))
  have ht : 0 < t := by unfold t; positivity [NeZero.pos p]
  have total : ∑' a, geometricProb t a = 1 := by simpa using tsum_ite_geometricProb_eq ht 0
  unfold moment
  rw [gibbsMean_succ]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, gibbsMean_add, gibbsMean_const hb,
    mul_add, tsum_add]
  rw [ENNReal.tsum_mul_right, total, one_mul, ← geometricMean ht, ← ENNReal.tsum_mul_left]
  exact congrArg (_ + ·) (tsum_congr fun i ↦ mul_left_comm ..)

theorem moment_finite (hb : 0 < β) : moment p m β ≠ ⊤ := by
  induction m with
  | zero => simp [moment, gibbsMean_zero]
  | succ m ih => rw [step hb]; finiteness

/-- A geometric variable loses at most one unit to rounding. -/
private lemma rounding {t : ℝ} (ht : 0 < t) : 1 / t ≤ 1 / (exp t - 1) + 1 := by
  have h := add_one_le_exp (-t)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h
  have h' : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  field_simp
  nlinarith

/-- Sum the coordinate means. Each rounding error costs at most p^i. -/
theorem moment_lower (hp : 2 ≤ p) (hb : 0 < β) :
    (harmonic m : ℝ) / β ≤ (moment p m β).toReal + 2 * (p : ℝ)^m := by
  induction m with
  | zero => simp [moment, gibbsMean_zero]
  | succ m ih =>
    let t := ((m : ℝ)+1) * (β * p ^ (m+1))
    have ht : 0 < t := by unfold t; positivity [NeZero.pos p]
    have round := mul_le_mul_of_nonneg_left (rounding ht) (show 0 ≤ (p : ℝ)^(m+1) by positivity)
    have eq : (p : ℝ)^(m+1) * (1 / t) = ((m : ℝ)+1)⁻¹ / β := by
      unfold t
      have h : (0 : ℝ) < p := by positivity [NeZero.pos p]
      field_simp
    rw [eq] at round
    have double : 2 * (p : ℝ)^m ≤ (p : ℝ)^(m+1) :=
      mod_cast (Nat.mul_le_mul_right _ hp).trans (pow_succ' ..).ge
    have pos : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
    rw [harmonic_succ, step hb, ENNReal.toReal_add (moment_finite hb) (by finiteness),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (show 0 ≤ 1 / (exp t - 1) by positivity)]
    push_cast
    rw [add_div]
    linarith only [ih, round, double]

private lemma deficit_finite (hb : 0 < β) (c : ℕ) : meanDeficit p m β c ≠ ⊤ :=
  ((meanDeficit_le_self hb c).trans_lt (by finiteness)).ne

/-- Exact first-moment identity for the truncated count. -/
theorem deficit_identity (hb : 0 < β) (hm : 0 < m) (c : ℕ) :
    (meanDeficit p m β c).toReal + (moment p m β).toReal =
      c + (excess p m β c).toReal := by
  have fin : excess p m β c ≠ ⊤ := ((excess_le hb hm c).trans_lt (by finiteness)).ne
  have eq : meanDeficit p m β c + moment p m β = c + excess p m β c := by
    unfold meanDeficit moment excess
    rw [← gibbsMean_add, ← gibbsMean_const (p := p) (m := m) hb (c : ℝ≥0∞), ← gibbsMean_add]
    exact congrArg (gibbsMean p m β) (funext fun n ↦ by exact_mod_cast
      (show c - n + n = c + (n - c) by omega))
  rw [← ENNReal.toReal_add (deficit_finite hb _) (moment_finite hb), eq,
    ENNReal.toReal_add (by finiteness) fin, ENNReal.toReal_natCast]

/-- Two translated centres, each charged a deficit and a pole term. -/
def Few (p : ℕ) : Prop :=
  let A := p ^ 128
  let B := 512 * A
  let β := log 2 / B
  2 * (meanDeficit p 128 β ((5632 + 256) * A + 1) +
    4 * B * tailBound 128 β (5632 * A : ℕ)) < meanDeficit p 128 β ((5632 + 2473) * A)

/-- At z = 11.5 B + 1 the tail factor is at most 3/64. -/
private lemma small_tail {A : ℕ} (hA : 0 < A) :
    128 * exp (-(log 2 / (↑(512 * A : ℕ) : ℝ)) * ↑(5888 * A + 1 : ℕ)) ≤ 3 / 64 := by
  let B := 512 * A
  have hB : 0 < B := by unfold B; positivity
  let b := log 2 / B
  have hb : 0 < b := by unfold b; positivity
  have h : exp (b * ↑(11 * B : ℕ)) = 2 ^ 11 := JetCount.exp_mul_eq hB 11
  have half : b * ↑(256 * A : ℕ) = log 2 / 2 := by
    unfold b B
    push_cast
    field_simp
    ring
  have he : 4 / 3 ≤ exp (b * ↑(256 * A : ℕ)) := by
    rw [half]
    linarith [add_one_le_exp (log 2 / 2), log_two_gt_d9]
  change 128 * exp (-b * _) ≤ _
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hz : 5888 * A + 1 = 11 * B + 256 * A + 1 := by unfold B; omega
  rw [hz, Nat.cast_add, Nat.cast_add, mul_add, mul_add, exp_add, exp_add, h]
  grw [← he, ← one_le_exp (by positivity)]
  norm_num

private lemma large_mean (hp : 2 ≤ p) :
    4000 * (p : ℝ)^128 ≤ (moment p 128 (log 2 / (↑(512 * p^128 : ℕ) : ℝ))).toReal := by
  let b := log 2 / (↑(512 * p^128 : ℕ) : ℝ)
  have hb : 0 < b := by unfold b; positivity
  have bound := moment_lower (m := 128) hp hb
  have lower : 4002 * (p : ℝ)^128 ≤ (harmonic 128 : ℝ) / b := by
    rw [le_div_iff₀ hb]
    refine le_trans ?_ harmonic128
    unfold b
    push_cast
    have h : (0 : ℝ) < p := by positivity [NeZero.pos p]
    field_simp
    linarith [log_two_lt_d9]
  linarith only [lower, bound]

private lemma small_excess {A : ℕ} (hA : 0 < A) :
    (excess p 128 (log 2 / (↑(512 * A : ℕ) : ℝ)) (5888 * A + 1)).toReal ≤ 35 * A := by
  let b := log 2 / (↑(512 * A : ℕ) : ℝ)
  have hb : 0 < b := by unfold b; positivity
  have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (excess_le (p := p) hb (by decide : 0 < 128) (5888 * A + 1))
  rw [ENNReal.toReal_ofReal (by positivity)] at e
  refine e.trans ((div_le_iff₀ hb).mpr ?_)
  rw [Nat.cast_ofNat]
  refine (small_tail hA).trans ?_
  unfold b
  push_cast
  field_simp
  linarith [log_two_gt_d9]

/-- Strict Gibbs count. The prime cutoff only enters later, in clearing the poles. -/
theorem few_of_two_le {p : ℕ} (hp : 2 ≤ p) : Few p := by
  let : NeZero p := ⟨by omega⟩
  let A := p ^ 128
  let B := 512 * A
  let b := log 2 / B
  let z := 5888 * A + 1
  let w := 8105 * A
  have hA : 0 < A := by unfold A; positivity [NeZero.pos p]
  have hB : 0 < B := by unfold B; positivity
  have hb : 0 < b := by unfold b; positivity
  have pole : 4 * (B : ℝ≥0∞) * tailBound 128 b (5632 * A : ℕ) ≤ (128 * A : ℕ) := by
    calc
      4 * (B : ℝ≥0∞) * tailBound 128 b (5632 * A : ℕ) ≤ 4 * (B : ℝ≥0∞) / 2 ^ 4 := by
        unfold b
        grw [tailBound_le_one_div_two_pow (l := 7) (n := 4) (by decide : 128 = 2^7) hB
          (by unfold B; omega), mul_one_div]
      _ ≤ (128 * A : ℕ) := ENNReal.div_le_of_le_mul (mod_cast by unfold B; omega)
  change 2 * (meanDeficit p 128 b z + 4 * (B : ℝ≥0∞) * tailBound 128 b (5632 * A : ℕ)) <
    meanDeficit p 128 b w
  grw [pole]
  have hz := deficit_finite (p := p) (m := 128) hb z
  apply (ENNReal.toReal_lt_toReal (by finiteness) (deficit_finite hb w)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hz (by finiteness), ENNReal.toReal_natCast]
  have mz := deficit_identity (p := p) hb (by decide : 0 < 128) z
  have mw := deficit_identity (p := p) hb (by decide : 0 < 128) w
  have lo : 4000 * (A : ℝ) ≤ (moment p 128 b).toReal := by
    rw [show (A : ℝ) = (p : ℝ)^128 by simp [A]]
    exact large_mean hp
  have hi : (excess p 128 b z).toReal ≤ 35 * A := small_excess hA
  have hw := ENNReal.toReal_nonneg (a := excess p 128 b w)
  have ha : (1 : ℝ) ≤ A := by exact_mod_cast hA
  rw [show (z : ℝ) = 5888 * (A : ℝ) + 1 by simp [z]] at mz
  rw [show (w : ℝ) = 8105 * (A : ℝ) by simp [w]] at mw
  norm_num only [Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_ofNat]
  -- The surplus is at least (8105 - 2*5888 + 4000 - 70 - 256) A - 2 = 3 A - 2.
  linarith only [mz, mw, lo, hi, hw, ha]

theorem few (p : ℕ) [Fact p.Prime] (_hp : 1800 < p) : Few p :=
  few_of_two_le (Fact.out : p.Prime).two_le

#print axioms few
end Abc.Sharp70
end

section
-- Isolated Wave 3A variant of New.WittVanishing.Range (abc-lean, Apache-2.0).

/-!
# How large the height bound must be

This file defines the range of parameters in which the Witt vanishing theorem (step 8,
`WittVanishing.Main`) holds, `InVanishingRange R a s n Y Λ H`: explicit lower bounds for the height
bound `H`, which fix how later results depend on the degree `d` and discriminant `D` of the number
field `F`. For the atlas, `Y` bounds degrees, `a` the width (`Atlas.width`, a count of variables)
and `Λ ≥ 0` the log house of the coefficients; `n > 0` is the length of Witt vectors and `s < a`
that of the chain. Put `ℓ = 1 + log d`; `log (rootDiscr F) = log |D| / d` and
`degreeDiscrError F κ = ℓ ^ κ + log |D| / d`.

The definition can be read from its docstring alone, but the file is not only bookkeeping: the proof
passes here from `Gluing` to `OneDenominator`.

Main result (`InVanishingRange.exists_hasVanishing`): in the range the theorem for one denominator
holds (`hasVanishing_of_smallInterpolants`, the hard part), in the degree that gluing needs.
For `R = 𝓞 F` and `Y ≥ a, 256 n` it is enough that `H` exceed powers of `Y` times `ℓ ^ (2 ^ 21 n)`
and times `Λ + 8 ℓ + log |D| / d` (`inVanishingRange_top`). One bound
(`inVanishingRange_of_pow_mul_le`): for `Y = y ^ b` with `y ≥ 2`, `b ≥ a, n + 8` and
`κ ≥ b ^ 18`, it is enough that `H ≥ y ^ κ (Λ + ℓ ^ κ + log |D| / d)`. Only abc uses a smaller
order. The numerals are crude.

The arithmetic input is that `R` has *small interpolants* (`SmallInterpolants`): for a fixed `m ≠ 0`
and point `g`, each `m x`, `x ∈ R`, is `P(g)` for a polynomial `P` over `ℤ` hardly larger than `x`
whose derivatives of orders `1` to `n - 1` vanish at `g`; for `R = ℤ` take `P = x`. Such `P` carry
height bounds for digit filtrations from `ℤ` to `R`. Sizes are measured by scales `L ≪ W ≪ J` for
logarithms, degrees and log houses (`HeightScales`), and `SmallInterpolantsAbove n E R` says that
`R` has small interpolants whenever `W J ≥ 8 ℓ + log |D| / d` and `J ≥ 2 (n² + 1) E`. The
*threshold* `E` allows a factor `m` of log house `(n² + 1) E`; for `R = 𝓞 F` it is the Minkowski
threshold.
-/

open NumberField Module Real

namespace WittVanishing

open OrderWithModulus

variable (F : Type) [Field F] [NumberField F]

/-! ### The arithmetic input -/

/-- The ring of critical values of order `n` has small interpolants for all scales `L`, `W`, `J`
(`HeightScales`) with `W J ≥ 8 ℓ + log |D| / d` and `J ≥ 2 (n² + 1)`
(`SmallInterpolantsAbove` with the
threshold `1`). -/
theorem smallInterpolantsAbove_criticalValues (n : ℕ) :
    SmallInterpolantsAbove n 1 (criticalValues F n).toSubring :=
  smallInterpolantsAbove_of_isCriticalValue one_ne_zero
    (by simpa [house] using by positivity) (by simp [criticalValues, IsCriticalValue])

/-- The arithmetic input of the Witt vanishing theorem: subrings of `𝓞 F` with small interpolants,
that is, whose elements agree, up to a fixed factor, to order `n` at a point with polynomials over
`ℤ` of about their size, once the scale `J` exceeds a threshold (`SmallInterpolantsAbove`; examples
at `SmallInterpolants`). It holds for every `F`; as a hypothesis the class lets `F = ℚ`, where an
integer is its own polynomial, avoid the general proof. -/
class HasSmallInterpolants : Prop where
  /-- The whole ring `𝓞 F` has small interpolants above the Minkowski-type constant, which
  involves the discriminant. -/
  top (n) : SmallInterpolantsAbove n (logDegreeRootDiscr F) (⊤ : Subring (𝓞 F))
  /-- Some subring that is given by congruences (`OrderWithModulus`) has them above the threshold
  `1`, and its modulus has mean size at most `n ^ 2 log |D| / d`. So no large factor multiplies
  the discriminant in `InVanishingRange`; `Vojta.Abc.SlopeOne` reads this field. -/
  exists_order (n : ℕ) : ∃ R : OrderWithModulus F,
    placeAverage R.modulusSize ≤ n ^ 2 * log (rootDiscr F) ∧ SmallInterpolantsAbove n 1 R.toSubring

/-- Every number field has subrings of `𝓞 F` whose elements are, up to a fixed factor, values of
small polynomials over `ℤ` with vanishing derivatives (bounds in `SmallInterpolants`). The ring of
all such values (`criticalValues`) is given by congruences, and it contains `m 𝓞 F` for some
`m ≠ 0` of bounded house. -/
instance (priority := low) : HasSmallInterpolants F where
  exists_order n :=
    ⟨_, placeAverage_modulusSize_criticalValues_le F n, smallInterpolantsAbove_criticalValues F n⟩
  top n := by
    -- A small `m ≠ 0` makes all elements of `m 𝓞 F` critical values.
    obtain ⟨m, ne, size_le, flat⟩ := (criticalValues F n).exists_ne_zero_mul_mem
    replace size_le : house (m : F) ≤ exp ((n ^ 2 + 1) * logDegreeRootDiscr F) := by
      grw [size_le, minkowskiThreshold, placeAverage_modulusSize_criticalValues_le,
        log_rootDiscr_le_logDegreeRootDiscr, add_one_mul, add_comm]
    exact smallInterpolantsAbove_of_isCriticalValue ne size_le fun x _ ↦ flat x

/-- For `F = ℚ` the ring `ℤ` serves in both fields: an integer is the value of a constant
polynomial, and the modulus is trivial. This short proof has priority over the general instance. -/
instance : HasSmallInterpolants ℚ where
  top _ := smallInterpolantsAbove_rat
  exists_order _ := ⟨top ℚ, by simp [modulusSize_top], smallInterpolantsAbove_rat⟩

/-! ### The lower bounds for `H` -/

variable {F} {a s n Y : ℕ} {Λ H : ℝ}

/-- The range of parameters in which the Witt vanishing theorem holds over the order `R`: the height
bound `H` is large against the bound `Y` for degrees, the bound `Λ` for the log house of the
constants, and the degree and discriminant of `F`. Here `a` bounds the width of the atlas, `s` is
the length of the vanishing chains and `n` that of the Witt vectors. Put `N = (s + 3) ^ 2 a n` and
`ℓ = 1 + log [F : ℚ]`. For `R = 𝓞 F` see `inVanishingRange_top`. -/
structure InVanishingRange (R : OrderWithModulus F) (a s n Y : ℕ) (Λ H : ℝ) : Prop where
  /-- The Witt vectors have positive length (depth) `n`. -/
  depth_pos : 0 < n
  /-- The bound `Y` is large against the depth. -/
  mul_depth_le : 256 * n ≤ Y
  /-- The bound `a` for the width exceeds the length of the chains and is at most `Y`. -/
  width_mem : a ∈ Set.Ioc s Y
  /-- The bound `Λ` for a log house is not negative. -/
  coeffSize_nonneg : 0 ≤ Λ
  /-- `H ≥ Y ^ (211815584 N) ℓ ^ (2 ^ 21 n)`, so that the scales of the proof exist. -/
  degree_le : Y ^ (211815584 * ((s + 3) ^ 2 * a * n)) * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H
  /-- `R` has small interpolants above a threshold `E ≥ 1` with `H ≥ Y ^ (6464 N) (Λ + E)`, so
  that the constants and the factor `m` of the interpolants are small against `H`. The condition
  reads only the numbers `L`, `W`, `U`, `J` of `HeightScales`, not its cone of filtrations. -/
  exists_threshold : ∃ E, 1 ≤ E ∧ SmallInterpolantsAbove n E R.toSubring ∧
    Y ^ (6464 * ((s + 3) ^ 2 * a * n)) * (Λ + E) ≤ H
  /-- Half of the surplus `H / Y ^ 2` that the theorem asks of the multipliers pays for the mean log
  radius from which adelic boxes meet the modulus of `R`. -/
  minkowskiThreshold_le : R.minkowskiThreshold ≤ H / Y ^ 2 / 2

namespace InVanishingRange

variable {R : OrderWithModulus F} (range : InVanishingRange R a s n Y Λ H)
include range

theorem size_pos : 0 < Y := by linarith [range.mul_depth_le, range.depth_pos]

/-- The height bound `H` exceeds the log house `Λ` of the constants by at least `1`. In
particular `H ≥ 1`. -/
theorem add_one_le : Λ + 1 ≤ H := by
  obtain ⟨E, hE, -, small⟩ := range.exists_threshold
  have nonneg := range.coeffSize_nonneg
  grw [hE, ← small]
  exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (mod_cast range.size_pos))

/-- The real numbers `Y` and `H`, bundled with the lower bounds `256` and `1` (`Magnitudes`). As
`n ≤ Y`, an inequality such as `3 n Y ^ 2 H ≤ Y ^ 4 H` follows by comparing exponents and
coefficients (`Magnitudes.le_monomial`). This bookkeeping serves here and in `Gluing`. -/
def magnitudes : Magnitudes ![256, 1] where
  var := ![Y, H]
  le_var
    | 0 => show (256 : ℝ) ≤ Y from mod_cast by linarith [range.mul_depth_le, range.depth_pos]
    | 1 => show (1 : ℝ) ≤ H by linarith [range.add_one_le, range.coeffSize_nonneg]

/-- The bound `Y` is the first magnitude. -/
instance : range.magnitudes.IsMonomial Y 1 (Pi.single 0 1) := range.magnitudes.isMonomial_var 0

/-- The depth `n` is at most `Y`. -/
instance : range.magnitudes.IsBoundedBy n |1| (Pi.single 0 1) :=
  have le : n ≤ Y := by linarith [range.mul_depth_le]
  range.magnitudes.boundedBy_of_nonneg_of_le (x := Y) (mod_cast le)

/-- The height bound `H` is the second magnitude. -/
instance : range.magnitudes.IsMonomial H 1 (Pi.single 1 1) := range.magnitudes.isMonomial_var 1

theorem height_pos : 0 < H := range.magnitudes.pos_of_isMonomial

/-- Half of the surplus `H / Y ^ 2` is at least `8 ℓ + log |D| / d`, a part of the Minkowski
threshold of `R`. -/
theorem logDegreeRootDiscr_le : logDegreeRootDiscr F ≤ H / Y ^ 2 / 2 :=
  R.logDegreeRootDiscr_le_minkowskiThreshold.trans range.minkowskiThreshold_le

/-- **The scales of the proof exist**, with the filtration cone of steps 4 to 6, which is part of
`HeightScales` (from `AdelicModel.nonempty`, in `DigitHeight.exists_heightScales`). Let the height
bound `H` satisfy the lower bounds of
`InVanishingRange`, where `Y` bounds degrees, `Λ` the log house of constants, `a` the number of
variables, and `s`, `n` are the lengths of chains and Witt vectors.
Put `Q = Y ^ (3232 N)`, `N = (s + 3) ^ 2 a n`, and let `J ≥ H / Q`. Then
`Q Λ ≤ J`, and there are orders of magnitude `L ≪ W ≪ J` (`HeightScales`) with this `J` and with
`W ≥ Q`. At these scales the elements of `R` are, up to a fixed factor, values of integer
polynomials of about their size (`SmallInterpolants`), as `hasVanishing_of_smallInterpolants`
requires. -/
theorem exists_heightScales {Q : ℕ} (hQ : Q = Y ^ (3232 * ((s + 3) ^ 2 * a * n))) {J : ℝ}
    (H_le : H ≤ Q * J) : Q * Λ ≤ J ∧ ∃ S : DigitHeight.HeightScales F n,
      S.J = J ∧ Q ≤ S.W ∧ Nonempty (S.SmallInterpolants R.toSubring) := by
  -- A bound `Q x ≤ H` gives `x ≤ J`. So the lower bounds for `H` give the lower bounds for `J` that
  -- `DigitHeight.exists_heightScales` and `SmallInterpolantsAbove` ask.
  have Y_pos := range.size_pos
  have hn := range.depth_pos
  have le_J {x : ℝ} (le : Q * x ≤ H) : x ≤ J :=
    le_of_mul_le_mul_left (le.trans H_le) (by simp [hQ, Y_pos])
  -- Write `N = A n` and `Q = z ^ (32 * n)`. The number `z` will be a lower bound for the scale `L`;
  -- it is large against `n`, as `Y ≥ 256 n`.
  have A_pos : 0 < (s + 3) ^ 2 * a := by positivity [range.width_mem.1.pos]
  set A := (s + 3) ^ 2 * a
  let z := Y ^ (101 * A)
  have Q_eq : Q = z ^ (32 * n) := by rw [hQ]; ring
  have le_z := calc 2 ^ 21 * n ^ 2
    _ ≤ Y ^ 5 := mod_cast (range.magnitudes.le_monomial : (2 ^ 21 * n ^ 2 : ℝ) ≤ Y ^ 5)
    _ ≤ z := Nat.pow_le_pow_right Y_pos (by omega)
  -- The degree of `F`: the number `Q z ^ (2 ^ 21 n)` is a power of `Y` below `Y ^ (211815584 N)`.
  set ℓ := 1 + log (finrank ℚ F)
  have pow_le_J : (z * ℓ) ^ (2 ^ 21 * n) ≤ J := le_J <|
    calc Q * (z * ℓ) ^ (2 ^ 21 * n)
      _ = Y ^ ((3232 + 101 * 2 ^ 21) * (A * n)) * ℓ ^ (2 ^ 21 * n) := by
          simp only [hQ, z, Nat.cast_pow]
          ring_nf
      _ ≤ Y ^ (211815584 * (A * n)) * ℓ ^ (2 ^ 21 * n) := by
          gcongr _ ^ (?_ * _) * _
          exacts [mod_cast Y_pos, by norm_num]
      _ ≤ H := range.degree_le
  obtain ⟨S, z_le, rfl⟩ : ∃ S : DigitHeight.HeightScales F n, z ≤ S.L ∧ S.J = J :=
    DigitHeight.exists_heightScales hn (by nlinarith only [le_z, hn]) pow_le_J
  have Q_le := calc Q
    _ = z ^ (32 * n) := Q_eq
    _ ≤ S.W := Nat.pow_le_pow_left z_le _
  -- The threshold `E` has `Y ^ (6464 N) (Λ + E) ≤ H`, and `interpolants` asks `2 (n² + 1) E ≤ J`.
  -- Here `Y ^ (6464 N) = Q ^ 2`, and `2 (n² + 1) ≤ z ≤ Q`.
  obtain ⟨E, hE, interpolants, add_le⟩ := range.exists_threshold
  have hΛ := range.coeffSize_nonneg
  have add_le_J : Q * (Λ + E) ≤ S.J := le_J <|
    calc Q * (Q * (Λ + E))
      _ = Y ^ (6464 * (A * n)) * (Λ + E) := by
          simp only [hQ, Nat.cast_pow]
          ring
      _ ≤ H := add_le
  have le_Q := calc 2 * (n ^ 2 + 1)
    _ ≤ z := by nlinarith only [le_z, hn]
    _ ≤ Q := by rw [Q_eq]; exact Nat.le_self_pow (by positivity) z
  have E_le := calc 2 * (n ^ 2 + 1) * E
    _ ≤ Q * E := mul_le_mul_of_nonneg_right (mod_cast le_Q) (by positivity)
    _ ≤ S.J := by linarith [(by positivity : 0 ≤ Q * Λ)]
  have Λ_le : Q * Λ ≤ S.J := by linarith [(by positivity : 0 ≤ Q * E)]
  -- The discriminant is below `H`.
  have discr_le := calc logDegreeRootDiscr F
    _ ≤ H / Y ^ 2 / 2 := range.logDegreeRootDiscr_le
    _ ≤ H := range.magnitudes.le_monomial
    _ ≤ Q * S.J := H_le
    _ ≤ S.W * S.J := mul_le_mul_of_nonneg_right (mod_cast Q_le) S.J_pos.le
  exact ⟨Λ_le, S, rfl, Q_le, interpolants S discr_le E_le⟩

/-- **In the vanishing range the theorem for one denominator holds.** Let `M ≠ 0` in `R` have log
house at most `Y ^ 12 H - 1`. Then there is a natural number `t` with `log t` about `H / Y ^ 8` (see
`Gluing.mul_log_le_surplus`) such that each system of equations in at most `a` variables, of the
degree `Y ^ 20` of `Gluing.gluedSystem`, that is solved with the denominator `M` by integers bounded
by powers of `t`, with constants of log house at most `Λ`, has vanishing chains at arbitrarily large
primes (`HasVanishing`). The whole proof below the gluing of charts enters here. -/
theorem exists_hasVanishing {M : 𝓞 F} (M_mem : M ∈ R.logHouseBall (Y ^ 12 * H - 1))
    (ne_zero : M ≠ 0) : ∃ t : ℕ, log t ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) ∧
      HasVanishing R.toSubring a s n (Y ^ 20) Λ M t := by
  -- Apply `hasVanishing_of_smallInterpolants` in degree `k = Y ^ 20` with `e = k ^ (160 N)`,
  -- `N = (s + 3)² a n`, at scales whose unit `J` is given by `e J = H / Y ^ 8`.
  have Y_pos := range.size_pos
  have hn := range.depth_pos
  obtain ⟨lt_a, a_le⟩ := range.width_mem
  let N := (s + 3) ^ 2 * a * n
  let k := Y ^ 20
  let e := k ^ (160 * N)
  have le_k : 2 ^ 13 * (s + 3) * a * n ≤ k := by
    grw [lt_a, a_le]
    exact_mod_cast (range.magnitudes.le_monomial : (2 ^ 13 * (Y + 3) * Y * n : ℝ) ≤ Y ^ 20)
  have H_pos := range.height_pos
  obtain ⟨J, J_nonneg, unit_eq⟩ : ∃ J ≥ 0, H / Y ^ 8 = e * J :=
    ⟨_, by positivity, (mul_div_cancel₀ _ (by positivity)).symm⟩
  have size_eq : Y ^ 12 * H = k * (e * J) := by simp [k, ← unit_eq, field]
  -- The number `k³ e` is at most `Q = Y ^ (3232 N)`, so `H ≤ Q J`.
  let Q := Y ^ (3232 * N)
  have N_pos : 2 ≤ N := by
    have h1 : 2 ≤ (s + 3) ^ 2 := by nlinarith
    exact h1.trans ((Nat.le_mul_of_pos_right _ lt_a.pos).trans (Nat.le_mul_of_pos_right _ hn))
  have le_Q := calc k ^ 3 * e
    _ = Y ^ (60 + 3200 * N) := by ring
    _ ≤ Q := Nat.pow_le_pow_right Y_pos (by omega)
  have H_le := calc H
    _ ≤ Y ^ 12 * H := range.magnitudes.le_monomial
    _ = (k * e : ℕ) * J := by rw [size_eq, Nat.cast_mul, mul_assoc]
    _ ≤ Q * J := by grw [Nat.le_self_pow three_ne_zero k, le_Q]
  obtain ⟨mul_le, S, rfl, le_W, ⟨interpolants⟩⟩ := range.exists_heightScales rfl H_le
  -- At these scales the constants and the denominator `M` are small enough.
  have Λ_le : Λ ≤ S.J / (k ^ 3 * e : ℕ) := by
    grw [le_div_iff₀' (by positivity), le_Q, mul_le]
    exact range.coeffSize_nonneg
  have M_small : M ∈ R.logHouseBall (k * (e * S.J) - 1) := size_eq ▸ M_mem
  rw [unit_eq]
  exact hasVanishing_of_smallInterpolants interpolants le_k le_rfl (le_Q.trans le_W) Λ_le M_small
    ne_zero

end InVanishingRange

/-- The constant `φ` in Minkowski's theorem is at most `8 ≤ y ^ 3` times the error term
`(1 + log d) ^ κ + log |D| / d`. So `y ^ c (Λ + φ)` is at most `y ^ κ` times the sum of `Λ` and the
error term, if `c + 3 ≤ κ`. -/
theorem pow_mul_add_logDegreeRootDiscr_le (hΛ : 0 ≤ Λ) {y c κ : ℕ} (hy : 2 ≤ y) (hc : c + 3 ≤ κ) :
    y ^ c * (Λ + logDegreeRootDiscr F) ≤ y ^ κ * (Λ + degreeDiscrError F κ) :=
  have one_le := one_le_degreeDiscrError F κ
  calc _ ≤ y ^ c * (2 ^ 3 * (Λ + degreeDiscrError F κ)) := by
        gcongr
        linarith [logDegreeRootDiscr_le_mul_degreeDiscrError F (show 0 < κ by omega)]
    _ ≤ y ^ (c + 3) * (Λ + degreeDiscrError F κ) := by
        grw [pow_add, mul_assoc, show (2 : ℝ) ≤ y from mod_cast hy]
    _ ≤ _ := by
        gcongr
        exact mod_cast by omega

variable [HasSmallInterpolants F]

/-- **The range over the ring of integers.** Two lower bounds on the height bound `H` suffice.
Let `Y ≥ 256 n`, `n > 0`, `s < a ≤ Y`, `Λ ≥ 0`, `N = (s + 3) ^ 2 a n` and `ℓ = 1 + log d`. The
bounds are `H ≥ Y ^ (211815584 N) ℓ ^ (2 ^ 21 n)` and `H ≥ Y ^ (6464 N) (Λ + φ)`, where
`φ = 8 ℓ + log |D| / d` is both the Minkowski threshold and the threshold for interpolants. -/
theorem inVanishingRange_top (hn : 0 < n) (hY : 256 * n ≤ Y) (ha : a ∈ Set.Ioc s Y)
    (hΛ : 0 ≤ Λ) (large : Y ^ (211815584 * ((s + 3) ^ 2 * a * n)) *
      (1 + log (finrank ℚ F)) ^ (2 ^ 21 * n) ≤ H)
    (small : Y ^ (6464 * ((s + 3) ^ 2 * a * n)) * (Λ + logDegreeRootDiscr F) ≤ H) :
    InVanishingRange (.top F) a s n Y Λ H where
  depth_pos := hn
  mul_depth_le := hY
  width_mem := ha
  coeffSize_nonneg := hΛ
  degree_le := large
  exists_threshold := ⟨_, one_le_logDegreeRootDiscr F, HasSmallInterpolants.top n, small⟩
  minkowskiThreshold_le := by
    -- The power of `Y` in `small` is at least `Y ^ 3 ≥ 2 Y ^ 2`.
    have two_le : (2 : ℝ) ≤ Y := mod_cast by omega
    have pos : 0 < (s + 3) ^ 2 * a * n := by positivity [ha.1.pos]
    have le : (Y : ℝ) ^ 2 * 2 ≤ Y ^ (6464 * ((s + 3) ^ 2 * a * n)) := by
      grw [two_le, ← pow_succ]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have one_le := one_le_logDegreeRootDiscr F
    grw [minkowskiThreshold_top, div_div, le_div_iff₀' (by positivity), le, ← small, ← hΛ, zero_add]

/-- **One lower bound for `H` suffices.** Let `0 < n`, `0 ≤ Λ`, `n + 8 ≤ b`, `s < b`, `2 ≤ y`
and `b ^ 18 ≤ κ`. If `H` is at least `y ^ κ (Λ + (1 + log d) ^ κ + log |D| / d)`, it is in the
range of the Witt vanishing theorem over `𝓞 F` (`InVanishingRange`) for atlases of width at most `b`
and polynomials of degree `y ^ b`. -/
theorem inVanishingRange_of_pow_mul_le (hn : 0 < n) (hΛ : 0 ≤ Λ) {b y κ : ℕ} (hb : n + 8 ≤ b)
    (hs : s < b) (hy : 2 ≤ y) (hκ : b ^ 18 ≤ κ)
    (large : y ^ κ * (Λ + degreeDiscrError F κ) ≤ H) :
    InVanishingRange (.top F) b s n (y ^ b) Λ H := by
  -- Check the bounds of `inVanishingRange_top`, where powers of `y ^ b` are powers of `y`.
  -- The exponents are at most `2 ^ 38 b ^ 5`, which is at most `b ^ 18` as `9 ≤ b`.
  have le_κ := calc 2 ^ 38 * b ^ 5
    _ ≤ 9 ^ 13 * b ^ 5 := by omega
    _ ≤ b ^ 13 * b ^ 5 := by
        gcongr
        omega
    _ ≤ κ := by rwa [← pow_add]
  have b_le : b ≤ b ^ 5 := Nat.le_self_pow (by omega) b
  let N := (s + 3) ^ 2 * b * n
  have N_le := calc b * N
    _ ≤ b * ((2 * b) ^ 2 * b * b) := by
        unfold N
        gcongr <;> omega
    _ = 4 * b ^ 5 := by ring
  have exponent_le : b * (211815584 * N) + 3 ≤ κ := by lia
  -- The bound in the degree of `F`.
  let ℓ := 1 + log (finrank ℚ F)
  have ℓ_le : ℓ ^ (2 ^ 21 * n) ≤ Λ + degreeDiscrError F κ := by
    grw [one_add_log_pow_le_degreeDiscrError, ← hΛ, zero_add]
    exact degreeDiscrError_mono F (show 2 ^ 21 * n ≤ κ by omega)
  have degree_le := calc y ^ (b * (211815584 * N)) * ℓ ^ (2 ^ 21 * n)
    _ ≤ y ^ κ * (Λ + degreeDiscrError F κ) := by
        gcongr
        · exact mod_cast by omega
        · omega
    _ ≤ H := large
  -- The bound in Minkowski's constant, which costs the three further factors `y`.
  have threshold_le := calc y ^ (b * (6464 * N)) * (Λ + logDegreeRootDiscr F)
    _ ≤ y ^ κ * (Λ + degreeDiscrError F κ) := pow_mul_add_logDegreeRootDiscr_le hΛ hy (by lia)
    _ ≤ H := large
  -- The side conditions: `y ^ b` is at least `256 n` and `b`.
  have le_size := calc 256 * n
    _ ≤ 2 ^ 8 * 2 ^ n := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ y ^ b := by grw [← pow_add, add_comm, hb, hy]
  rw [pow_mul, ← Nat.cast_pow] at degree_le threshold_le
  exact inVanishingRange_top hn le_size ⟨hs, (Nat.lt_pow_self hy).le⟩ hΛ degree_le threshold_le

end WittVanishing
end

section
-- Isolated Wave 3A variant of New.WittVanishing.Gluing.Defs (abc-lean, Apache-2.0).

/-!
# The numbers that glue the charts

This folder reduces the Witt vanishing theorem (step 8) for many charts to its case of one chart
(`OneDenominator`). A point `x` over a number field `F` is integral at each place in a chart that
depends on the place. A partition of unity into integers turns these local conditions into equations
between algebraic integers, which become the variables of a single chart. Read this file (the
integers, by `PartitionOfUnity`), `GluedSystem` (the single chart), then `Pullback` (back to the
atlas). `WittVanishing.Main` draws the conclusion (`Atlas.exists_vanishingChain`).

The case of one denominator (`HasVanishing`) allows only powers of one integer `M` as denominators,
and has a single multiplier, a power of a number `t ∈ ℕ` that it supplies for `M` (in the proof
prime to `M`). So `M` is made a multiple of all denominators in use, and `t ^ c`, `c = Y¹⁶`, is
split into terms `N_f = K_f λ_f / ϑ`, one for each chart `f` of a family, with `λ_f` its multiplier
and `K_f` an integer of bounded house. Bounds for all `λ_f G` then bound `ϑ t ^ c G = ∑ K_f λ_f G`.
Here `ϑ ∈ F` is a multiple of the multipliers place by place: `ϑ / λ` is integral at a prime, and
small at infinity, for the chart chosen there. Example: `y = a / b` in lowest terms, `|a| > |b|`,
multipliers `y ^ m` (at `∞` and the primes of `b`) and `1`. One may take `ϑ = 1 / b ^ m` and for
`M` a power of `b`; then `t ^ c = K₁ a ^ m + K₂ b ^ m`.

The hypotheses come first (`Gluing`): an atlas, a point `x` over `F` with large
multipliers, an order `R` with modulus `I` (think of `𝓞 F` and `1`); `Y` bounds degrees and counts,
`H` heights. A table of the numbers follows them. Main result (`nonempty_partition`, at the
end): `∑ N_f = t ^ c` with `K_f`, `N_f` and `N_f z_f` in `R` and bounded, `z_f` the coordinates
of the chart. `GluedSystem` takes these integers as variables.
-/

open MvPolynomial NumberField Real Size Fintype

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  (𝒜 : Atlas (𝓞 F) ι δ) (R : OrderWithModulus F) (a s n Y : ℕ) (Λ H : ℝ) (x : ι ⊕ δ → F)

/-- The hypotheses under which the charts of the atlas `𝒜` are glued, by a partition of unity at the
point `x`, into one polynomial system: `H` is large, so that the case of one denominator holds
(`InVanishingRange`), the polynomials of `𝒜` have small degree and norm, and the multipliers `λ`
(common denominators of the charts) are large at `x` on average over the places. The point `x` has
coordinates indexed by `ι` and inverses of the inverted polynomials `𝒜.den` indexed by `δ`; `𝒜.J`
indexes the chart families. All numbers of this file are built from these data. They are the
hypotheses of the Witt vanishing theorem (`Atlas.exists_vanishingChain`). -/
structure Gluing : Prop extends InVanishingRange R a s n Y Λ H where
  /-- The width counts the variables, charts and coordinates of the atlas. -/
  width_le : 𝒜.width ≤ a
  /-- The polynomials of the atlas have degree at most `Y` and `ℓ¹`-norm at most `2 ^ Y` in the
  variables and the elements of `R` of log house at most `Λ` (`smallPolysOver`; in short, they have
  size `Y`). -/
  size : 𝒜.SizeLE Y (R.logHouseBall Λ)
  /-- The coordinates of `x` have height at most `H`, and in each chart family the average of
  `log |λ|_v` exceeds `γ`, the family's bound for weighted degrees in the coordinates of a chart
  (`ChartFamily.γ`), by at least `H / Y ^ 2`. -/
  hasLargeMultipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x

/-! ### The numbers, in the order of construction

| letter | name | meaning | bound |
| --- | --- | --- | --- |
| `ϑ` | `commonMultiple` | one for each family, by Minkowski | `h(ϑ) ≤ 4 Y⁵ H` |
| `Γ` | `projectiveCoord` | `Γ`, `Γ x`, `Γ ϑ` lie in `R` | log house `≤ 5 Y⁶ H` |
| `M` | `integralDenProduct` | `Γ ^ (Y² + 1) ∏ ϑ ∏ den(x)` | log house `< Y¹² H` |
| `t` | `denomBase` | from `HasVanishing` for `M` | `log t` about `H / Y⁸` |
| `K_f`, `N_f`, … | `Partition.term` | `N_f` times `ϑ / λ_f`, `1`, `z_f` | see `Partition.mem` |

The three kinds of numbers of a chart are indexed by `Option (Option CoordIndex)`: `none` for
`ϑ / λ` and `K`, `some none` for `1` and `N`, `some (some i)` for `z_i` and `N z_i`. A polynomial
has *size* `Y` if it is a sum of at most `2 ^ Y` signed products of at most `Y` variables and
elements of `R` of log house at most `Λ` (`smallPolysOver`); numbers are measured by height or log
house. -/

namespace Gluing

/-- The polynomials that the glued chart inverts, in the coordinates `ι` and one more variable for
each chart family `j`, which stands for the common multiple `ϑ_j` of its multipliers. At `i : δ` it
is `𝒜.den i`, and at `j : 𝒜.J` it is that variable, as the partition `N_f = K_f λ_f / ϑ_j` divides
by `ϑ_j`. -/
def extendedDen : δ ⊕ 𝒜.J → MvPolynomial (ι ⊕ 𝒜.J) (𝓞 F) :=
  Sum.elim (fun i ↦ rename .inl (𝒜.den i)) fun j ↦ X (.inr j)

variable {𝒜} {j : 𝒜.J}

/-- Upper bounds for `log |·|_v` at infinite places `v` of the numbers of a chart (`chartValue`). At
`none`, for `ϑ / λ`, it is `-γ - H / Y ^ 2 / 2`, with `γ` the family's bound for weighted degrees;
at `some none`, for `1`, it is `0`; at `some (some i)`, for the coordinate `z_i`, it is the
logarithmic bound `τ` that the family allows it (`coordWeight`). Raised by `Y ^ 16 log t + 1`, they
bound the log houses of the integers `N ϑ / λ`, `N`, `N z` (`Partition.mem`). -/
def logQuotientBound : Option (Option (𝒜.chartFamily j).CoordIndex) → ℝ
  | none => -((𝒜.chartFamily j).γ + H / Y ^ 2 / 2)
  | some o => o.elim 0 (𝒜.chartFamily j).coordWeight

variable {R a s n Y Λ H x} (𝒢 : Gluing 𝒜 R a s n Y Λ H x)
include 𝒢

/-! ### Counts

Inequalities between monomials in `Y` and `H` are decided by `InVanishingRange.magnitudes`. -/

/-- The inverses, coordinates and chart families are together at most `Y` in number. -/
theorem card_le : card δ + card ι + card 𝒜.J ≤ Y := by
  grind [𝒢.width_le, 𝒢.width_mem.2, Atlas.width]

variable (j) in
/-- The numbers `ϑ / λ`, `1`, `z_i` of all charts of a family are at most `Y` in number. -/
theorem card_prod_le :
    card ((𝒜.chartFamily j).ChartIndex × Option (Option (𝒜.chartFamily j).CoordIndex)) ≤ Y := by
  grw [card_prod, card_option, card_option, ← 𝒢.width_mem.2, ← 𝒢.width_le, Atlas.width,
    ← Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ j), ← le_add_self]

variable (j) in
theorem card_chartIndex_le : card (𝒜.chartFamily j).ChartIndex ≤ Y :=
  (Fintype.card_le_of_surjective _ Prod.fst_surjective).trans (𝒢.card_prod_le j)

/-- The polynomial `1` and the coordinates of a chart have size `Y`. -/
theorem coord_mem_smallPolysOver (f : (𝒜.chartFamily j).ChartIndex) :
    ∀ o : Option _, o.elim 1 ((𝒜.chartFamily j).coord f) ∈ smallPolysOver Y (R.logHouseBall Λ) _
  | none => one_mem_smallPolyValues
  | some i => 𝒢.size.coord j f i

/-! ### The common multiples `ϑ` -/

local notation "λ(" f ")" => aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)

omit 𝒢 in
variable (x) in
/-- The numbers of the chart `f` that are asked to be local integers, for a number `ϑ`: the quotient
`ϑ / λ` at `none`, the number `1` at `some none`, and the coordinate `i` of the chart at
`some (some i)`. -/
def chartValue (ϑ : F) (f : (𝒜.chartFamily j).ChartIndex) :
    Option (Option (𝒜.chartFamily j).CoordIndex) → F
  | none => ϑ / λ(f)
  | some o => aeval x (o.elim 1 ((𝒜.chartFamily j).coord f))

variable (j) in
/-- There is `ϑ ≠ 0` such that each place `v` has a chart of the family `j`, with multiplier
`λ ≠ 0`, in which the numbers `ϑ / λ`, `1` and `z` are near `R`: congruent to an element of `R`
modulo `I` if `v` is a prime, and bounded by `logQuotientBound` if `v` is infinite. In particular
`log |ϑ / λ|_v ≤ -γ - H / Y ^ 2 / 2` at infinity, for the bound `γ` of the family. -/
theorem exists_ne_zero_isNear_chartValue : ∃ ϑ ≠ 0, ∀ v : Place F, ∃ f, λ(f) ≠ 0 ∧
    ∀ o, R.IsNear (logQuotientBound Y H o) (chartValue x ϑ f o) v := by
  -- Take the charts with large multipliers. Apply Minkowski's theorem to the log radii
  -- `log |λ|_v`, lowered at the infinite places by `γ` and half of the surplus. The other half
  -- reaches the threshold.
  obtain ⟨chart, near, multiplier_ne, le_mean⟩ := 𝒢.hasLargeMultipliers.exists_chart j
  let r (v : Place F) := log (v.abs λ(chart v)) + v.arch * logQuotientBound Y H (j := j) none
  have finite := hasFiniteSupport_log_abs_apply (λ(·)) chart
  have volume : R.minkowskiThreshold ≤ placeAverage r := by
    rw [placeAverage_add, placeAverage_arch_mul, logQuotientBound]
    linarith [le_mean, 𝒢.minkowskiThreshold_le]
  obtain ⟨ϑ, ne_zero, ϑ_le⟩ : ∃ ϑ ≠ 0, ∀ v : Place F, v.abs ϑ ≤ exp (r v - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (by fun_prop) (by simp [r, add_mem]) volume
  refine ⟨ϑ, ne_zero, fun v ↦ ⟨chart v, multiplier_ne v, fun
    | none => .of_abs_le ?_
    | some none => ?_
    | some (some i) => near v i⟩⟩
  · -- The quotient `ϑ / λ` lies locally in the modulus at a prime, and is small at infinity.
    have pos := v.abs.pos (multiplier_ne v)
    grw [chartValue, map_div₀, div_le_iff₀' pos, ϑ_le, add_sub_assoc, exp_add, exp_log pos]
  · simpa [chartValue] using! R.isNear_one v

variable (j) in
/-- The common multiple `ϑ` of the chart family `j`: a nonzero element of `F`, not an integer in
general, such that each place has a chart, of multiplier `λ`, in which the coordinates and `ϑ / λ`
are near `R`, with `ϑ / λ` at most `exp (-γ - H / Y ^ 2 / 2)` at infinity. It turns the large mean
of `log |λ|_v` into one more local integer `ϑ / λ`, whose bound at infinity more than offsets the
bound `γ` for `λ G`. -/
def commonMultiple : F := (𝒢.exists_ne_zero_isNear_chartValue j).choose

local notation "ϑ" => commonMultiple j 𝒢

theorem commonMultiple_ne_zero : ϑ ≠ 0 :=
  (𝒢.exists_ne_zero_isNear_chartValue j).choose_spec.1

variable (j) in
theorem exists_isNear_chartValue (v : Place F) : ∃ f, λ(f) ≠ 0 ∧
    ∀ o, R.IsNear (logQuotientBound Y H o) (chartValue x ϑ f o) v :=
  (𝒢.exists_ne_zero_isNear_chartValue j).choose_spec.2 v

/-- The coordinates of `x` followed by the numbers `ϑ` of the families (`commonMultiple`). The `ϑ`
join the point as functions are multiplied and divided by them. -/
def extendedPoint : ι ⊕ 𝒜.J → F := Sum.elim (x ∘ .inl) (𝒢.commonMultiple ·)

/-- The extended denominators are invertible at the extended point. -/
theorem extendedDen_mul_inv : ∀ i, aeval 𝒢.extendedPoint (extendedDen 𝒜 i) *
    Sum.elim (x ∘ .inr) (𝒢.commonMultiple ·)⁻¹ i = 1
  | .inl i => by simpa [extendedDen, aeval_rename] using! 𝒢.hasLargeMultipliers.isPoint i
  | .inr j => by simp [extendedDen, extendedPoint, 𝒢.commonMultiple_ne_zero]

/-- The bounds at infinity for `ϑ / λ`, `1` and `z_i` are at most `2 H` in absolute value, as `γ`
and the weights are at most `H`. -/
theorem abs_logQuotientBound_le :
    ∀ o : Option (Option (𝒜.chartFamily j).CoordIndex), |logQuotientBound Y H o| ≤ 2 * H
  | none => by
    grw [logQuotientBound, abs_neg, abs_add_le, 𝒢.hasLargeMultipliers.abs_γ_le]
    exact 𝒢.magnitudes.le_monomial
  | some none => abs_zero.trans_le 𝒢.magnitudes.pos_of_isMonomial.le
  | some (some i) => (𝒢.hasLargeMultipliers.abs_coordWeight_le j i).trans 𝒢.magnitudes.le_monomial

/-! ### Heights -/

/-- The point `x`, with the inverses of the inverted polynomials, has height at most `2 Y ^ 3 H`. -/
theorem affineAbsLogHeight_point_le : affineAbsLogHeight x ≤ Y * (2 * Y ^ 2 * H) := by
  -- There are at most `Y` entries, and an inverse has the height of the inverted polynomial.
  have card_le := 𝒢.card_le
  have pos := 𝒢.height_pos
  have coords_le : affineAbsLogHeight (fun l ↦ x (.inl l)) ≤ Y * H :=
    affineAbsLogHeight_le_mul (by grind [card_sum]) 𝒢.hasLargeMultipliers.height_le
  have entry_le : ∀ l, absLogHeight₁ (x l) ≤ 2 * Y ^ 2 * H
    | .inl l => (𝒢.hasLargeMultipliers.height_le l).trans 𝒢.magnitudes.le_monomial
    | .inr i => calc absLogHeight₁ (x (.inr i))
      _ = absLogHeight₁ (aeval (fun l ↦ x (.inl l)) (𝒜.den i)) := by
          rw [eq_inv_of_mul_eq_one_right (𝒢.hasLargeMultipliers.isPoint i), absLogHeight₁_inv]
          rfl
      _ ≤ Y * (affineAbsLogHeight (fun l ↦ x (.inl l)) + (Λ + 1)) :=
          absLogHeight₁_aeval_le_of_mem_smallPolysOver 𝒢.coeffSize_nonneg (𝒢.size.den i) _
      _ ≤ Y * (Y * H + H) := by grw [coords_le, 𝒢.add_one_le]
      _ ≤ _ := 𝒢.magnitudes.le_monomial
  exact affineAbsLogHeight_le_mul (by grind [card_sum]) entry_le

/-- The value at `x` of a polynomial of size `Y` has height at most `3 Y ^ 4 H`. -/
theorem absLogHeight₁_aeval_le {P : MvPolynomial (ι ⊕ δ) (𝓞 F)}
    (hP : P ∈ smallPolysOver Y (R.logHouseBall Λ) _) :
    absLogHeight₁ (aeval x P) ≤ 3 * Y ^ 4 * H := by
  grw [absLogHeight₁_aeval_le_of_mem_smallPolysOver 𝒢.coeffSize_nonneg hP,
    𝒢.affineAbsLogHeight_point_le, 𝒢.add_one_le]
  exact 𝒢.magnitudes.le_monomial

variable (j) in
/-- The common multiple `ϑ` has height at most `4 Y ^ 5 H`. -/
theorem absLogHeight₁_commonMultiple_le : absLogHeight₁ ϑ ≤ 4 * Y ^ 5 * H := by
  -- At each place `ϑ / λ` is near `R` for some multiplier `λ`. So `ϑ` is at most `λ`, up to a
  -- factor `exp (2 H)` at infinity.
  have pos := 𝒢.height_pos
  have local_le (v : Place F) : v.abs ϑ ≤ exp (v.arch * (2 * H) + log⁺ (⨆ f, v.abs λ(f))) := by
    obtain ⟨f, ne, near⟩ := 𝒢.exists_isNear_chartValue j v
    have quotient_le : v.abs (ϑ / λ(f)) ≤ exp (v.arch * (2 * H)) := by
      grw [← le_of_abs_le (𝒢.abs_logQuotientBound_le none)]
      exact (near none).abs_le
    grw [← div_mul_cancel₀ ϑ ne, map_mul, quotient_le, v.abs_le_exp_posLog_iSup (λ(·)), exp_add]
  -- There are at most `Y` multipliers.
  have multipliers_le : affineAbsLogHeight (λ(·)) ≤ Y * (3 * Y ^ 4 * H) :=
    affineAbsLogHeight_le_mul (𝒢.card_chartIndex_le j) fun f ↦
      𝒢.absLogHeight₁_aeval_le (𝒢.size.mult j f)
  grw [absLogHeight₁_le_placeAverage
      (fun _ ↦ add_nonneg (by positivity) posLog_nonneg) local_le, placeAverage_add,
    placeAverage_arch_mul, ← affineAbsLogHeight_eq_placeAverage, multipliers_le]
  exact 𝒢.magnitudes.le_monomial

/-- In each chart the quotient `ϑ / λ` of the common multiple by the multiplier, the number `1` and
the coordinates (`chartValue`) have height at most `7 Y ^ 5 H`. -/
theorem absLogHeight₁_chartValue_le (f : (𝒜.chartFamily j).ChartIndex) :
    ∀ o, absLogHeight₁ (chartValue x ϑ f o) ≤ 7 * Y ^ 5 * H
  | none => by
    grw [chartValue, absLogHeight₁_div_le, 𝒢.absLogHeight₁_commonMultiple_le,
      𝒢.absLogHeight₁_aeval_le (𝒢.size.mult j f)]
    exact 𝒢.magnitudes.le_monomial
  | some o =>
    (𝒢.absLogHeight₁_aeval_le (𝒢.coord_mem_smallPolysOver f o)).trans 𝒢.magnitudes.le_monomial

/-! ### The common denominator `Γ` and the integer `M` -/

/-- The coordinates of `x` and the common multiples `ϑ` have a common denominator `Γ ≠ 0` such that
`Γ` (at `none`), `Γ x` and `Γ ϑ` lie in `R` and have log house at most `5 Y ^ 6 H`, for the bounds
`Y` for degrees and `H` for heights. -/
theorem exists_projectiveCoord : ∃ y : Option (ι ⊕ 𝒜.J) → 𝓞 F, y none ≠ 0 ∧
    (∀ l, y (some l) = 𝒢.extendedPoint l * y none) ∧
    ∀ o, y o ∈ R.logHouseBall (5 * Y ^ 6 * H) := by
  have pos := 𝒢.height_pos
  have height_le : affineAbsLogHeight 𝒢.extendedPoint ≤ Y * (4 * Y ^ 5 * H) :=
    affineAbsLogHeight_le_mul (by grind [𝒢.card_le, card_sum]) fun
      | .inl l => (𝒢.hasLargeMultipliers.height_le l).trans 𝒢.magnitudes.le_monomial
      | .inr j => 𝒢.absLogHeight₁_commonMultiple_le j
  refine R.exists_projective_coordinates _ ?_
  grw [height_le, 𝒢.minkowskiThreshold_le]
  exact 𝒢.magnitudes.le_monomial

/-- Small projective coordinates `(Γ : Γ x : Γ ϑ)` in `R` for the coordinates of `x` and the common
multiples `ϑ`: a common denominator `Γ ≠ 0` at `none`, and at `some l` its product with the entry
`l`. Through these integers the point `x` enters the glued system. -/
def projectiveCoord : Option (ι ⊕ 𝒜.J) → 𝓞 F := 𝒢.exists_projectiveCoord.choose

theorem projectiveCoord_none_ne_zero : 𝒢.projectiveCoord none ≠ 0 :=
  𝒢.exists_projectiveCoord.choose_spec.1

theorem projectiveCoord_some (l) :
    𝒢.projectiveCoord (some l) = 𝒢.extendedPoint l * 𝒢.projectiveCoord none :=
  𝒢.exists_projectiveCoord.choose_spec.2.1 l

theorem projectiveCoord_mem (o) : 𝒢.projectiveCoord o ∈ R.logHouseBall (5 * Y ^ 6 * H) :=
  𝒢.exists_projectiveCoord.choose_spec.2.2 o

theorem prod_extendedDen_mem (I : Finset (δ ⊕ 𝒜.J)) :
    ∏ i ∈ I, extendedDen 𝒜 i ∈ smallPolysOver (Y ^ 2) (R.logHouseBall Λ) _ :=
  have den_mem : ∀ i, extendedDen 𝒜 i ∈ smallPolysOver Y (R.logHouseBall Λ) _
    | .inl i => rename_mem_smallPolysOver (𝒢.size.den i) _
    | .inr _ => smallPolysOver_mono 𝒢.size_pos subset_rfl (X_mem_smallPolysOver _)
  have card_le : card (δ ⊕ 𝒜.J) ≤ Y := by grind [𝒢.card_le, card_sum]
  smallPolysOver_mono (by grw [I.card_le_univ, card_le, sq]) subset_rfl
    (prod_mem_smallPolyValues_mul fun i _ ↦ den_mem i)

/-- The integer `M`: the product of all numbers that must stay invertible, namely the common
multiples `ϑ` and the values at `x` of the inverted polynomials, made integral by the factor
`Γ ^ (Y ^ 2 + 1)`. It is a nonzero element of `R`. It is a common denominator of `x`, the `ϑ` and
all inverses (`homogenizedDen`). -/
def integralDenProduct : 𝓞 F :=
  eval 𝒢.projectiveCoord (homogenizedDen (Y ^ 2) (extendedDen 𝒜) none .univ)

theorem integralDenProduct_ne_zero : 𝒢.integralDenProduct ≠ 0 := by
  -- It is `Γ ^ (Y ^ 2 + 1)` times the product of the extended denominators, which are invertible.
  have Γ_ne : (𝒢.projectiveCoord none : F) ≠ 0 := mod_cast 𝒢.projectiveCoord_none_ne_zero
  rw [← RingOfIntegers.coe_ne_zero_iff, integralDenProduct, eval₂_comp,
    eval₂_homogenizedDen (𝒢.prod_extendedDen_mem _) _ 𝒢.projectiveCoord_some]
  exact mul_ne_zero Γ_ne <| mul_ne_zero (pow_ne_zero _ Γ_ne) <|
    Finset.prod_ne_zero_iff.2 fun i _ ↦ left_ne_zero_of_mul_eq_one (𝒢.extendedDen_mul_inv i)

/-- The integer `M` lies in `R` and has `log⁺` house at most `Y ^ 12 H - 1`, the bound under
which `InVanishingRange.exists_hasVanishing` supplies a number `t` for `M`. -/
theorem integralDenProduct_mem_logHouseBall :
    𝒢.integralDenProduct ∈ R.logHouseBall (Y ^ 12 * H - 1) := by
  -- It is a polynomial of size `1 + 2 Y ^ 2` in constants and coordinates of log house at most
  -- `B = 5 Y ^ 6 H`.
  let B := 5 * Y ^ 6 * H
  have le : Λ ≤ B := (lt_add_one Λ).le.trans (𝒢.add_one_le.trans 𝒢.magnitudes.le_monomial)
  have value_mem : 𝒢.integralDenProduct ∈ R.logHouseBall ((1 + 2 * Y ^ 2 : ℕ) * (B + 1)) :=
    R.eval_mem_logHouseBall (homogenizedDen_mem (𝒢.prod_extendedDen_mem _) _)
      (𝒢.coeffSize_nonneg.trans le) le 𝒢.projectiveCoord_mem
  refine R.logHouseBall_mono ?_ value_mem
  push_cast
  exact le_sub_iff_add_le.2 𝒢.magnitudes.le_monomial

/-! ### The number `t` and the partition of unity -/

/-- The natural number `t`, with `H / Y ^ 8 ≤ log t ≤ 2 H / Y ^ 8` (`log_mem`), whose powers bound
the integers of `GluedSystem`: their log houses are counted in units of `log t`. It is chosen after
`M`, so that equations solved by such integers with the denominator `M` have vanishing chains
(`hasVanishing`). -/
def denomBase : ℕ :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall 𝒢.integralDenProduct_ne_zero).choose

local notation "t" => denomBase 𝒢

/-- The theorem for one denominator holds for `M` and `t`, in degree `Y ^ 20`. -/
theorem hasVanishing :
    HasVanishing R.toSubring a s n (Y ^ 20) Λ 𝒢.integralDenProduct t :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall
    𝒢.integralDenProduct_ne_zero).choose_spec.2

theorem log_mem : log t ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall
    𝒢.integralDenProduct_ne_zero).choose_spec.1

theorem log_pos : 0 < log t := 𝒢.magnitudes.pos_of_isMonomial.trans_le 𝒢.log_mem.1

/-- The unit `log t` is small against the surplus `H / Y ^ 2` of the multipliers: half of it covers
`(n + 1) log t` for each of `Y ^ 4` factors, and one more `log t`. This is the reason for the target
`H / Y ^ 8`. In `Gluing.Pullback` the first part pays for rounding exponents and for the carries of
Witt vectors, and the last `log t` is the gap that the theorem for one denominator requires. -/
theorem mul_log_le_surplus : ((n + 1) * Y ^ 4 + 1) * log t ≤ H / Y ^ 2 / 2 := by
  grw [𝒢.log_mem.2]
  exact 𝒢.magnitudes.le_monomial

/-- The number `t ^ c`, `c = Y ^ 16`, that is partitioned is large against all heights above. -/
theorem le_mul_log : Y ^ 8 * H ≤ Y ^ 16 * log t := by
  grw [← 𝒢.log_mem.1]
  exact 𝒢.magnitudes.le_monomial

variable (j) in
/-- A partition of unity `t ^ c = ∑ N_f`, `c = Y ^ 16`, over the charts `f` of the family `j`, with
multipliers `λ_f` and coordinates `z` evaluated at `x`. Each `N_f` is a common denominator in its
chart: it comes with the integers `K_f = N_f ϑ / λ_f` and `N_f z`, where `ϑ` is the common multiple
of the family. -/
structure Partition where
  /-- The integers `K_f` at `none`, `N_f` at `some none` and `N_f z_i` at `some (some i)`. -/
  term : (𝒜.chartFamily j).ChartIndex → Option (Option (𝒜.chartFamily j).CoordIndex) → 𝓞 F
  /-- The `N_f` add up to `t ^ c`. -/
  sum_eq : ∑ f, (term f (some none) : F) = t ^ Y ^ 16
  /-- The equations `K_f λ_f / ϑ = N_f` (for `o = none`) and `K_f λ_f z_i / ϑ = N_f z_i` (for
  `o = some i`), with the integers of `term` on the right. -/
  mul_eq (f o) : term f none * (ϑ⁻¹ * (λ(f) * chartValue x ϑ f (some o))) = term f (some o)
  /-- The integers lie in `R`. Up to `exp 1` their conjugates are at most `t ^ c` times the bounds
  for `ϑ / λ_f`, `1` and `z` at infinity (`logQuotientBound`). -/
  mem (f o) : term f o ∈ R.logHouseBall (Y ^ 16 * log t + logQuotientBound Y H o + 1)

variable (j) in
/-- **The partition of `t ^ c`**, for `t = denomBase` and `c = Y ^ 16`. Each family `j` of charts
has integers `K_f`, `N_f`, `N_{f,i}` in `R` with `∑ N_f = t ^ c`, `N_f = K_f λ_f / ϑ` and
`N_{f,i} = K_f λ_f z_{f,i} / ϑ`. With `B = c log t`, their log houses are at most
`B + 1 - γ - H / Y ^ 2 / 2`, `B + 1` and `B + 1 + τ_i`, for the weight `τ_i` of `z_{f,i}`. -/
theorem nonempty_partition : Nonempty (𝒢.Partition j) := by
  -- Apply `exists_partition_of_unity` to `t ^ c` and the numbers `ϑ / λ_f`, `1`, `z_{f,i}` of
  -- the charts. It needs that these are few, and that their heights are small against `c log t`.
  have pos := 𝒢.height_pos
  let Φ := (𝒜.chartFamily j).ChartIndex
  let η := Option (Option (𝒜.chartFamily j).CoordIndex)
  let z (i : Φ × η) := chartValue x ϑ i.1 i.2
  -- There are at most `Y` numbers, each of height at most `7 Y ^ 5 H`.
  have height_le : affineAbsLogHeight z ≤ Y * (7 * Y ^ 5 * H) :=
    affineAbsLogHeight_le_mul (𝒢.card_prod_le j) fun i ↦ 𝒢.absLogHeight₁_chartValue_le i.1 i.2
  -- The number `W = t ^ c` has log house at most `B`, and `B ≥ Y ^ 8 H` (`le_mul_log`).
  let W : 𝓞 F := t ^ Y ^ 16
  let B := Y ^ 16 * log t
  have W_mem : W ∈ R.logHouseBall B := by
    unfold B
    rw [← Nat.cast_pow]
    exact R.pow_mem_logHouseBall (R.natCast_mem_logHouseBall (le_exp_log _)) _
  have large (o : η) :
      card Φ + R.minkowskiThreshold + absLogHeight z ≤ B + logQuotientBound Y H o :=
    calc _ ≤ Y + H / Y ^ 2 / 2 + Y * (7 * Y ^ 5 * H) := by
          grw [𝒢.card_chartIndex_le, 𝒢.minkowskiThreshold_le, absLogHeight_le_affineAbsLogHeight,
            height_le]
      _ ≤ Y ^ 8 * H - 2 * H := le_sub_iff_add_le.2 𝒢.magnitudes.le_monomial
      _ ≤ B + logQuotientBound Y H o :=
          add_le_add 𝒢.le_mul_log (neg_le_of_abs_le (𝒢.abs_logQuotientBound_le o))
  -- Choose a chart for each place. The parts `N f` vanish for the charts that are not chosen, and
  -- their products with the numbers of the chart are small integers `term f o`.
  choose chart ne near using 𝒢.exists_isNear_chartValue j
  obtain ⟨N, sum_eq, unused, integral⟩ : ∃ N : Φ → F, ∑ f, N f = W ∧
      (∀ f ∉ Set.range chart, N f = 0) ∧ ∀ f o,
        ∃ y ∈ R.logHouseBall (B + logQuotientBound Y H o + 1), y = N f * chartValue x ϑ f o :=
    R.exists_partition_of_unity chart near W_mem large
  choose term mem term_eq using integral
  -- The integer `K_f = N_f ϑ / λ_f` gives back `N_f`.
  have cancel (f) : N f * (ϑ / λ(f)) * (ϑ⁻¹ * λ(f)) = N f := by
    obtain zero | ne_zero := eq_or_ne λ(f) 0
    · -- A chart with `λ = 0` is never chosen.
      have unchosen : f ∉ Set.range chart := fun ⟨v, hv⟩ ↦ ne v (by rwa [hv])
      simp [unused f unchosen]
    · field_simp [𝒢.commonMultiple_ne_zero]
  exact ⟨{
    term, mem
    sum_eq := by simpa [term_eq, chartValue, W] using sum_eq
    mul_eq f o := by
      rw [term_eq, term_eq, chartValue]
      linear_combination chartValue x ϑ f (some o) * cancel f }⟩

variable (j) in
/-- The partition of unity of the family `j`. -/
def partition : 𝒢.Partition j := (𝒢.nonempty_partition j).some

end Gluing

end WittVanishing
end
end

section
-- Isolated Wave 3A variant of New.WittVanishing.Gluing.GluedSystem (abc-lean, Apache-2.0).

/-!
# The glued system

This file, in the gluing of charts in step 8 (Witt vanishing theorem; plan in `Gluing.Defs`),
makes one chart of many, with algebraic integers as new variables, and applies the theorem for one
denominator (`HasVanishing`). That theorem concerns polynomial equations with a solution in elements
of an order `R` that are bounded by powers of a natural number `t`, among them `t` itself; its one
multiplier is the power `t ^ Y ^ 20`. One chart is enough for this reason: each family of charts has
a partition `t ^ c = ∑ N_f`, `c = Y ^ 16`, over its charts `f`, where `N_f` is a common denominator
of the coordinates of `f` and `ϑ N_f` is a multiple of its multiplier, for a number `ϑ` of the
family. At a valuation `t ^ c` is at most the largest term, and `Y ^ 4` factors `N_f` clear the
coordinates of this chart and supply its multiplier (`Gluing.Pullback`).

The standing hypothesis `𝒢` and the numbers of `Gluing.Defs` are recalled below. Idea: these
integers are the new variables (table at `Coord`), beside the point `x`, the `ϑ_j` and all inverses
(`Entry`). The equations are the partitions and the products (`gluedSystem`). Main result
(`hasVanishingChain`): the system has vanishing chains at arbitrarily large primes.
`Gluing.Pullback` prepares the way back to the atlas.
-/

open MvPolynomial NumberField Real Size Fintype

noncomputable section

namespace WittVanishing.Gluing

variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  (𝒜 : Atlas (𝓞 F) ι δ) {R : OrderWithModulus F} {a s n : ℕ} (Y : ℕ) {Λ H : ℝ} {x : ι ⊕ δ → F}

/-! ### The data

The hypothesis `𝒢 : Gluing 𝒜 R a s n Y Λ H x` says that the atlas `𝒜` has large multipliers at the
point `x` over `F`, that its polynomials are small, and that `H` is so large that the theorem for
one denominator applies to the order `R` (`InVanishingRange`).
Here `ι` indexes the coordinates and `δ` the inverted polynomials `𝒜.den`; `a`
bounds the number of variables, `Y` degrees and counts, `Λ` the log house of constants, `H` heights;
`s` is the length of the vanishing chains and `n` that of the Witt vectors.

| letter | name | meaning |
| --- | --- | --- |
| `ϑ_j` | `commonMultiple` | locally a multiple of the multipliers `λ_f` of the family `j` |
| `Γ`, `Γ x_l`, `Γ ϑ_j` | `projectiveCoord` | projective coordinates in `R` |
| `M` | `integralDenProduct` | `Γ ^ (Y² + 1)` times the `ϑ_j` and the `𝒜.den` at `x` |
| `t` | `denomBase` | the natural number supplied for `M` |
| `K_f`, `N_f`, `N_f z_{f,i}` | `partition` | `∑ N_f = t ^ Y ^ 16`, `K_f = N_f ϑ_j / λ_f`, in `R` |

The *extended denominators* are the `𝒜.den` and the `ϑ_j`. -/

/-- Indices of the new variables in which all charts of the atlas `𝒜` become one chart. Each stands
for an element of `R` (`value`), which is at most about a power of `t` (`denomExponent`).

| variable | element of `R` | exponent of `t` |
| --- | --- | --- |
| `base`, written `u` | `t` | `1` |
| `clearedCoord` | `Γ`, `Γ x_l`, `Γ ϑ_j` | `Y ^ 16` |
| `partitionTerm` | `K_f`, `N_f`, `N_f z_{f,i}` | `⌈Y ^ 16 + b / log t⌉` |

Here `b` is the logarithmic bound at infinity for `ϑ_j / λ_f`, `1` or `z_{f,i}`
(`logQuotientBound`). For one variable `y` and one family with the multipliers `y ^ m` and `1` and
no coordinates, the elements are `t`, `Γ`, `Γ y`, `Γ ϑ`, `K₁`, `N₁`, `K₂`, `N₂`. -/
inductive Coord : Type
  /-- The variable `u` for `t`. -/
  | base
  /-- The variable for `Γ` at `none`, for `Γ x_l` at `some (inl l)`, and for `Γ ϑ_j` at
  `some (inr j)`. -/
  | clearedCoord (o : Option (ι ⊕ 𝒜.J))
  /-- For the chart `f` of the family `j`, the variable for `K_f = N_f ϑ_j / λ_f` at `none`, for
  `N_f` at `some none`, and for `N_f` times the coordinate `i` of the chart at `some (some i)`. -/
  | partitionTerm (j : 𝒜.J) (f : (𝒜.chartFamily j).ChartIndex)
    (o : Option (Option (𝒜.chartFamily j).CoordIndex))

instance : Fintype (Coord 𝒜) := .ofEquiv _ (proxy_equiv% (Coord 𝒜))

open Coord

/-- Indices for all numbers that the equations between the integers read: the integers themselves
(`Coord`, at `inl (inl l)`), the coordinates of `x` and the common multiples `ϑ_j`, then the
inverses of the `𝒜.den i` and of the `ϑ_j` (at `inr (inr j)`). -/
abbrev Entry : Type := (Coord 𝒜 ⊕ ι ⊕ 𝒜.J) ⊕ δ ⊕ 𝒜.J

/-- The inclusion of the variables of the atlas `𝒜`, for the coordinates of `x` and the inverses of
the `𝒜.den i`, in the entries. -/
abbrev ofAtlas : ι ⊕ δ → Entry 𝒜 := Sum.map (.inr ∘ .inl) .inl

variable {𝒜 Y} (𝒢 : Gluing 𝒜 R a s n Y Λ H x)
include 𝒢

/-! ### Exponents of `t` -/

local notation "t" => denomBase 𝒢

/-- The weight `c_l` of the variable `l`: the integer for which it stands has house at most
`exp 1 * t ^ c_l` (`value_mem`), `t = denomBase`, and the theorem for one denominator divides it by
`t ^ c_l`. It is `1` for `t`. For `Γ`, `Γ x_l`, `Γ ϑ_j` it is the exponent `c = Y ^ 16` of the
partition, a crude bound. For `K_f`, `N_f`, `N_f z_{f,i}` it is `⌈c + b / log t⌉`, where `b` is the
bound for `log |ϑ_j / λ_f|`, `log |1|`, `log |z_{f,i}|` at infinite places (`logQuotientBound`). -/
def denomExponent : Coord 𝒜 → ℕ
  | base => 1
  | clearedCoord _ => Y ^ 16
  | partitionTerm _ _ o => ⌈Y ^ 16 + logQuotientBound Y H o / log t⌉₊

/-- The exponents satisfy `0 < c_l ≤ 2 Y ^ 16`. The upper bound gives
`c_l + (1 + Y ^ 2) Y ^ 16 ≤ Y ^ 20`, which `PolynomialSystem.add_le` asks of `gluedSystem`. -/
theorem denomExponent_mem : ∀ l, 𝒢.denomExponent l ∈ Set.Ioc 0 (2 * Y ^ 16)
  | base => ⟨one_pos, mod_cast (𝒢.magnitudes.le_monomial : (1 : ℝ) ≤ 2 * Y ^ 16)⟩
  | clearedCoord _ => ⟨pow_pos 𝒢.size_pos _, Nat.le_mul_of_pos_left _ two_pos⟩
  | partitionTerm _ _ o => by
    -- In units of `log t` the bound `b` at infinity is at most `Y ^ 16 / 2` in absolute value.
    let b := logQuotientBound Y H o
    have small : |b / log t| ≤ Y ^ 16 / 2 := by
      rw [abs_div, abs_of_pos 𝒢.log_pos, div_le_iff₀ 𝒢.log_pos]
      calc |b| ≤ 2 * H := 𝒢.abs_logQuotientBound_le o
        _ ≤ Y ^ 8 * H / 2 := 𝒢.magnitudes.le_monomial
        _ ≤ Y ^ 16 / 2 * log t := by linarith [𝒢.le_mul_log]
    have pos : (0 : ℝ) < Y ^ 16 := 𝒢.magnitudes.pos_of_isMonomial
    rw [Set.mem_Ioc, denomExponent, Nat.ceil_pos, Nat.ceil_le]
    push_cast
    constructor <;> linarith [abs_le.1 small]

/-- Rounding up adds at most `1` to the exponent. -/
theorem denomExponent_partitionTerm_le {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
    𝒢.denomExponent (partitionTerm j f o) ≤ Y ^ 16 + logQuotientBound Y H o / log t + 1 :=
  (Nat.ceil_lt_add_one (Nat.ceil_pos.1 (𝒢.denomExponent_mem (partitionTerm j f o)).1).le).le

/-! ### Relations -/

omit 𝒢 in
/-- Polynomials whose values are the integers that the partition of unity attaches to the chart `f`.
Let `λ` be the multiplier and `z` the coordinates of the chart, `ϑ` the common multiple of its
family (`inr (inr j)` is the index of `1 / ϑ`) and `K` the variable for `N ϑ / λ`, where `N` is the
term of the partition. The polynomials are `K` at `none`, `K λ / ϑ` (for `N`) at `some none`, and
`K λ z_i / ϑ` (for `N z_i`) at `some (some i)`. -/
def chartProduct {j : 𝒜.J} (f : (𝒜.chartFamily j).ChartIndex)
    (o : Option (Option (𝒜.chartFamily j).CoordIndex)) : MvPolynomial (Entry 𝒜) (𝓞 F) :=
  X (.inl (.inl (partitionTerm j f none))) *
    match o with
    | none => 1
    | some o => X (.inr (.inr j)) *
        rename (ofAtlas 𝒜) ((𝒜.chartFamily j).multiplier f * o.elim 1 ((𝒜.chartFamily j).coord f))

omit 𝒢 in
variable (Y) in
/-- The equations that tie the new variables to the charts, indexed by the variables. The variable
for `K_f`, `N_f` or `N_f z_{f,i}` equals the product that gives this integer (`chartProduct`). For
each family `j` the power `u ^ Y ^ 16` (`base`) equals `∑ N_f`; this is the partition of unity, and
it is listed under the variable for `Γ ϑ_j`. The other equations are `0 = 0`. -/
def relation : Coord 𝒜 → MvPolynomial (Entry 𝒜) (𝓞 F)
  | clearedCoord (some (.inr j)) =>
      X (.inl (.inl base)) ^ Y ^ 16 - ∑ f : (𝒜.chartFamily j).ChartIndex, chartProduct f (some none)
  | partitionTerm j f o => X (.inl (.inl (partitionTerm j f o))) - chartProduct f o
  | _ => 0

/-- The glued system: one chart that replaces all charts of the atlas, for Witt vectors of length
`n`, chains of length `s` and the degree `Y ^ 20`. Its point is `x` with the `ϑ_j`. It inverts the
`𝒜.den i` and the `ϑ_j` (`extendedDen`), at most `Y` polynomials of degree at most `Y`, so their
product has degree at most `Y ^ 2`. Its variables `l` (`Coord`) have the weights `denomExponent l`
and satisfy `relation`. The multiplier (`PolynomialSystem.atlas`) is `u ^ Y ^ 20`, where
`u ^ Y ^ 16` has the value `∑ N_f` in each family: in `Gluing.Pullback` one of the `Y ^ 4` factors
`N_f = K_f λ_f / ϑ_j` supplies the multiplier `λ_f`, and the others clear the coordinates of the
chart `f`. -/
abbrev gluedSystem : PolynomialSystem F (Coord 𝒜) n s (Y ^ 20) where
  denomExponent := 𝒢.denomExponent
  u := base
  PointIndex := ι ⊕ 𝒜.J
  DenIndex := δ ⊕ 𝒜.J
  proj := clearedCoord
  den := extendedDen 𝒜
  denDegree := Y ^ 2
  relation := relation Y
  denomExponent_pos l := (𝒢.denomExponent_mem l).1
  denomExponent_u := rfl
  denomExponent_proj _ := rfl
  add_le l := by
    grw [(𝒢.denomExponent_mem l).2, denomExponent]
    rify
    exact 𝒢.magnitudes.le_monomial

omit [NumberField F] 𝒢 in
/-- The number of new variables is at most the count `Atlas.width`. -/
theorem card_coord_le : card (Coord 𝒜) ≤ 𝒜.width := by
  rw [← card_congr (proxy_equiv% (Coord 𝒜))]
  simp +arith [Atlas.width]

/-- The products `K`, `K λ / ϑ`, `K λ z_i / ϑ` of a chart (`chartProduct`) have degree at most
`k = 2 + 2 Y` and `ℓ¹`-norm at most `2 ^ k` in the entries and elements of `R` of log house at most
`Λ`, as sizes add in a product. -/
theorem chartProduct_mem_smallPolysOver {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
    chartProduct f o ∈ smallPolysOver (1 + (1 + (Y + Y))) (R.logHouseBall Λ) _ := by
  -- The first factor is the variable `K`.
  refine mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) ?_
  match o with
  | none => exact one_mem_smallPolyValues
  | some o =>
    -- The others are the entry `1 / ϑ` and `λ z`, with `z = 1` or a coordinate.
    let ρ := 𝒜.chartFamily j
    have product_mem :
        ρ.multiplier f * o.elim 1 (ρ.coord f) ∈ smallPolysOver (Y + Y) (R.logHouseBall Λ) _ :=
      mul_mem_smallPolyValues_add (𝒢.size.mult j f) (𝒢.coord_mem_smallPolysOver f o)
    exact mul_mem_smallPolyValues_add (X_mem_smallPolysOver _)
      (rename_mem_smallPolysOver product_mem _)

/-- Each equation of the glued system (`relation`) has degree at most `k = Y ^ 20`, the degree of
the system, and `ℓ¹`-norm at most `2 ^ k` in the entries and elements of `R` of log house at most
`Λ`, as `IsSolution` asks. -/
theorem relation_mem_smallPolysOver (l : Coord 𝒜) :
    relation Y l ∈ smallPolysOver (Y ^ 20) (R.logHouseBall Λ) _ := by
  -- Each equation is a difference of two polynomials of sizes below `Y ^ 20`.
  have size_le : Y ^ 16 + 3 * Y + 3 ≤ Y ^ 20 := by
    rify
    exact 𝒢.magnitudes.le_monomial
  fun_cases relation Y l with
  | case1 j =>
    -- The partition: `u ^ Y ^ 16` minus a sum of at most `Y` products.
    let Φ := (𝒜.chartFamily j).ChartIndex
    have sum_mem : ∑ f : Φ, chartProduct f (some none) ∈
        smallPolysOver (1 + (1 + (Y + Y)) + card Φ) (R.logHouseBall Λ) _ :=
      sum_mem_smallPolyValues_add_card fun f _ ↦ 𝒢.chartProduct_mem_smallPolysOver f _
    exact sub_mem_smallPolyValues_of_lt (X_pow_mem_smallPolysOver ..) sum_mem
      (by lia [𝒢.card_chartIndex_le j])
  | case2 j f o =>
    -- A variable, of size `1`, minus one product.
    exact sub_mem_smallPolyValues_of_lt (X_mem_smallPolysOver _)
      (𝒢.chartProduct_mem_smallPolysOver f o) (by lia)
  | case3 => exact zero_mem_smallPolyValues

/-! ### The point -/

/-- The element of `R` for which a new variable stands. For `base` it is the number `t`, for
`clearedCoord` a projective coordinate of the point, and for `partitionTerm` an integer of a
partition of unity. -/
def value : Coord 𝒜 → 𝓞 F
  | base => t
  | clearedCoord o => 𝒢.projectiveCoord o
  | partitionTerm j f o => (𝒢.partition j).term f o

/-- The integer for which the variable `l` stands has `log⁺` house at most
`denomExponent l * log t + 1`. -/
theorem value_mem : ∀ l, 𝒢.value l ∈ R.logHouseBall (𝒢.denomExponent l * log t + 1)
  | base => R.natCast_mem_logHouseBall ((le_exp_log t).trans (by simp [denomExponent]))
  | clearedCoord o => by
    refine R.logHouseBall_mono ?_ (𝒢.projectiveCoord_mem o)
    calc 5 * Y ^ 6 * H ≤ Y ^ 8 * H := 𝒢.magnitudes.le_monomial
      _ ≤ Y ^ 16 * log t := 𝒢.le_mul_log
      _ ≤ _ := by simp [denomExponent]
  | partitionTerm j f o => by
    -- The exponent is `Y ^ 16 + b / log t` rounded up.
    let b := logQuotientBound Y H o
    refine R.logHouseBall_mono ?_ ((𝒢.partition j).mem f o)
    calc Y ^ 16 * log t + b + 1 = (Y ^ 16 + b / log t) * log t + 1 := by field [𝒢.log_pos.ne']
      _ ≤ ⌈Y ^ 16 + b / log t⌉₊ * log t + 1 := by grw [← Nat.le_ceil]

/-- The solution of the glued system over `F`: the integers `value`, followed by `x`, the `ϑ_j` and
the inverses. -/
def point : Entry 𝒜 → F :=
  Sum.elim (Sum.elim (𝒢.value ·) 𝒢.extendedPoint) (Sum.elim (x ∘ .inr) (𝒢.commonMultiple ·)⁻¹)

/-- The relations vanish at the values over `F`. -/
theorem aeval_relation_eq_zero (l) : aeval 𝒢.point (relation Y l) = 0 := by
  -- The products have the values that their names say.
  have atlas_eq : 𝒢.point ∘ ofAtlas 𝒜 = x := by ext (_ | _) <;> rfl
  have product_eq {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
      aeval 𝒢.point (chartProduct f o) = (𝒢.partition j).term f o := by
    cases o with
    | none => simp [chartProduct, point, value]
    | some o =>
      -- This is `K λ z / ϑ = N z`, with `z = 1` or a coordinate.
      simpa only [chartProduct, map_mul, aeval_rename, atlas_eq, aeval_X] using!
        (𝒢.partition j).mul_eq f o
  fun_cases relation Y l with
  | case1 j =>
    -- This is `t ^ c - ∑ N_f = 0`.
    simp only [map_sub, map_sum, product_eq]
    simp [point, value, Partition.sum_eq]
  | case2 j f o =>
    -- The variable stands for the value of the product.
    rw [map_sub, product_eq]
    simp [point, value]
  | case3 => exact map_zero _

/-- The numbers `point` (the integers `value`, then `x`, the `ϑ_j` and the inverses) solve the
relations of `gluedSystem` in the sense of `IsSolution`: the integer for `l` lies in `R` and has
house at most `exp 1 * t ^ c_l`, the variable `u` has the value `t = denomBase`, the common
denominator has the value `M = integralDenProduct`, and constants have log house at most `Λ`. -/
theorem isSolution_gluedSystem :
    𝒢.gluedSystem.IsSolution R.toSubring t Λ 𝒢.integralDenProduct 𝒢.value 𝒢.point where
  den_mem := 𝒢.prod_extendedDen_mem
  relation_mem := 𝒢.relation_mem_smallPolysOver
  mem := 𝒢.value_mem
  isPoint i := by simpa only [eval₂_rename] using! 𝒢.extendedDen_mul_inv i
  apply_inl _ := rfl
  apply_proj := 𝒢.projectiveCoord_some
  eval_den := rfl
  aeval_relation := 𝒢.aeval_relation_eq_zero
  apply_u := rfl

/-- **The glued system has vanishing chains.** For each natural number `N` there is a prime `p > N`
with a vanishing chain of length `s` and degree `Y ^ 20` for the one chart of `gluedSystem`: a Witt
vector point mod `p`, sets `T i` of valuations and a point `π`, such that a polynomial of at most
this degree in the Witt coordinates whose poles `u ^ Y ^ 20` clears on `T i` is small on
`T (i + 1)` and, for `i < s`, vanishes at `π`. On all `T i` the relations of the system are small to
order `Y ^ 20` (`PolynomialSystem.HasVanishingChain`). -/
theorem hasVanishingChain : ∀ N, 𝒢.gluedSystem.HasVanishingChain N :=
  -- The number `t` was chosen to serve all systems with this length, depth and degree.
  𝒢.hasVanishing (Coord 𝒜) 𝒢.gluedSystem (by grw [card_coord_le, 𝒢.width_le]) _ _
    𝒢.isSolution_gluedSystem

end WittVanishing.Gluing
end
end

section
-- Isolated Wave 3A variant of New.WittVanishing.Gluing.Pullback (abc-lean, Apache-2.0).

/-!
# From the glued chart back to the atlas

This file transfers valuation bounds from many charts to the one chart that replaces them in the
Witt vanishing theorem (step 8). Over a number field `F`, an *atlas* `𝒜` consists of families of
*charts* `f`: polynomial coordinates with a *multiplier* `λ_f`, a common denominator. Each family
has a number `ϑ ≠ 0` and a partition `t ^ c = ∑ N_f`, `t ∈ ℕ`, with `N_f` and `N_f ϑ / λ_f`
integral. The *glued chart* (`GluedSystem`) has variables for such integers as coordinates, `u` for
`t`, and the multiplier `u ^ (E c)`, `E` large. Mod `p` these numbers become Witt vectors of length
`n` over an `𝔽̄_p`-algebra `S`, by a vanishing chain of the glued chart (recalled below);
`ȳ = y₀ ^ p ^ (n - 1)`. A family *clears the poles* of `G ∈ S` at a valuation if each `λ̄_f G` is
bounded there like a polynomial of given degree and weighted degree in the coordinates of `f`
(`ClearsPoles`). Main result (`clearsPoles_gluedSystem_of_clearsPoles`): at a valuation where the
equations of the glued chart have very small values, and for `G` of bounded degree, the glued chart
clears the poles of `G` if a family of `𝒜` clears those of `G / ϑ̄`. Idea: bound `N̄_f ^ E G` chart
by chart, then pass to `ū ^ (E c) G` by the ultrametric inequality. `WittVanishing.Main` deduces
that `𝒜` has vanishing chains.
-/

open MvPolynomial NumberField WittJet WittVector Valuation Real Size

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  {𝒜 : Atlas (𝓞 F) ι δ} {R : OrderWithModulus F} {a s n Y : ℕ} {Λ H : ℝ} {x : ι ⊕ δ → F}

namespace Gluing

open Coord

variable {𝒢 : Gluing 𝒜 R a s n Y Λ H x} (𝒯 : 𝒢.gluedSystem.atlas.VanishingChain n s (Y ^ 20))

/-! ### The glued system recalled

The hypothesis `𝒢` (`Gluing`) collects the assumptions of the Witt vanishing theorem at the point
`x` over `F`; `Y` bounds degrees and counts, `H` heights. A chart `f` of the family `j` has
coordinates `z_i` of weights `τ_i` and a multiplier `λ_f`, and `γ` is the family's bound for
weighted degrees. The mean of `log |λ(x)|_v` over the places exceeds `γ` by at least `H / Y ^ 2`,
the *surplus*. Half of it covers the Minkowski threshold `φ` of the order `R` in the choice of `ϑ`.
The numbers over `F` are these.

| letter | name | meaning |
| --- | --- | --- |
| `η` | `H / Y ^ 2 / 2` | the other half of the surplus |
| `ϑ` | `commonMultiple` | `ϑ / λ_f` is integral, or `≤ exp (-γ - η)` at `∞`, where `f` is chosen |
| `t` | `denomBase` | a natural number, with `log t` about `H / Y ^ 8` |
| `u`, `c` | `base`, `Y ^ 16` | the variable for `t`, and the exponent in `t ^ c = ∑ N_f` |
| `K_f`, `N_f`, `N_f z_i` | `partitionTerm j f o` | integers, with `K_f = N_f ϑ / λ_f` |
| `c_l` | `denomExponent` | the integer for the variable `l` is at most about `t ^ c_l` |

The index `o` is `none` for `K_f`, `some none` for `N_f` and `some (some i)` for `N_f z_i`. The new
variables `l` (`Coord`) stand for these integers, for `u` and for projective coordinates
`(Γ : Γ x : Γ ϑ)`. They are the coordinates of the glued chart, of weights `c_l + n`; its multiplier
is `u ^ (E c)` and its weight bound `E c - 1`. The equations (`relation`) say that
`u ^ c = ∑ K_f λ_f / ϑ` for each family and that the variables for `N_f` and `N_f z_i` equal
`K_f λ_f / ϑ` and `K_f λ_f z_i / ϑ` (`chartProduct`). A point of the glued chart lists the variables
(at `inl (inl l)`), then `x`, the `ϑ` and the inverses (`Entry`); so it contains a point of `𝒜`
(`ofAtlas`).

Example over `ℚ`: `x = A / B` in lowest terms, `|A| > |B|`, and two charts without coordinates, with
the multipliers `x ^ m` and `1`. For `ϑ = 1 / B ^ m` the terms are `N₁ = K₁ A ^ m` and
`N₂ = K₂ B ^ m`, and `u ^ c ϑ G = K₁ x ^ m G + K₂ G`: bounds for `λ₁ G` and `λ₂ G` bound
`u ^ c ϑ G`. Further factors `u ^ c` are needed only as denominators for the coordinates of the
charts.

The vanishing chain `𝒯` consists of a prime `p`, a Witt vector point over `S`, sets `T i` of
valuations and a map `π : S → 𝔽̄_p`: a function of bounded degree whose poles are cleared on `T i`
is very small on `T (i + 1)` and, for `i < s`, vanishes at `π`. Mod `p` the letters above stand for
the Witt vectors at this point, `q = p ^ (n - 1)` and `ȳ = y₀ ^ q` (`ghostComponent`). The set
`v.ball 𝔽̄_[𝒯.p] r` is where `log v ≤ r`, and `y` has *size* at most `r` if `log v (y_k) ≤ r p ^ k`
for `k < n` (`WittSizeLE`). In `V = (v, h)` the entries of the point have size at most `h` at the
valuation `v` (`BoundedValuation`). The *degree* of `G ∈ S` is that of a
polynomial in the Witt coordinates of the point, where the coordinate `k` counts `p ^ k / q`
(`valuesDegreeLE`). The chain `𝒯` has the degree `Y ^ 20 = E c`, and that of `𝒜` will have
`Y ^ 2`. -/

local notation "t" => denomBase 𝒢

local notation "q" => (Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1)

/-- The ring map `y ↦ ȳ = y₀ ^ q`. -/
local notation "bar" => ghostComponent (n - 1)

/-- The exponent of `u ^ c` in the multiplier of the glued chart. A family clears poles in degree
`Y ^ 2`, and division of Witt vectors takes `n + 1` factors `N_f` for each degree; so
`E - 1 ≥ (n + 1) Y ^ 2` factors are a denominator for polynomials in the coordinates of a chart. The
last factor `N_f = K_f λ_f / ϑ` supplies the multiplier. -/
local notation "E" => (Y ^ 4 : ℕ)

/-- The Witt vector that stands for `1 / ϑ` in the point `𝒯.x` of the vanishing chain `𝒯` of the
glued chart. Here `ϑ ≠ 0` is the number of the family `j` (`commonMultiple`): each place has a chart
with `ϑ / λ(x)` integral there, or small if the place is infinite. Below, `G / ϑ̄` means `G` times
`ȳ` for this vector `y`; poles of `G / ϑ̄` on the atlas are compared with those of `G` on the glued
chart. -/
abbrev commonMultipleInv (j : 𝒜.J) : WittVector 𝒯.p 𝒯.S := 𝒯.x (.inr (.inr j))

variable {𝒯} {j : 𝒜.J} {G : 𝒯.S} {V : BoundedValuation n 𝒯.x}

/-! ### From the charts of a family to the glued chart

Standing hypotheses at `V = (v, h)`. By `rel_le` the equations of the glued system have size at most
`-Y ^ 20 h`; the case of one denominator gives this on all sets `T i` of `𝒯` (`hasVanishingChain`).
By `cleared` the family `j` clears the poles of `G / ϑ̄` in degree `Y ^ 2` at the point of `𝒜`. The
argument has two steps.
1. In each chart `N̄_f ^ E G` is bounded like a polynomial of weight `E c - 1` in the new variables.
   The surplus is used here: it makes the weight less than the exponent `E c` in `u ^ (E c)`.
2. The ultrametric inequality passes from the `N̄_f` to `ū ^ c`.

The three theorems are step 2, the estimate behind step 1, and both steps together. -/

variable (rel_le : ∀ l,
  V.v.WittSizeLE 𝔽̄_[𝒯.p] n (-((Y ^ 20 : ℕ) * V.bound)) (𝒯.value (relation Y l)))
include rel_le

/-- The Witt vector for the term `N_f` of the partition (a summand, in the names below): the value
of the product `K_f λ_f / ϑ`. -/
local notation "N(" f ")" =>
  Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))

/-- **From the terms to the sum.** Let `G` have degree at most `Y ^ 20`, and let `r ≥ 0`. If
`log v (N̄_f ^ E G) ≤ r` for all charts `f` of the family `j`, then `log v (ū ^ (E c) G) ≤ r`. Over
`F` the power `u ^ c` of the variable `u` for `t` (`base`) is the sum of the `N_f`; for the Witt
vectors this is true up to an error `e` of size (`WittSizeLE`) at most `-Y ^ 20 h`, `h = V.bound`
(`rel_le`). Then `ē G` is integral at `v` by the bound for the degree. -/
theorem ghostComponent_base_pow_mul_mem_ball (hG : G ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x)
    {r : ℝ} (hr : 0 ≤ r) (summand_mem : ∀ f, bar N(f) ^ E * G ∈ V.v.ball 𝔽̄_[𝒯.p] r) :
    bar (𝒯.x (.inl (.inl base))) ^ Y ^ 20 * G ∈ V.v.ball 𝔽̄_[𝒯.p] r := by
  -- The power `ū ^ c` is the value `error` of its relation plus the terms `N̄_f`. The relation
  -- `u ^ c = ∑ N_f` of the family `j` is listed under the variable `l` for `Γ ϑ`.
  let l : Coord 𝒜 := clearedCoord (some (.inr j))
  let error := bar (𝒯.value (relation Y l))
  let term (o : Option _) := o.elim error (bar N(·))
  have total_eq : bar (𝒯.x (.inl (.inl base))) ^ Y ^ 16 = ∑ o, term o := by
    simp [term, error, l, relation]
  -- The error is so small that one factor of it makes `G` integral.
  have error_mem : error ^ E * G ∈ V.v.ball 𝔽̄_[𝒯.p] r := by
    have small : error ∈ V.decayGE (Y ^ 20) := (rel_le l).ghostComponent_mem_ball 𝒢.depth_pos
    refine ball_mono ?_ (mul_mem_ball (pow_mem_ball small E) (V.mem_ball hG))
    have one_le : (1 : ℝ) ≤ Y ^ 4 := 𝒢.magnitudes.le_monomial
    have nonneg : 0 ≤ Y ^ 20 * V.bound * q := by positivity
    push_cast
    linarith [le_mul_of_one_le_left nonneg one_le]
  -- By the ultrametric inequality the bound passes from the terms to their sum.
  have term_mem : ∀ o, term o ^ E * G ∈ V.v.ball 𝔽̄_[𝒯.p] r := Option.rec error_mem summand_mem
  simpa only [← total_eq, ← pow_mul, ← pow_add] using sum_pow_mul_mem_ball term_mem

variable (cleared : (𝒜.chartFamily j).ClearsPoles n (Y ^ 2) 𝒯.σ (𝒯.x ∘ ofAtlas 𝒜) V.v
  (ghostComponent (n - 1) (commonMultipleInv 𝒯 j) * G))
include cleared

omit rel_le in
/-- **The estimate in one chart.** Let `α ≥ 0`, and let the Witt vectors for the three products of
the chart `f` (`chartProduct`) have sizes (`WittSizeLE`) at most
* `ν - α (γ + η)` for `K_f`,
* `ν` for `N_f`,
* `ν + α τ_i` for `N_f z_i`.

Here `γ` and `τ_i` are the weight bound and the weights of the family, and `η = H / Y ^ 2 / 2` is
half of the assumed excess of the mean of `log |λ(x)|_v` over `γ`; the factors of `α` are the
bounds for `log |ϑ / λ_f|`, `log |1|` and `log |z_i|` at infinite places of `F`
(`logQuotientBound`). If the family clears the poles of `G / ϑ̄` (`cleared`), then
`log v (N̄_f ^ E G) ≤ (E ν - α η) q` for the power `N̄_f = (N_f)₀ ^ q`. This saves `α η q` over the
bound `E ν q` for `N̄_f ^ E` alone. -/
theorem ghostComponent_summand_pow_mul_mem_ball {α ν : ℝ} (hα : 0 ≤ α)
    {f : (𝒜.chartFamily j).ChartIndex} (product_le : ∀ o, V.v.WittSizeLE 𝔽̄_[𝒯.p] n
      (α * logQuotientBound Y H o + ν) (𝒯.value (chartProduct f o))) :
    bar N(f) ^ E * G ∈ V.v.ball 𝔽̄_[𝒯.p] ((E * ν - α * (H / Y ^ 2 / 2)) * q) := by
  -- Of the `E` factors `N`, the first `m = E - 1` clear the coordinates `z i`.
  have lt : Y ^ 2 * (1 + n) < E :=
    mod_cast (𝒢.magnitudes.le_monomial : (Y ^ 2 * (1 + n) + 1 : ℝ) ≤ Y ^ 4)
  obtain ⟨m, E_eq⟩ := Nat.exists_eq_add_one.2 lt.pos
  have le : Y ^ 2 * (1 + n) ≤ m := by omega
  let ρ := 𝒜.chartFamily j
  let z (i) := eval₂ (baseChange 𝒯.S 𝒯.σ) (𝒯.x ∘ ofAtlas 𝒜) (ρ.coord f i)
  have N_le : V.v.WittSizeLE 𝔽̄_[𝒯.p] n ν N(f) := by
    simpa [logQuotientBound] using product_le (some none)
  have N_mul_z_le (i) : V.v.WittSizeLE 𝔽̄_[𝒯.p] n (α * ρ.coordWeight i + ν) (N(f) * z i) := by
    simpa [logQuotientBound, z, chartProduct, eval₂_rename, mul_assoc] using!
      product_le (some (some i))
  -- The family bounds `a = μ̄ G / ϑ̄`, `μ = λ_f`, like a polynomial of degree `Y ^ 2` in the `z i`.
  let μ := eval₂ (baseChange 𝒯.S 𝒯.σ) (𝒯.x ∘ ofAtlas 𝒜) (ρ.multiplier f)
  let a := bar μ * (bar (commonMultipleInv 𝒯 j) * G)
  have pow_mul_mem : bar N(f) ^ m * a ∈ V.v.ball 𝔽̄_[𝒯.p] ((α * ρ.γ + m * ν) * q) :=
    N_le.mem_ball_of_common_denominator 𝒢.depth_pos (le.trans_lt' (by positivity [𝒢.size_pos])) le
      N_mul_z_le (cleared f α hα)
  -- The last factor is `N = K μ / ϑ`. Multiply by `K̄`: the bounds add, and the terms `α γ` cancel.
  let K := 𝒯.value (chartProduct f none)
  have N_eq : N(f) = K * (μ * commonMultipleInv 𝒯 j) := by
    simp [K, μ, ρ, chartProduct, eval₂_rename, mul_comm μ]
  have product_eq : bar N(f) ^ (m + 1) * G = bar K * (bar N(f) ^ m * a) := by
    simp only [N_eq, a, map_mul]
    ring
  have K_mem : bar K ∈ V.v.ball 𝔽̄_[𝒯.p] ((α * -(ρ.γ + H / Y ^ 2 / 2) + ν) * q) :=
    (product_le none).ghostComponent_mem_ball 𝒢.depth_pos
  rw [E_eq, product_eq]
  exact ball_mono (le_of_eq (by push_cast; ring)) (mul_mem_ball K_mem pow_mul_mem)

/-- **From a family of charts to the glued chart.** Let `v` be a valuation of `S` and `h` a bound
for the size (`WittSizeLE`) of the point of `𝒯` at `v` (`V`). Let the equations of the glued system
have size at most `-Y ^ 20 h` (`rel_le`), let the family `j` clear the poles of `G / ϑ̄` in degree
`Y ^ 2` (`cleared`), and let `G` have degree at most `Y ^ 20` in the point of `𝒯`. Then the one
chart of `gluedSystem` clears the poles of `G` at `v`: the product `ū ^ (E c) G` with its multiplier
is bounded like a polynomial in the new variables `l` of weighted degree at most `E c - 1`, for the
weights `c_l + n` (`denomExponent`), and degree at most `E c = Y ^ 20` (`ClearsPoles`). -/
theorem clearsPoles_gluedSystem_of_clearsPoles (hG : G ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x) :
    (𝒢.gluedSystem.atlas.chartFamily ()).ClearsPoles n (Y ^ 20) 𝒯.σ 𝒯.x V.v G := by
  -- Read `ClearsPoles` for the one chart, whose coordinates are the variables.
  suffices ∀ β ≥ 0, ∀ r ≥ 0,
      (∀ l, V.v.WittSizeLE 𝔽̄_[𝒯.p] n (β * (𝒢.denomExponent l + n) + r) (𝒯.x (.inl (.inl l)))) →
        bar (𝒯.x (.inl (.inl base))) ^ Y ^ 20 * G ∈
          V.v.ball 𝔽̄_[𝒯.p] ((β * (Y ^ 20 - 1) + Y ^ 20 * r) * q) by
    simpa [ChartFamily.ClearsPoles]
  intro β hβ r hr variable_le
  -- The estimate in one chart is applied with the following `α` and `ν`.
  let α := β / log t
  let ν := β * (Y ^ 16 + n + 1) + r
  -- An integer of a chart is its variable `l` minus the value of a relation, which is small. And
  -- `c_l ≤ c + 1 + b / log t` for its bound `b` at infinity.
  have product_le (f : (𝒜.chartFamily j).ChartIndex) (o) : V.v.WittSizeLE 𝔽̄_[𝒯.p] n
      (α * logQuotientBound Y H o + ν) (𝒯.value (chartProduct f o)) := by
    let l := partitionTerm j f o
    have product_eq :
        𝒯.value (chartProduct f o) = 𝒯.x (.inl (.inl l)) - 𝒯.value (relation Y l) := by
      simp [l, relation]
    rw [product_eq]
    refine .mono ((variable_le l).sub ((rel_le l).mono ?decay)) ?exponent
    case decay => exact (neg_nonpos.2 (by positivity)).trans (by positivity)
    case exponent =>
      grw [𝒢.denomExponent_partitionTerm_le]
      exact le_of_eq (by ring)
  -- The left side is `β (E c + (n + 1) E - η / log t) + E r`. The surplus covers `(n + 1) log t`
  -- in each of the `E` factors, and one more `log t`.
  have budget : E * ν - α * (H / Y ^ 2 / 2) ≤ β * (Y ^ 20 - 1) + Y ^ 20 * r := by
    have surplus : (n + 1) * Y ^ 4 + 1 ≤ H / Y ^ 2 / 2 / log t :=
      (le_div_iff₀ 𝒢.log_pos).2 𝒢.mul_log_le_surplus
    have E_le : (Y ^ 4 : ℝ) ≤ Y ^ 20 := 𝒢.magnitudes.le_monomial
    push_cast
    linear_combination β * surplus + r * E_le
  -- It suffices to bound the terms `N_f` of `u ^ c`, chart by chart.
  have nonneg : (0 : ℝ) ≤ Y ^ 20 - 1 := sub_nonneg.2 𝒢.magnitudes.le_monomial
  refine ghostComponent_base_pow_mul_mem_ball (j := j) rel_le hG (by positivity) fun f ↦ ?_
  exact ball_mono (by grw [budget])
    (ghostComponent_summand_pow_mul_mem_ball cleared (div_nonneg hβ 𝒢.log_pos.le) (product_le f))

end Gluing

end WittVanishing
end
end

section
-- Isolated Wave 3A variant of New.WittVanishing.Main (abc-lean, Apache-2.0).

/-!
# The Witt vanishing theorem

This is step 8 of the overview, the Witt vanishing theorem: the bridge from heights over a number
field `F` to vanishing in characteristic `p`. The statement `Atlas.exists_vanishingChain` is the
content of the file, and its notions are in `Atlas.Basic`. The model is the product formula: if
`|λ_v G|_v ≤ 1` at every place `v` and `∏ |λ_v|_v > 1`, then `G = 0`. Over a function field one
applies it to derivatives; here `G` is a polynomial in Witt coordinates mod `p`, which play their
part.

A *chart* is a tuple of polynomials, its coordinates, with a *multiplier* `λ`. Let each family of
charts have at each place one whose coordinates are integral (bounded at `∞`) at a point `x` over
`F`, and let the mean of `log |λ(x)|_v` be at least a weight bound plus `H / Y ^ 2`; here `Y`
bounds the degrees, and `H` bounds the heights of the coordinates of `x` and is large against `Y`,
the constants and `F`. Then for arbitrarily large `p` there are a point
in Witt vectors over an `𝔽̄_p`-algebra `S`, sets `T 0, T 1, …` of valuations of `S` and
`π : S → 𝔽̄_p` such that a `G` of bounded degree with `λ G` bounded on `T i` like a polynomial in
the coordinates (`ClearsPoles`) is very small on `T (i + 1)` and, for bounded `i`, has `π G = 0`.
The chain built in the proof comes from `x` (`π` is the value at an image of `x` in `ℤ_p`), but the
notion of a *vanishing chain* mentions only the atlas, so the theorem does not state the vanishing
at `x` itself. The notion is a real constraint: as `π 1 ≠ 0`, no
family clears `1` on these `T i`. So an atlas without chains at large `p` has large multipliers at
no point in the range of the theorem, and this bounds heights. All applications have this form;
one is `Abc.FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add`. Users of the theorem can go
from here to the statements at the end.

## The argument

It imitates Liouville's: an integer divisible by `t ^ k` and smaller than `t ^ k` is zero.

* **A. One chart** (`Gluing`). Let `M` be a multiple of all denominators in use and `t ∈ ℕ` prime to
  it. Strong approximation writes a power `t ^ c` as a sum of integers `N_f`, one for each chart `f`
  of a family, that clear its coordinates. With these integers as variables there is one chart
  (`Gluing.gluedSystem`). Its multiplier is `u ^ k`, for the variable `u` of value `t`, and its
  weight bound is `k - 1` (`PolynomialSystem.atlas`): the surplus of the multipliers has become one
  saved power of `t` (`Gluing.mul_log_le_surplus`).
* **B. Ideals** (`OneDenominator`, `JetElimination`). For an ordinary polynomial `G` this ends the
  proof: the value of `u ^ k G` is that of a polynomial of weight `k - 1`, an integer that is
  smaller than `t ^ k` and divisible by it (example in `OneDenominator.Defs`). Polynomials in Witt
  coordinates have no value over `F`. What C and D give instead is, roughly, a rule for
  coordinates that are fractions of house at most about one, one of them `Z` with a large
  numerator prime to `t`: a multiple of `Z ^ e` with a smaller denominator than `Z ^ e` vanishes at
  the point. So divide each variable by a power of `t`, which turns the saved power into a smaller
  denominator, and add such a `Z`. For `G = f / δ` an identity `Z² P = υ Q`, with `υ` of value one
  and `Q` of smaller denominator than `Z²`, then puts the numerator `f` under the rule; read it in
  the head of `OneDenominator.SolutionAtPrime`.
  In general `G` is only bounded at valuations, so by the valuative criterion a multiple of `f` is
  integral over the ideal of the relations, the earlier numerators and the denominator. The rule is
  applied to a high power of it modulo the earlier numerators ("One round" in `Rounds`), and gives
  that it vanishes at the point if they do, in a uniform sense (`IsNegligible`). The induction
  starts from two graphs through the point, which have many small integer points
  (`hasVanishing_of_smallInterpolants`, the hard part).
* **C. Duality** (`JetDuality`). Polynomials mod `p` have no height, so one passes to what
  annihilates them. For uniform residues `X`, `V` and `z ∈ ℤ_p`, the filtrations by the digits of
  `X + z V` and of `V` cut out subspaces that act like derivatives of the Dirac mass at `z`, sorted
  by order and by the least degree not annihilated. A filtration that annihilates `G` and nearly
  contains the Dirac mass at `z` forces `G(z) = 0` (`exists_jetDuality`).
* **D. Heights** (`DigitHeight`, `Interpolant`, `FractionHeight`: step 6(b); `FiltrationLiouville`).
  For small random integers `X`, `V` these filtrations come, up to uniform noise, from points over
  `F`, which have a height. It is far below the unit `J` if `z` is a small integer. A fraction
  `z = N / t₀ ^ i` of house at most about one is, up to a fixed factor, the value of a small
  integer polynomial with vanishing derivatives,
  and interpolation on `ℙ¹` from integers shows that its height sits
  at the primes of `t₀` (`residualHeight_linePoint_le`). Submodularity of the height then gives
  Liouville's inequality for filtrations: degree `γ` costs `γ log` of the denominator, order `g` at
  `0` gains `g log w` (`liouville_inequality_filtration`, `NearlyContains.liouville`). It supplies
  the filtration that C asks for.

`Range` checks that all constants fit if the height bound `H` is large (`InVanishingRange`), with an
arithmetic input from `CriticalValue` for `F ≠ ℚ`; A starts from it. Read `Atlas`, this file,
then the files `Defs` or `Main` of A to D (for `DigitHeight`, `DivisorPairing` and
`SmallIntegers`). Bottom-up the order is step 6(b), C, `FiltrationLiouville`, B, A. Mordell, the
subspace theorem and short tangent vectors call the theorem over the ring of integers `𝓞 F`, abc
over a subring of it, which is `ℤ` for `F = ℚ`. Two tools for them end the file.

## What C and D take from steps 3 to 6

C uses the first two items, D the others.
* Mod `p` there is a module of dimension one whose subspaces have a real dimension
  (`GaussianModel`). A uniform residue `Z` mod `p`, one digit, and a weight function `a` of a
  parameter `μ > 0` give a filtration `ζ(Z)`, subspaces `{ζ(Z) ≥ c}` for real `c`. Their dimensions
  fall from `1` to `0` like the tail probabilities of a variable of mean zero and variance
  `∫ a² dμ / μ`. A residue mod `p ^ j` has `j` digits, whose variances add
  (`SpectralMeasure.filtration`; `Lift.DigitPoint.DigitFiltration` explains `μ`).
* For `a = μ` on `(1 / 2, 3 / 2]` (`band`, of variance one) matrices over `W(𝔽̄_p)` move these
  filtrations: `ζ(X + z V)` makes sense for `z ∈ W(𝔽̄_p)`, and the torus of a grading by the digits
  of `V` moves `z` by homotheties of ratio `[t]`, a Teichmüller lift (`exists_isTeichmullerAction`).
  This gives C its translations and derivatives.
* Limits of filtrations over `F` form a cone with a sum `∔`, meets, joins and an isometric
  reduction mod large primes (`FiltrationCone`, `FiltrationCone.reduce`); heights live here.
  `HeightScales` extends the cone; `AdelicModel.nonempty` enters in `exists_heightScales` of
  `DigitHeight.Scales`, which `Range` calls.
* A fixed random integer `V` is not uniform mod `p` and is not expanded in digits: weights pick
  characters `χ` of `ℤ / p ^ k`, and the filtration records the `χ(V)`. If its norm tends to the one
  that uniform residues give (*full norm*, `HasFullNorm`), the limit is the reduction of a *digit
  point* over `F` (`HasFullNorm.reduce_digitPoint`). For `a = 1` on `(l, 3 l]` each digit has
  variance `log 3`, and `j` digits record `V` mod `3 ^ j`, if that residue is uniform, after
  reduction at a prime over `3` (`IsPeriodSum.red_digitPoint_eq_red_info`). This starts the height
  bound for small integers.
* The height (`lipschitzHeight`, from `-∫ deg y_a da`) is nonnegative. It is subadditive, and
  submodular at the cost of a larger Lipschitz constant; at this cost both laws hold with local
  terms at finitely many primes (`IsLocalSum.lipschitzHeight_coneAdd_sub_le`,
  `lipschitzHeight_inf_add_sup_le`).
  These laws with local terms are the *product formula* for heights; the head of
  `Lift.Height.Lipschitz` traces them back to the one for numbers.
* *Pencil laws*, by which D interpolates from integers to fractions: put filtrations at points
  of `ℙ¹`; the fibre elsewhere of their Harder–Narasimhan
  filtration has height at most the sum of theirs plus an error, at an integer
  (`lipschitzHeight_fibre_hnFiltration_le`) or at a fraction, with local terms at the primes modulo
  which it is congruent to these points
  (`AdelicModel.height_fibre_harderNarasimhanFiltration_le`). For digit points of Taylor
  coefficients that fibre is known (`fibre_hnFiltration_eq_coneAdd`).

## Standing letters and words

`p` is the large prime, `n` the length of Witt vectors (the *depth*) and `s` the number of rounds of
a chain (its length). The coordinate `j` has the *weight*
`p ^ j` and the *degree* `p ^ (j + 1 - n)`; a weight `τ`, `c_l` or `ω` of a variable multiplies
these. In C and D a digit has a weight too, a function of `μ`, and the weight of a distribution is
the least degree that it does not annihilate. Denominators are powers of `t₀ ∈ ℕ`, such as the
value `t` of the variable `u`, and `w` is the numerator in Liouville's inequality (in the charts
`x = u ^ e w` of the applications both letters are local coordinates). `μ` is the parameter of
digits, `R` a subring of `𝓞 F`, `Λ` a bound for log houses of constants (but `HeightScales.Λ`, in D,
is the Lipschitz constant of the height), `g` the surplus of an atlas or an order of vanishing, and
`L ≪ W ≪ U ≪ J` are the scales of heights. In the code of B to D capitals also name records, with
no relation to the letters above. In B: `D : PolynomialSystem`, `S : ScaledSolution`, and `Y` for a
solution at a prime. In C: `P : DistributionFiltrations`, `P` or `S` for `Margins`, `D` or `S` for
`SpectralMeasure`, and `X : DistributionModel`. In D: `S : HeightScales` and
`X : JetScales`; the scales are then written `S.U`, `X.J`, and bare `T`, `Y`, `K`, `U` are mostly
filtrations.
-/

open NumberField MvPolynomial WittVector

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {ι δ κ : Type} [Fintype ι] [Fintype δ]
  {𝒜 : Atlas (𝓞 F) ι δ} {R : OrderWithModulus F} {x : ι ⊕ δ → F} {a s n Y : ℕ} {Λ H : ℝ}

open Gluing in
/-- **The Witt vanishing theorem.** Let `F` be a number field of degree `d` and discriminant `D`,
`ℓ = 1 + log d`, `Δ = log |D| / d`. Let `R ⊆ 𝓞 F` be a subring with modulus `I` and Minkowski
threshold `φ`, and `𝒜` an atlas over `𝓞 F` in variables `ι` with inverted polynomials `δ`. The main
case is `R = I = 𝓞 F` (`.top F`), with `φ = 8 ℓ + Δ`, a crude constant of Minkowski type.
* `range`: `n > 0`, `Y ≥ 256 n`, `s < a ≤ Y`, `Λ ≥ 0`, and `H` is large. With
  `κ = (s + 3) ^ 2 a n`, it is at least `2 Y ^ 2 φ`, `Y ^ (211815584 κ) ℓ ^ (2 ^ 21 n)` and
  `Y ^ (6464 κ) (Λ + E)` for a threshold `E ≥ 1` above which `R` has small interpolants. For
  `R = 𝓞 F` take `E = φ`; then the first bound follows (`inVanishingRange_top`). The numerals
  are crude.
* `width_le`: `𝒜` has width at most `a` (a count of variables, charts and coordinates).
* `size`: its polynomials have degree at most `Y` and `ℓ¹`-norm at most `2 ^ Y` in the variables and
  in elements of `R` of log house at most `Λ`.
* `large_multipliers`: `x` is a point over `F`, listed with the inverses of the
  inverted polynomials, with coordinates of height at most `H`. Each family has `|τ|, |γ| ≤ H`, and
  for every place `v` a chart with `λ(x) ≠ 0` and coordinates `z(x)` locally in `R + I` (integral if
  `R = 𝓞 F`; at most `exp τ` at infinity), such that `log |λ(x)|_v` has mean at least `γ + g`, for
  the surplus `g = H / Y ^ 2`.

Then for each `N` the atlas has a vanishing chain of depth `n`, `s` rounds and degree `Y ^ 2` at
some prime `p > N`: a Witt vector point, sets `T i` of bounded valuations `(v, h)` and a point `π`
such that each `G` of degree at most `Y ^ 2` whose poles a family clears on `T i` has
`log v G ≤ -Y ^ 2 h p ^ (n - 1)` on `T (i + 1)`, and `π G = 0` if `i < s`. The conclusion does not
mention `x`; the next two lemmas show how it bounds a height. -/
theorem Atlas.exists_vanishingChain (range : InVanishingRange R a s n Y Λ H)
    (width_le : 𝒜.width ≤ a) (size : 𝒜.SizeLE Y (R.logHouseBall Λ))
    (large_multipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x)
    (N : ℕ) : ∃ 𝒯 : 𝒜.VanishingChain n s (Y ^ 2), N < 𝒯.p := by
  -- Take a vanishing chain `𝒯` of the glued system (step A; letters as in `Gluing.Pullback`),
  -- on whose valuations the relations are small. Its point lists `x`, the `ϑ` and the inverses.
  have 𝒢 : Gluing 𝒜 R a s n Y Λ H x := ⟨range, width_le, size, large_multipliers⟩
  obtain ⟨𝒯, N_lt, rel_tiny⟩ := 𝒢.hasVanishingChain N
  -- Forget the other entries, and let the family `j` clear a function of degree `Y ^ 2` on `T i`.
  have den_eq (i) : 𝒢.gluedSystem.atlas.den (.inl i) = rename (.inr ∘ .inl) (𝒜.den i) :=
    rename_rename ..
  refine ⟨𝒯.pullback den_eq fun j i G hG clears ↦ ?_, N_lt⟩
  -- The entry `ϑ` is inverted, and both `ϑ̄` and `ω = 1 / ϑ̄` have degree one.
  let ϑ := ghostComponent (n - 1) (𝒯.x (.inl (.inr (.inr j))))
  let ω := ghostComponent (n - 1) (commonMultipleInv 𝒯 j)
  have inverse : ϑ * ω = 1 := by
    simpa [extendedDen] using congrArg (ghostComponent (n - 1)) (𝒯.isPoint (.inr j))
  have entry_mem (l) : ghostComponent (n - 1) (𝒯.x l) ∈ valuesDegreeLE n 1 𝒯.x :=
    ghostComponent_mem_valuesDegreeLE range.depth_pos l
  -- Write the function as `ω G`, where `G` has degree at most `Y ^ 20`.
  have budget : 1 + Y ^ 2 ≤ Y ^ 20 := mod_cast (𝒢.magnitudes.le_monomial : (1 + Y ^ 2 : ℝ) ≤ Y ^ 20)
  obtain ⟨G, rfl, mem⟩ : ∃ G', ω * G' = G ∧ G' ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x :=
    ⟨ϑ * G, by linear_combination G * inverse,
      valuesDegreeLE_mono budget (mul_mem_valuesDegreeLE (entry_mem _) hG)⟩
  -- The glued chart clears `G` on `T i`, so `G` decays to order `Y ^ 20` and vanishes at `π`.
  obtain ⟨decays, vanishes⟩ : (∀ V ∈ 𝒯.T (i + 1), G ∈ V.decayGE (Y ^ 20)) ∧ (i < s → 𝒯.π G = 0) :=
    𝒯.cleared () i G mem fun V hV ↦
      clearsPoles_gluedSystem_of_clearsPoles (rel_tiny · i V hV) (clears V hV) mem
  refine ⟨fun V hV ↦ ?_, fun lt ↦ by rw [map_mul, vanishes lt, mul_zero]⟩
  -- The factor `ω` costs one of the order of decay.
  refine Valuation.ball_mono ?_ (Valuation.mul_mem_ball (V.mem_ball (entry_mem _)) (decays V hV))
  grw [← budget]
  exact le_of_eq (by push_cast; ring)

/-! ### Multipliers as projective coordinates

How chains bound the height of a variable `y`. Add a family of two charts without coordinates, with
the multipliers `y ^ m` and `1`. Its surplus is `m` times the height of `y` (first lemma). If the
other families leave the Witt coordinate `y₀` no pole on `T s`, the new one clears `1` there. So
there is no chain of `s + 1` rounds, and `m h(y)` is below the surplus that the theorem asks for
(second lemma). -/

/-- **The height is a mean of chosen coordinates.** Each place `v` can choose a nonzero coordinate
of the projective point `y` so that the mean of `log |·|_v` is the height of `y`.
For a family whose charts are all usable at all places, apply this to the values of the multipliers:
it has the surplus `g` of `HasLargeMultipliers` if their height is at least `γ + g`. -/
theorem _root_.NumberField.exists_absLogHeight_eq_placeAverage [Finite κ] (y : κ → F)
    (ne_zero : ∃ c, y c ≠ 0) : ∃ c : Place F → κ,
      (∀ v, y (c v) ≠ 0) ∧ absLogHeight y = placeAverage fun v ↦ Real.log (v.abs (y (c v))) := by
  -- Each place takes the largest coordinate.
  have := ne_zero.nonempty
  choose c largest using fun v : Place F ↦ exists_eq_ciSup_of_finite (f := fun c ↦ v.abs (y c))
  have pos (v : Place F) : 0 < v.abs (y (c v)) :=
    largest v ▸ v.abs.iSup_apply_pos (Function.ne_iff.2 ne_zero)
  exact ⟨c, fun v ↦ v.abs.pos_iff.1 (pos v),
    by simp only [largest, absLogHeight_eq_placeAverage]⟩

/-- **Functions without poles have small height.** Take the hypotheses of the Witt vanishing theorem
for chains of `s + 1` rounds, and finitely many more polynomials `μ c` (not the parameter of digits)
of size `Y`, for which the width of the atlas leaves room. Suppose that in all chains at primes
`p > N` the values of the `μ c` have no pole on `T s`: `v μ₀ ≤ 1` for their first Witt
coordinates `μ₀`. Then the point `μ(x)` has height below the surplus `H / Y ^ 2`. -/
theorem Atlas.affineAbsLogHeight_lt [Fintype κ] {N : ℕ}
    (range : InVanishingRange R a (s + 1) n Y Λ H)
    (size : 𝒜.SizeLE Y (R.logHouseBall Λ)) (room : 𝒜.width + 2 * Fintype.card κ + 3 ≤ a)
    (large : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x) {μ : κ → MvPolynomial (ι ⊕ δ) (𝓞 F)}
    (μ_mem : ∀ c, μ c ∈ Size.smallPolysOver Y (R.logHouseBall Λ) _)
    (integral : ∀ 𝒯 : 𝒜.VanishingChain n (s + 1) (Y ^ 2), N < 𝒯.p →
      ∀ V ∈ 𝒯.T s, ∀ c, V.v ((𝒯.value (μ c)).coeff 0) ≤ 1) :
    affineAbsLogHeight (fun c ↦ aeval x (μ c)) < H / Y ^ 2 := by
  -- Otherwise add the family `ρ` without coordinates and with the multipliers `1` and `μ c`.
  by_contra! high
  let ρ : ChartFamily (𝓞 F) (ι ⊕ δ) :=
    { ChartIndex := Option κ, CoordIndex := Empty, coord _ := nofun, coordWeight := 0, γ := 0
      multiplier := (·.elim 1 μ) }
  let ℬ : Atlas (𝓞 F) ι δ :=
    { J := Option 𝒜.J, den := 𝒜.den, chartFamily := Option.rec ρ 𝒜.chartFamily }
  have width_le : ℬ.width ≤ a := room.trans' (by simp +arith [width, ℬ, ρ])
  have size' : ℬ.SizeLE Y (R.logHouseBall Λ) :=
    { size with
      coord := Option.rec nofun size.coord
      mult := Option.rec (Option.rec Size.one_mem_smallPolyValues μ_mem) size.mult }
  -- Its surplus is the height of `μ(x)`.
  have le_height : 0 + H / Y ^ 2 ≤ absLogHeight fun c ↦ aeval x (ρ.multiplier c) := by
    simpa [ρ, ← Option.elim_comp (aeval x)] using! high
  have large' : ℬ.HasLargeMultipliers R H (H / Y ^ 2) x :=
    { large with
      abs_coordWeight_le := Option.rec nofun large.abs_coordWeight_le
      abs_γ_le
        | some j => large.abs_γ_le j
        | none => abs_zero.trans_le range.height_pos.le
      exists_chart
        | some j => large.exists_chart j
        | none => (exists_absLogHeight_eq_placeAverage _ ⟨none, by simp [ρ]⟩).imp
            fun _ ⟨ne, mean⟩ ↦ ⟨nofun, ne, le_height.trans_eq mean⟩ }
  -- A chain of the larger atlas is one of `𝒜`. So `ρ` clears `1` on `T s`, and `1` vanishes at `π`.
  obtain ⟨𝒯, lt⟩ := exists_vanishingChain range width_le size' large' N
  have clears (V) (hV : V ∈ 𝒯.T s) : ρ.ClearsPoles n (Y ^ 2) 𝒯.σ 𝒯.x V.v 1 := by
    rintro c α hα r hr -
    have le_one : V.v ((𝒯.value (ρ.multiplier c)).coeff 0) ≤ 1 :=
      match c with
      | none => by simp [ρ]
      | some c => integral { 𝒯 with cleared j := 𝒯.cleared (some j) } lt V hV c
    grw [mul_one, Valuation.mem_ball, WittVector.ghostComponent_eq_pow, map_pow, pow_le_one' le_one]
    exact Real.one_le_exp (by positivity)
  have zero : 𝒯.π 1 = 0 := (𝒯.cleared none s 1 one_mem_valuesDegreeLE clears).2 s.lt_succ_self
  simp at zero

end WittVanishing
end

section
-- Isolated Wave 3A variant of New.Vojta.Abc.WittVanishingOnLine (abc-lean, Apache-2.0).

/-!
# The abc inequality from a polynomial that imitates a differential form

This file applies the Witt vanishing theorem on the line, for
`Abc.SlopeOne` and `Abc.SlopeTwo`. Let `x ≠ 0, 1` have large height `h` and logarithmic radical
`rad`. For each large prime `p` let `P ≠ 0`, a polynomial in Witt coordinates `x₀, …, x_m` mod `p`,
have at most the poles of `f(x) (dx) ^ D` for a general `f` of degree `j`, written `dx ^ D x ^ j`
(`FormBounds.ImitatesDifferential`).

*Over `ℚ`, slope one.* At each place write `x = c + U ^ k w` with `c = 0, 1` and `|k| ≤ r`
(`Chart`). The chart has the integral coordinates `z = (U, w)`, and the form has a *denominator*
`U ^ ν`, the factor that makes it integral; for `dx` and `k ≠ 0`, `ν = 1 - k`. As one number serves
as `U` at all places, there is a rounding error `O(h / r)`. Let `X` (`FormBounds.bound`) bound all
parameters. The main result, at the end (`FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add`), is
`(D - j) h < D (rad + 96 h / r)`, for `j < D`.
1. The multipliers `U ^ (X ^ 2 ν + X)` clear the coefficients of `Q(x + η)`, a Witt sum, of weight
   at most `p ^ m` in `η`, where `Q = P ^ X ^ 2` (`clearsPoles`).
2. If the bound fails, the mean of `log |U ^ ν|_v` is at least `2 h / r`, and the multipliers have
   the surplus `g = 64 h` (`hasLargeMultipliers`). The theorem gives a *vanishing chain*: a point in
   Witt vectors mod a large `p`, with sets `T 0`, `T 1` of valuations in characteristic `p`, such
   that what is cleared on `T 0` is very small on `T 1`. So these coefficients are small on `T 1`.
3. `Q(x)` alone is one equation in `m + 1` unknowns; with the derivatives, elimination leaves an
   approximate equation for `x₀`. Carries make this possible: `(x + η)₁` has
   the term `-x₀ ^ (p - 1) η₀`, so `x₁` has weight `p` but a term of weight one in `η` where
   `x₀ ≠ 0` (`JetElimination.Main`). So `x₀` has no pole on `T 1` (`coeff_zero_le_one`).
4. Add a second family, with the multipliers `x ^ X` and `1` (inside `Atlas.affineAbsLogHeight_lt`).
   It clears `1` on `T 1`, which no chain allows, so its surplus `X h` is below `64 h`
   (`mul_absLogHeight₁_lt`). This is absurd, as `X ≥ 64`.
"Degrees and thresholds" is bookkeeping.

*Over a number field `F`* integrality is read in a subring with a modulus `I`, whose elements are
assumed to have small interpolants (`SmallInterpolantsAbove`). Charts have `w = a + b` and an
exponent `i < e` (`Chart`; over `ℚ` take `e = 1`, `i = 0`, `a = 0`; only slope two uses `e > 1`,
with `m = 1`). Then `(D - j) h < D (rad + avg δ + 96 h / r)`, where `δ_v = (ord I - ord π)⁺`,
provided that `log (|D_F| N(I)) / [F : ℚ] ≤ 3 e h / r`.

Witt vectors have the length (*depth*) `m + 1`. `V` is a valuation in characteristic `p`, and
`V.bound` bounds the size of the point there. Glossaries: `Abc.Centre`, `WittVanishing.Atlas.Basic`.
-/

open MvPolynomial WittJet Real Module NumberField WittVanishing WittVanishing.Atlas OrderWithModulus
  Size
open WittVector (ghostComponent)

noncomputable section

namespace Abc

/-- The parameters of the proof of an abc inequality with the factor `D / (D - j)` on the radical.
It uses for each large prime `p` an auxiliary polynomial in the coordinates `x₀, …, x_m` of a Witt
vector (`ImitatesDifferential`) that imitates `dx ^ D` times a polynomial of degree `j`, with
`x₁, …, x_m` in the role of derivatives of `x`. All parameters are bounded by one number `X`, so
that over `ℚ` the threshold for the height is a power of `X`. Slope two takes `m = 1`, `D = 2`,
`j = 1` and `e = r`, for the form `dx ^ 2 x`. Slope one takes `m = 2 ^ l`, `D = r`, `j = 2900` and
`e = 1`. -/
structure FormBounds where
  /-- The index of the last Witt coordinate. -/
  m : ℕ
  /-- The exponents of the form `dx ^ D x ^ j`. -/
  (D j : ℕ)
  /-- The changes of coordinate `x = c + U ^ k w` (`Chart`) have `|k| ≤ r`, and `U ^ e` lies in the
  modulus of the ring in which their coordinates take values. -/
  (r e : ℕ)
  e_pos : 0 < e
  e_le : e ≤ r

namespace FormBounds

variable (B : FormBounds) (A : Type) [CommRing A]

/-- A common bound for the parameters, written `X` in the comments. The factor `64` lets `X` absorb
absolute constants, and `m e` is the loss in taking a root of `U ^ (i + 1)`
(`wittSizeLE_zpow_neg`). -/
def bound : ℕ := 64 * (B.r + B.m * B.e + (B.D + B.j))

/-- The jet polynomial `P ≠ 0` over `𝔽̄_p`, of degree at most `D + j`, has at every valuation at
most the poles of the differential form `dx ^ D x ^ j`; we say that it *imitates* the form.
Precisely, take a change of coordinate `x = c + U ^ k w` (`Chart`), under which the form has the
denominator `U ^ ν` (`Chart.poleExponent`). If the four vectors that the chart takes to be integral
(`Chart.localInteger`) have size `s ≥ 0`, then `U₀ ^ (ν p ^ m) P(x)` is bounded like a polynomial of
degree `X ^ 2` in them, where `U₀` is the coordinate `0` of `U` and `X = B.bound`. So for `s = 0`
this product is integral. For `i = 0` and `a = 0`, the case of `ℚ`, the four vectors are `0`, `U`,
`w`, `w`. The parameters `m, D, j, r, e` are those of `B`. -/
structure ImitatesDifferential {p : ℕ} [Fact p.Prime] (P : JetRing 𝔽̄_[p] Unit (B.m + 1)) :
    Prop where
  ne_zero : P ≠ 0
  degree : P ∈ totalWeightLE p 𝔽̄_[p] _ ((B.D + B.j) * p ^ B.m)
  /-- The bound for `P(x)` in the chart `f`, at a valuation `v` of an `𝔽̄_p`-algebra `S`; sizes
  are those of `WittSizeLE`. The first factor, a ghost component, is `U₀ ^ (ν p ^ m)`, the second
  is `P(c + U ^ k w)`, and the logarithm of the value of the product is at most `X ^ 2 s p ^ m`. -/
  value_mem (f : Chart B.r B.e) ⦃S : Type⦄ [CommRing S] [Algebra 𝔽̄_[p] S] [CharP S p]
    (v : Valuation S NNReal) (U : (WittVector p S)ˣ) (a w : WittVector p S)
    {s : ℝ} (hs : 0 ≤ s)
    (size : ∀ l, v.WittSizeLE 𝔽̄_[p] (B.m + 1) s (f.localInteger a U.val w l)) :
    ghostComponent B.m (U ^ f.poleExponent B.D B.j).val *
        WittJet.eval 𝔽̄_[p] _ (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) P ∈
      v.ball 𝔽̄_[p] (B.bound ^ 2 * s * p ^ B.m)

/-- The list of all changes of coordinate `x = c + U ^ k (a + b)` (`Chart`), written as polynomials
in the variables `x, y, u` (`.X (.inl 0)`, …) and `u⁻¹`. No weights are
used (`coordWeight` and `γ` are `0`). Over `ℚ` only the charts with `i = 0`, `a = 0` are needed:
for `U = u` the coordinates are `0`, `u`, `w`, `w` with `w = (x - c) u ^ (-k)`, and `y` is idle.
In general a chart lists the numbers `a`, `U ^ (i + 1)`, `U ^ i b`, `b ^ (i + 1)` that are integral
at a place that uses it (`coord`), and its multiplier `U ^ (X ^ 2 ν + X)`, for the number
`X = B.bound` (`unitVarPow` is a power of `U`). Here `U ^ ν` is a denominator for `dx ^ D x ^ j`
(`Chart.poleExponent`), so `U ^ (X ^ 2 ν)` is one for the `X ^ 2`-th power. The extra `U ^ X` is
at most the radius of the disc on which Cauchy's estimate bounds the Taylor coefficients of order at
most one (`clearsPoles`). -/
abbrev chartFamily : ChartFamily A (Fin 3 ⊕ Unit) where
  ChartIndex := Chart B.r B.e
  CoordIndex := Fin 4
  coord f := f.localInteger (Nat.cast f.shifted * .X (.inl 1)) (unitVarPow A 2 () f.scaled 1)
    ((.X (.inl 0) - Nat.cast f.c) * unitVarPow A 2 () f.scaled (-f.k))
  coordWeight := 0
  multiplier f := unitVarPow A 2 () f.scaled (B.bound ^ 2 * f.poleExponent B.D B.j + B.bound)
  γ := 0

/-- The atlas to which the Witt vanishing theorem is applied. It has the variables `x, y, u`, of
which the scale `u` is inverted (`den`), and one family, the changes of coordinate `chartFamily`. -/
abbrev atlas : Atlas A (Fin 3) Unit where
  J := Unit
  den _ := .X 2
  chartFamily _ := B.chartFamily A

variable {A} in
/-- The point of the atlas with coordinates `x, y, u`, and the inverse of `u`. -/
abbrev point (x y : A) (u : Aˣ) : Fin 3 ⊕ Unit → A := Sum.elim ![x, y, u] fun _ ↦ u⁻¹.val

variable {B A}

section Values

variable {R : Type} [CommRing R] (φ : A →+* R) (x y : R) (u : Rˣ) (f : Chart B.r B.e)

theorem eval₂_point_unitVarPow (n : ℤ) :
    eval₂ φ (point x y u) (unitVarPow A 2 () f.scaled n) = (f.scale u ^ n).val :=
  eval₂_unitVarPow _ n φ u rfl rfl

theorem eval₂_coord (l) : eval₂ φ (point x y u) ((B.chartFamily A).coord f l) =
    f.localInteger (f.shifted.val * y) (f.scale u).val (f.coordinate x u) l := by
  fin_cases l <;> simp [Chart.localInteger, Chart.coordinate, eval₂_point_unitVarPow, -zpow_neg]

end Values

/-! ### Degrees and thresholds -/

variable (B)

theorem r_pos : 0 < B.r := B.e_pos.trans_le B.e_le

theorem mul_le_bound : 64 * (B.r + B.m + (B.D + B.j)) ≤ B.bound := by
  grw [bound, ← Nat.le_mul_of_pos_right B.m B.e_pos]

theorem le_bound : 64 ≤ B.bound := by linarith [B.mul_le_bound, B.r_pos]

theorem pow_mono {i j : ℕ} (le : i ≤ j := by omega) : B.bound ^ i ≤ B.bound ^ j :=
  Nat.pow_le_pow_right (by linarith [B.le_bound]) le

/-- A bound for the degrees and the logarithmic `ℓ¹`-norms of the polynomials of the atlas
(`sizeLE`). It is so large that its square exceeds the degree that elimination gives
(`coeff_zero_le_one`). -/
abbrev sizeBound : ℕ := B.bound ^ (2 * B.m + 7)

theorem bound_le_sizeBound : B.bound ≤ B.sizeBound := Nat.le_self_pow (by omega) _

/-- A bound for the width of the atlas (`Atlas.width`), the number of variables that the Witt
vanishing theorem needs for its charts. There are about `16 r e` charts, each of which takes six. -/
abbrev widthBound : ℕ := 160 * (B.r * B.e)

/-- The width of the atlas is at most `widthBound - 5`. The room `5` is what a bound for the height
of one more polynomial takes (`Atlas.affineAbsLogHeight_lt`). -/
theorem width_add_le : (B.atlas A).width + 5 ≤ B.widthBound := by
  -- A chart is a choice of the centre, of `k`, of `i` and of two switches.
  have card_eq : Fintype.card (Chart B.r B.e) = 2 * ((2 * B.r + 1) * (B.e * (2 * 2))) := by
    rw [← Fintype.card_congr (proxy_equiv% (Chart B.r B.e))]
    simp [show (B.r + 1 + B.r : ℤ).toNat = 2 * B.r + 1 by omega]
  -- Each chart counts `4 + 2` in the width, for its four coordinates.
  have width_eq : (B.atlas A).width = 7 + Fintype.card (Chart B.r B.e) * 6 := by simp [width]
  have e_le : B.e ≤ B.r * B.e := Nat.le_mul_of_pos_left _ B.r_pos
  linarith [B.e_pos]

/-- In a chart `x = c + U ^ k w`, with the denominator `U ^ ν` for `dx ^ D x ^ j`, the sum of `|ν|`
and `(r + 1) (D + j)` is at most `X ^ 2`, for `X = B.bound`. -/
theorem natAbs_poleExponent_add_le (f : Chart B.r B.e) :
    (f.poleExponent B.D B.j).natAbs + (B.r + 1) * (B.D + B.j) ≤ B.bound ^ 2 := by
  -- Both `|k|` and the number `i + min |k| 1 ≤ e` of simple poles are at most `r`.
  have k_le : f.k.val.natAbs ≤ B.r := by grind
  have poles_le : f.i + min f.k.val.natAbs 1 ≤ B.r := by grind [B.e_le]
  calc _ ≤ B.D * B.r + B.r * (B.D + B.j) + (B.r + 1) * (B.D + B.j) := by
        grw [Chart.poleExponent, natAbs_poleOrder_le le_self_add fun _ ↦ k_le, poles_le]
        simp
    _ ≤ (3 * B.r + 1) * (B.D + B.j) := by linarith [(B.j * B.r).zero_le]
    _ ≤ B.bound * B.bound := by gcongr <;> linarith [B.mul_le_bound, B.le_bound]
    _ = B.bound ^ 2 := (sq _).symm

/-- The degree in `U` and `w` of `U ^ ν P(c + U ^ k w)`, for `P` of degree `D + j`, is at most
`ν + (r + 1) (D + j)`; so it is at most the `X ^ 2` of `ImitatesDifferential`. -/
theorem poleExponent_add_le (f : Chart B.r B.e) :
    (f.poleExponent B.D B.j + (B.r + 1) * (B.D + B.j) : ℝ) ≤ B.bound ^ 2 :=
  mod_cast by grind [B.natAbs_poleExponent_add_le f]

theorem pow_four_add_le_sizeBound : B.bound ^ 4 + 2 * B.bound ≤ B.sizeBound :=
  calc _ ≤ 3 * B.bound ^ 4 := by linarith [B.pow_mono (i := 1) (j := 4)]
    _ ≤ B.bound * B.bound ^ 4 := Nat.mul_le_mul_right _ (by linarith [B.le_bound])
    _ ≤ _ := (pow_succ' ..).ge.trans B.pow_mono

/-- Elimination from a polynomial of degree `B.bound ^ 3` in the `m + 1` coordinates of one Witt
vector gives a degree below `sizeBound ^ 2`, the order of decay in `coeff_zero_le_one`. -/
theorem eliminationDegree_lt :
    eliminationDegree (Fintype.card Unit * (B.m + 1)) (B.bound ^ 3) < B.sizeBound ^ 2 := by
  have le_bound : B.m + 64 ≤ B.bound := by linarith [B.mul_le_bound, B.r_pos]
  have base_le : (B.m + 1) * B.bound ^ 3 + 2 ≤ B.bound ^ 4 :=
    calc _ ≤ (B.m + 3) * B.bound ^ 3 := by linarith [B.pow_mono (i := 0) (j := 3)]
      _ ≤ B.bound * B.bound ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_succ' ..).symm
  calc _ = ((B.m + 1) * B.bound ^ 3 + 2) ^ (B.m + 3) := by simp [eliminationDegree]
    _ ≤ (B.bound ^ 4) ^ (B.m + 3) := Nat.pow_le_pow_left base_le _
    _ < (B.bound ^ (2 * B.m + 7)) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- The four coordinates of a chart (`chartFamily`), as polynomials in `x, y, u, u⁻¹`, have integer
coefficients, degree at most `Y = sizeBound` and `ℓ¹`-norm at most `2 ^ Y`; we say that
they have *size* `Y`. No constants from `C` are needed. -/
theorem coord_mem_smallPolysOver (C : Set A) (f l) :
    (B.chartFamily A).coord f l ∈ smallPolysOver B.sizeBound C (Fin 3 ⊕ Unit) := by
  -- A power `U ^ n` has size `|n|`, a difference costs one more, and sizes add in a product.
  have r_pos := B.r_pos
  have mul_le := B.mul_le_bound
  let ball (N : ℕ) := smallPolysOver N C (Fin 3 ⊕ Unit)
  have mono {N N'} (le : N ≤ N') : ball N ⊆ ball N' := smallPolysOver_mono le subset_rfl
  let U := unitVarPow A (2 : Fin 3) () f.scaled
  let a : MvPolynomial (Fin 3 ⊕ Unit) A := Nat.cast f.shifted * .X (.inl 1)
  let w := (.X (.inl 0) - Nat.cast f.c) * U (-f.k)
  let b := w - a
  have a_mem : a ∈ ball 2 :=
    mul_mem_smallPolyValues_add (natCast_mem_smallPolyValues f.shifted.is_le)
      (X_mem_smallPolysOver _)
  have sub_mem : .X (.inl 0) - Nat.cast f.c ∈ ball 2 :=
    sub_mem_smallPolyValues_of_lt (X_mem_smallPolysOver _) (natCast_mem_smallPolyValues f.c.is_le)
      one_lt_two
  have w_mem : w ∈ ball (2 + B.r) :=
    mul_mem_smallPolyValues_add sub_mem (unitVarPow_mem_smallPolysOver _ (by grind))
  -- So `b` has size `r + 3 ≤ X`, and so has `U`.
  have b_mem : b ∈ ball B.bound := sub_mem_smallPolyValues_of_lt w_mem a_mem (by omega)
  have U_mem : U 1 ∈ ball B.bound := unitVarPow_mem_smallPolysOver _ (by omega)
  -- The local integers other than `a` are products of `i + 1 ≤ r ≤ X` factors `U` or `b`.
  have size_le : f.i.val * B.bound + B.bound ≤ B.sizeBound :=
    (B.pow_mono (i := 2)).trans' (by nlinarith [f.i.2, B.e_le])
  have form {P Q} (hP : P ∈ ball B.bound) (hQ : Q ∈ ball B.bound) :
      P ^ f.i.val * Q ∈ ball B.sizeBound :=
    mono size_le (mul_mem_smallPolyValues_add (pow_mem_smallPolyValues_mul hP _) hQ)
  change ![a, U 1 ^ f.i.val * U 1, U 1 ^ f.i.val * b, b ^ f.i.val * b] l ∈ _
  fin_cases l
  · exact mono (by omega) a_mem
  · exact form U_mem U_mem
  · exact form U_mem b_mem
  · exact form b_mem b_mem

/-- The polynomials of the atlas have integer coefficients, degree at most `Y = sizeBound` and
`ℓ¹`-norm at most `2 ^ Y`. -/
theorem sizeLE (C : Set A) : (B.atlas A).SizeLE B.sizeBound C := by
  have one_le : 1 ≤ B.sizeBound := B.pow_mono (i := 0)
  -- The size of a multiplier is the absolute value of its exponent.
  have exponent_le (f : Chart B.r B.e) :
      (B.bound ^ 2 * f.poleExponent B.D B.j + B.bound).natAbs ≤ B.sizeBound :=
    calc _ ≤ B.bound ^ 2 * (f.poleExponent B.D B.j).natAbs + B.bound :=
          (Int.natAbs_add_le ..).trans (by simp [Int.natAbs_mul])
      _ ≤ B.bound ^ 2 * B.bound ^ 2 + B.bound := by
          grw [le_of_add_le_left (B.natAbs_poleExponent_add_le f)]
      _ ≤ B.sizeBound := by linarith [B.pow_four_add_le_sizeBound]
  exact
    { den _ := smallPolysOver_mono one_le subset_rfl (X_mem_smallPolysOver 2)
      coord _ := B.coord_mem_smallPolysOver C
      mult _ f := unitVarPow_mem_smallPolysOver _ (exponent_le f) }

variable (F : Type) [Field F] [NumberField F]

/-- The height from which the abc inequality `mul_absLogHeight₁_lt_mul_logRadical_add` holds in the
number field `F`. It is the bound `Y ^ (211815584 (s + 3) ^ 2 a n) (1 + log [F : ℚ]) ^ (2 ^ 21 n)` of
the Witt vanishing theorem (`InVanishingRange.degree_le`, the source of the numerals) for the degree
`Y = sizeBound`, the width `a = widthBound`, Witt vectors of length `n = m + 1` and vanishing chains
(`VanishingChain`) of length `s = 2`. -/
def threshold : ℝ :=
  B.sizeBound ^ (211815584 * ((2 + 3) ^ 2 * B.widthBound * (B.m + 1))) *
    (1 + log (finrank ℚ F)) ^ (2 ^ 21 * (B.m + 1))

/-- The threshold is at least `1 + log [F : ℚ]` times any smaller power of `sizeBound`. -/
theorem pow_mul_le_threshold {n : ℕ} (le : n ≤ 211815584 * ((2 + 3) ^ 2 * B.widthBound * (B.m + 1))) :
    B.sizeBound ^ n * (1 + log (finrank ℚ F)) ≤ B.threshold F :=
  mul_le_mul (pow_le_pow_right₀ (mod_cast B.pow_mono (i := 0)) le)
    (le_self_pow₀ (one_le_one_add_log_finrank F) (by simp)) (by positivity) (by positivity)

/-- The height from which the abc inequality holds, in closed form. If `B.bound ≤ 2 ^ n`, then
`threshold` is at most `2 ^ E (1 + log [F : ℚ]) ^ s` for `E ≥ 2 ^ 41 n r e (m + 4) ^ 2` and
`s ≥ 2 ^ 21 (m + 1)`. -/
theorem threshold_le {n E s : ℕ} (bound_le : B.bound ≤ 2 ^ n)
    (exponent_le : 2 ^ 41 * n * (B.r * B.e) * (B.m + 4) ^ 2 ≤ E)
    (degree_le : 2 ^ 21 * (B.m + 1) ≤ s) :
    B.threshold F ≤ 2 ^ E * (1 + log (finrank ℚ F)) ^ s := by
  -- By definition the first factor of the threshold is `(B.bound ^ a) ^ b`.
  let a := 2 * B.m + 7
  let b := 211815584 * ((2 + 3) ^ 2 * (160 * (B.r * B.e)) * (B.m + 1))
  have mul_le : n * a * b ≤ E :=
    calc _ = 211815584 * 4000 * n * (B.r * B.e) * ((2 * B.m + 7) * (B.m + 1)) := by ring
      _ ≤ 2 ^ 40 * n * (B.r * B.e) * (2 * (B.m + 4) * (B.m + 4)) := by gcongr <;> omega
      _ ≤ E := by linarith
  have factor_le : (B.bound ^ a) ^ b ≤ 2 ^ E := by
    grw [bound_le, ← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right two_pos mul_le
  exact mul_le_mul (mod_cast factor_le) (pow_le_pow_right₀ (one_le_one_add_log_finrank F) degree_le)
    (by positivity) (by positivity)

variable {F} {R : OrderWithModulus F}

/-- **The Witt vanishing theorem applies to this atlas at all large heights `H`.**
`InVanishingRange` collects its hypotheses that do not mention the atlas: bounds for `H`, and small
interpolants. The arguments are the number of variables, the length `2` of the chain, the length
`m + 1` of Witt vectors, the degree bound `sizeBound`, and `0` for the size of the constants, of
which there are none. It is enough that `H` is at least `threshold` and, for `d = [F : ℚ]` and the
modulus `I` of `R ⊆ 𝓞 F`, that the surplus `H / sizeBound ^ 2` is at least twice
`8 (1 + log d) + log (|D_F| N(I)) / d`. The arithmetic input `supplied` says that, up to one factor,
the elements of `R` are values of small polynomials over `ℤ` whose derivatives of orders `1` to `m`
vanish at the point; its threshold `1` does not involve the discriminant. -/
theorem inVanishingRange (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring) {H : ℝ}
    (large : B.threshold F ≤ H) (le_surplus : R.minkowskiThreshold ≤ H / B.sizeBound ^ 2 / 2) :
    InVanishingRange R B.widthBound 2 (B.m + 1) B.sizeBound 0 H where
  depth_pos := B.m.succ_pos
  mul_depth_le := calc 256 * (B.m + 1)
    _ ≤ B.bound ^ 2 := by nlinarith only [B.mul_le_bound, B.le_bound]
    _ ≤ _ := B.pow_mono
  width_mem.left := by linarith [mul_pos B.r_pos B.e_pos]
  width_mem.right := calc 160 * (B.r * B.e)
    _ ≤ B.bound ^ 2 := by nlinarith only [B.mul_le_bound, B.e_le, B.le_bound]
    _ ≤ _ := B.pow_mono
  coeffSize_nonneg := le_rfl
  degree_le := large
  -- There are no constants, and the threshold in `supplied` is one. So only a power of `sizeBound`
  -- is to be at most `H`, with `6464` for the `211815584` in the exponent of `threshold`.
  exists_threshold := ⟨1, le_rfl, supplied, by
    grw [← large, zero_add, one_le_one_add_log_finrank F]
    exact B.pow_mul_le_threshold F (by lia)⟩
  minkowskiThreshold_le := le_surplus

/-! ### No pole on a vanishing chain

Why a power of `P`: the number `X` bounds all parameters, and `P ^ X ^ 2` multiplies the gain
`2 h / r ≥ 128 h / X` by `X ^ 2`. Cauchy's estimate for its Taylor coefficients of weight at most
`p ^ m` loses only `U ^ X`, of mean order at most `X h(u) ≤ 64 X h`. So a *surplus* of at least
`64 h` remains.

The contradiction: the theorem gives a *vanishing chain*, a Witt vector `x` over an `𝔽̄_p`-algebra
and valuations at which these coefficients are very small. By elimination so is a nonzero polynomial
in `x₀`, and then `x₀` has no pole at these valuations. But a function without poles, here `x ^ X`,
has height below the surplus. -/

section Disc

open Valuation

variable {B} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra 𝔽̄_[p] S] [CharP S p]

/-- The field of constants, `𝔽̄_p`. -/
local notation "K" => 𝔽̄_[p]

/-- **A polynomial that imitates a differential is bounded on a small disc.** Let `x = c + U ^ k w`,
let the vectors `Chart.localInteger` have size `s ≥ 0` (`WittSizeLE`), and `U ^ (-k)` size `η`.
By `ImitatesDifferential`, `log |P(x)|` is at most `(X ^ 2 s - ν log |U₀|) p ^ m`, for the exponent
`ν` of the denominator. The same bound holds on the disc of radius `exp (-η)` about `x`. -/
theorem ImitatesDifferential.mem_ball_wittDiscNorm {P : JetRing K Unit (B.m + 1)}
    (hP : B.ImitatesDifferential P)
    (f : Chart B.r B.e) {v : Valuation S NNReal} {U : (WittVector p S)ˣ}
    {a w : WittVector p S} {s η : ℝ} (hs : 0 ≤ s)
    (size : ∀ l, v.WittSizeLE K (B.m + 1) s (f.localInteger a U.val w l))
    (inverse : v.WittSizeLE K (B.m + 1) η (U ^ (-f.k.val)).val) :
    P ∈ (v.wittDiscNorm (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) (-η)).ball K
      ((B.bound ^ 2 * s - f.poleExponent B.D B.j * log (v (U.val.coeff 0))) * p ^ B.m) := by
  -- A move of `x` by `Z` of size `-η` moves `w` and `a` by `t = U ^ (-k) Z`, which is integral.
  -- Test this at the generic point `x + Z`, for the Gauss norm `V`; constants `φ` keep their sizes.
  set k := f.k.val
  set x := Nat.cast f.c + (U ^ k).val * w
  let φ := WittVector.map (p := p) (C : S →+* JetRing S Unit (B.m + 1))
  let V := v.polydiscNorm p (B.m + 1) fun _ : Unit ↦ -η
  let Z := genericWittPoint p S (B.m + 1) ()
  let U' := U.map φ.toMonoidHom
  let t := φ (U ^ (-k)).val * Z
  have move_le : V.WittSizeLE K (B.m + 1) s t := .mono
    ((inverse.map polydiscNorm_C).mul (wittSizeLE_genericWittPoint ())) (by simpa)
  have moved_size (l) :
      V.WittSizeLE K (B.m + 1) s (f.localInteger (φ a + t) U'.val (φ w + t) l) := by
    have const : V.WittSizeLE K (B.m + 1) s (φ (f.localInteger a U.val w l)) :=
      (size l).map polydiscNorm_C
    fin_cases l
    · exact const.add move_le
    -- The other local integers read only `U` and `w - a`.
    all_goals simpa [Chart.localInteger, φ, U'] using const
  have point_eq : Nat.cast f.c + (U' ^ k).val * (φ w + t) = φ x + Z := by
    have cancel : φ (U ^ k).val * φ (U ^ (-k)).val = 1 := by simp [← map_mul]
    have power_eq : (U' ^ k).val = φ (U ^ k).val := by rw [← map_zpow, Units.coe_map]; rfl
    simp only [power_eq, x, t, map_add, map_mul, map_natCast]
    linear_combination Z * cancel
  -- The scale keeps its value, so `ImitatesDifferential` bounds `P(x + Z)`. Its Gauss norm is the
  -- norm on the disc.
  have same : V (U'.val.coeff 0) = v (U.val.coeff 0) := by simp [V, U', φ]
  have value_mem : ghostComponent B.m (U' ^ f.poleExponent B.D B.j).val *
      WittJet.eval K _ (fun _ ↦ φ x + Z) P ∈ V.ball K (B.bound ^ 2 * s * p ^ B.m) :=
    point_eq ▸ hP.value_mem f V U' _ _ hs moved_size
  rw [mem_ball_wittDiscNorm_iff_translate, translate_eq_eval, sub_mul, ← same]
  exact ghostComponent_zpow_mul_mem_ball_iff.1 value_mem

/-- **The radius of the disc.** In a chart `x = c + U ^ k w` let `U ^ (i + 1)` have size `s ≥ 0`
(`WittSizeLE`), and let `p > r`. Then `U ^ (-k)` has size `X (2 s - log |U₀|)`, for
`X = B.bound`. -/
theorem wittSizeLE_zpow_neg (hp : B.r < p) (f : Chart B.r B.e) {v : Valuation S NNReal}
    {U : (WittVector p S)ˣ} {s : ℝ} (hs : 0 ≤ s)
    (power_le : v.WittSizeLE K (B.m + 1) s (U.val ^ (f.i.val + 1))) :
    v.WittSizeLE K (B.m + 1) (B.bound * (2 * s - log (v (U.val.coeff 0))))
      (U ^ (-f.k.val)).val := by
  -- Read `U` as a root of `U ^ (i + 1)` (`zpow_of_pow`). We have `L = log |U₀| ≤ s`.
  set k := f.k.val
  set L := log (v (U.val.coeff 0))
  have L_le : L ≤ s := power_le.log_le_of_pow hs
  have not_dvd : ¬p ∣ f.i + 1 := Nat.not_dvd_of_pos_of_lt (by simp) (by linarith [f.i.2, B.e_le])
  have root : v.WittSizeLE K (B.m + 1) (-k * L + B.m * (s - (f.i + 1) * L)) (U ^ (-k)).val := by
    simpa using power_le.zpow_of_pow not_dvd (-k)
  -- Both bounds hold as `|k| ≤ r`, `i + 1 ≤ e` and `r + m e ≤ X`.
  have ⟨lower, upper⟩ : (-k : ℝ) ≤ B.bound ∧ (k + B.m * (f.i + 1) : ℝ) ≤ B.bound :=
    mod_cast by grind [bound, Nat.mul_le_mul_left B.m f.i.2]
  refine root.mono ?_
  calc _ ≤ -k * s + (k + B.m * (f.i + 1)) * (s - L) := by linear_combination B.m * f.i * hs
    _ ≤ B.bound * s + B.bound * (s - L) := by gcongr
    _ = _ := by ring

/-- **The multipliers are denominators of the low Taylor coefficients of `P ^ X ^ 2`.** Take such a
coefficient at `x`, of weight at most `p ^ m`, and a chart `x = c + U ^ k (a + b)` with the
multiplier `U ^ n`. Then its product with `U₀ ^ (n p ^ m)` is integral at a valuation where `a`,
`U ^ (i + 1)`, `U ^ i b` and `b ^ (i + 1)` are (`ClearsPoles`), if `p > r`. This is Cauchy's
estimate on a small disc about `x`. Elimination (`jet_elimination`) asks for the weights below
`p ^ m`. Here `P` imitates the form (`ImitatesDifferential`). -/
theorem clearsPoles (hp : B.r < p) {P : JetRing K Unit (B.m + 1)} (hP : B.ImitatesDifferential P)
    {σ : A →+* WittVector p K} {z : Fin 3 ⊕ Unit → WittVector p S}
    (isPoint : (B.atlas A).IsPoint (baseChange S σ) z)
    (v : Valuation S NNReal) {I} (low : WittJet.monomialWeight p I ≤ p ^ B.m) :
    (B.chartFamily A).ClearsPoles (B.m + 1) (B.sizeBound ^ 2) σ z v
      ((WittJet.translate _ (fun _ ↦ z (.inl 0)) (P ^ B.bound ^ 2)).coeff I) := by
  obtain ⟨x, y, u, rfl⟩ : ∃ x y u, z = point x y u :=
    ⟨z (.inl 0), z (.inl 1), .mkOfMulEqOne (z (.inl 2)) (z (.inr ())) (by simpa using isPoint ()),
      by simp [funext_iff, Fin.forall_fin_succ, Units.mkOfMulEqOne]⟩
  -- Let the local integers of the chart, where `x = c + U ^ k w`, have size `s`.
  intro f _ _ s hs le
  let U := f.scale u
  let a := Nat.cast f.shifted * y
  let w := f.coordinate x u
  set k := f.k.val
  have x_eq : Nat.cast f.c + (U ^ k).val * w = x := by
    simp [U, w, k, Chart.coordinate, mul_left_comm _ (_ - _)]
  have size (l) : v.WittSizeLE K (B.m + 1) s (f.localInteger a U.val w l) := by
    simpa using! (eval₂_coord _ x y u f l).subst (le l)
  -- As `U ^ (i + 1)` has size `s`, the power `U ^ (-k)` has size `η = X (2 s - L)`, `L = log |U₀|`.
  let L := log (v (U.val.coeff 0))
  let η := B.bound * (2 * s - L)
  have power_le : v.WittSizeLE K (B.m + 1) s (U.val ^ (f.i.val + 1)) := size 1
  have η_nonneg : 0 ≤ η := mul_nonneg (by simp) (by linarith [power_le.log_le_of_pow hs])
  have inverse : v.WittSizeLE K (B.m + 1) η (U ^ (-k)).val := wittSizeLE_zpow_neg hp f hs power_le
  -- So `P` is at most `exp μ` on the disc of radius `exp (-η)` about `x`. By Cauchy's estimate a
  -- coefficient `G` of `P ^ X ^ 2` of weight at most `p ^ m` is at most `exp (X ^ 2 μ + η p ^ m)`.
  let ν := f.poleExponent B.D B.j
  let μ := (B.bound ^ 2 * s - ν * L) * p ^ B.m
  have disc : P ∈ (v.wittDiscNorm (fun _ ↦ x) (-η)).ball K μ := by
    simpa only [k, x_eq] using hP.mem_ball_wittDiscNorm f hs size inverse
  let G := (WittJet.translate _ (fun _ ↦ x) (P ^ B.bound ^ 2)).coeff I
  have cauchy : G ∈ v.ball K (B.bound ^ 2 * μ + p ^ B.m * η) := by
    refine ball_mono ?_ (mem_ball_wittDiscNorm.1 (pow_mem_ball disc (B.bound ^ 2)) I)
    grw [mul_neg, sub_neg_eq_add, low]
    simp
  -- The multiplier `U ^ n` contributes the factor `|U₀| ^ (n p ^ m) = exp (n L p ^ m)`.
  let n : ℝ := B.bound ^ 2 * ν + B.bound
  -- It cancels the terms in `L`, and the remaining degree is below that of the chain.
  have cancel := calc B.bound ^ 2 * μ + p ^ B.m * η + n * L * p ^ B.m
    _ = (B.bound ^ 4 + 2 * B.bound) * s * p ^ B.m := by ring
    _ ≤ B.sizeBound ^ 2 * s * p ^ B.m := by
        gcongr
        exact mod_cast B.pow_four_add_le_sizeBound.trans (Nat.le_self_pow two_ne_zero _)
  -- So `U₀ ^ (n p ^ m) G` is at most `exp (sizeBound ^ 2 s p ^ m)`, which is the claim.
  rw [eval₂_point_unitVarPow]
  refine ghostComponent_zpow_mul_mem_ball_iff.2 (ball_mono (le_sub_iff_add_le.2 ?_) cauchy)
  simpa [n] using cancel

end Disc

variable {B}
  (forms : ∀ (p : ℕ) [Fact p.Prime], B.r < p → ∃ P : JetRing 𝔽̄_[p] Unit (B.m + 1),
    B.ImitatesDifferential P)

include forms in
open Valuation in
/-- **After the first round `x₀` has no pole.** A vanishing chain `𝒯` is a point `x, y, u` with
coordinates in the Witt vectors of an `𝔽̄_p`-algebra, with sets `T 0, T 1, …` of valuations; a
polynomial of degree at most `k = sizeBound ^ 2` in the Witt coordinates that has the multipliers of
a family as denominators on `T 0` is very small on `T 1`. If `p > k` and some polynomial imitates
the form at each prime above `r` (`forms`), then `x₀` is integral at each member `V` of `T 1`. -/
theorem coeff_zero_le_one (𝒯 : (B.atlas A).VanishingChain (B.m + 1) 2 (B.sizeBound ^ 2))
    (hp : B.sizeBound ^ 2 < 𝒯.p) {V} (hV : V ∈ 𝒯.T 1) :
    V.v ((𝒯.x (.inl 0)).coeff 0) ≤ 1 := by
  -- The low Taylor coefficients of `Q = P ^ X ^ 2` at `x` decay. By elimination so does `G(x₀)`,
  -- for a polynomial `G ≠ 0`, which cannot happen at a pole.
  let k := B.sizeBound ^ 2
  let x := 𝒯.x (.inl 0)
  let N := B.bound ^ 3
  let κ := eliminationDegree (Fintype.card Unit * (B.m + 1)) N
  have N_pos : 0 < N := B.pow_mono (i := 0)
  have κ_lt : κ < k := B.eliminationDegree_lt
  have N_lt : N < k := (le_eliminationDegree (by simp) N).trans_lt κ_lt
  have r_lt : B.r < 𝒯.p := by grind [B.mul_le_bound, Nat.le_self_pow three_ne_zero B.bound]
  obtain ⟨P, hP⟩ := forms 𝒯.p r_lt
  let Q := P ^ B.bound ^ 2
  let θ := 𝒯.p ^ B.m
  -- The degree of `Q` is at most `X ^ 2 (D + j) ≤ N`, and so is that of its Taylor coefficients.
  have degree_le : Q ∈ totalWeightLE 𝒯.p 𝔽̄_[𝒯.p] _ (N * θ) := by
    have weight_le : B.bound ^ 2 * ((B.D + B.j) * θ) ≤ N * θ := by
      grw [show B.D + B.j ≤ B.bound by linarith [B.mul_le_bound], ← mul_assoc, ← pow_succ]
    exact weightLE_mono weight_le (SetLike.pow_mem_graded _ hP.degree)
  let coeff (I) := (WittJet.translate _ (fun _ ↦ x) Q).coeff I
  have coeff_degree (I) : coeff I ∈ valuesDegreeLE (B.m + 1) k 𝒯.x := by
    unfold coeff
    rw [coeff_translate]
    exact valuesDegreeLE_mono N_lt.le <| valuesWeightLE_comp_le (fun _ ↦ _)
      (Submodule.mem_map_of_mem (hasseDeriv_mem_totalWeightLE degree_le le_self_add))
  have decay (I) (low : WittJet.monomialWeight 𝒯.p I ≤ θ) : coeff I ∈ V.decayGE k :=
    (𝒯.cleared () 0 _ (coeff_degree I) fun V _ ↦ clearsPoles r_lt hP 𝒯.isPoint V.v low).1 V hV
  -- In the terms of `jet_elimination`, `x` has size `h` and `Q` has order `θ` up to `exp (-k h θ)`.
  let h : ℝ := V.bound
  have size : V.v.WittSizeLE 𝔽̄_[𝒯.p] (B.m + 1) h x := V.le _
  have order : V.v.HasOrderAt (K := 𝔽̄_[𝒯.p]) (fun _ ↦ x) θ (θ * (N * h - k * h)) Q := by
    have le : -(k * h) * θ ≤ θ * (N * h - k * h) := by
      linarith [show 0 ≤ θ * (N * h) by positivity]
    exact fun I low ↦ ball_mono (mod_cast le) (decay I low.out.le)
  obtain ⟨G, G_ne, -, eliminates⟩ :=
    jet_elimination N_pos (NeZero.pos θ) (pow_ne_zero _ hP.ne_zero) (κ_lt.trans hp) degree_le
  have value_mem : aeval (fun _ ↦ x.coeff 0) G ∈ V.v.ball 𝔽̄_[𝒯.p] (κ * h - k * h) :=
    eliminates 𝒯.S V.v V.bound.coe_nonneg (by positivity) (fun _ ↦ size) order
  -- Elimination loses `κ h`, and `κ + 1 ≤ k`. So `G(x₀)` is at most `1 / x₀`.
  have loss_le : (κ + 1 : ℝ) ≤ k := mod_cast κ_lt
  have size_le : κ * h - k * h ≤ -h := by linear_combination h * loss_le
  exact le_one_of_aeval_mem_ball G_ne (size.coeff_zero_mem B.m.succ_pos)
    (ball_mono size_le value_mem)

include forms in
/-- **Large multipliers bound the height of `x`.** Let `R` be as in `inVanishingRange`, and let `g`
be at least `threshold` and twice the Minkowski threshold for the modulus of `R`. Let the point
`z = (x, y, u)` have heights at most `g`, and let each place have a chart with integral
coordinates, such that the mean of
`log |λ|_v` for their multipliers `λ` is at least `g`, the *surplus* (`gains`). Then `X = B.bound`
times the height of `x` is below `g`, given polynomials that imitate the form (`forms`). -/
theorem mul_absLogHeight₁_lt (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring) {g : ℝ}
    (large : B.threshold F ≤ g) (le_surplus : 2 * R.minkowskiThreshold ≤ g) {z : Fin 3 ⊕ Unit → F}
    (gains : (B.atlas (𝓞 F)).HasLargeMultipliers R g g z) :
    B.bound * absLogHeight₁ (z (.inl 0)) < g := by
  -- The Witt vanishing theorem applies with the bound `H = sizeBound ^ 2 g` for heights.
  let H : ℝ := B.sizeBound ^ 2 * g
  have one_le : (1 : ℝ) ≤ B.sizeBound ^ 2 := one_le_pow₀ (mod_cast B.pow_mono (i := 0))
  have le_H : g ≤ H := le_mul_of_one_le_left (by linarith [R.minkowskiThreshold_nonneg]) one_le
  have surplus_eq : H / B.sizeBound ^ 2 = g := mul_div_cancel_left₀ _ (by positivity)
  have range : InVanishingRange R B.widthBound 2 (B.m + 1) B.sizeBound 0 H :=
    B.inVanishingRange supplied (large.trans le_H) (by linarith)
  -- The polynomial `μ = x ^ X` has the size allowed for those of the atlas.
  let μ : MvPolynomial (Fin 3 ⊕ Unit) (𝓞 F) := .X (.inl 0) ^ B.bound
  have μ_mem : μ ∈ smallPolysOver B.sizeBound (R.logHouseBall 0) _ :=
    smallPolysOver_mono B.bound_le_sizeBound subset_rfl (X_pow_mem_smallPolysOver ..)
  -- In every chain `x` has no pole after the first round, and neither has `μ`.
  have no_pole (𝒯 : (B.atlas (𝓞 F)).VanishingChain (B.m + 1) 2 (B.sizeBound ^ 2))
      (hp : B.sizeBound ^ 2 < 𝒯.p) (V) (hV : V ∈ 𝒯.T 1) : V.v ((𝒯.value μ).coeff 0) ≤ 1 := by
    simpa [μ, ← WittVector.constantCoeff_apply] using
      pow_le_one' (coeff_zero_le_one forms 𝒯 hp hV) B.bound
  -- A function without poles has height below the surplus; apply this to the one function `μ`.
  calc _ = affineAbsLogHeight fun _ : Fin 1 ↦ aeval z μ := by
        simp [μ, ← absLogHeight₁_eq_affineAbsLogHeight]
    _ < H / B.sizeBound ^ 2 := affineAbsLogHeight_lt range (B.sizeLE _) B.width_add_le
        (gains.mono le_H surplus_eq.le) (fun _ ↦ μ_mem) fun 𝒯 hp V hV _ ↦ no_pole 𝒯 hp V hV
    _ = g := surplus_eq

/-! ### The abc inequality from an auxiliary polynomial -/

/-- **Small denominators give the hypothesis of the Witt vanishing theorem**
(`HasLargeMultipliers`). Let `x, y, u` have heights at most `g`, and let each place `v` have a chart
`f v` whose local integers are integral there (`IsValidAt`). If the denominators `U ^ ν` of
`dx ^ D x ^ j` have mean order at most `-2 g / X`, the order being `-log |·|_v`, then the
multipliers have the surplus `g`: the mean of `log |U ^ (X ^ 2 ν + X)|_v` is at least that. -/
theorem hasLargeMultipliers {x y : F} {u : Fˣ} {f : Place F → Chart B.r B.e} {g : ℝ}
    (valid : ∀ v, (f v).IsValidAt R x y u v) (height_le : ∀ l, absLogHeight₁ (![x, y, u] l) ≤ g)
    (cost_le : B.bound * placeAverage (fun v ↦ (f v).poleExponent B.D B.j * (f v).order u v) ≤
      -(2 * g)) :
    (B.atlas (𝓞 F)).HasLargeMultipliers R g g (point x y u) := by
  have g_nonneg : 0 ≤ g := (absLogHeight₁_nonneg _).trans (height_le 0)
  let o (v : Place F) := (f v).order u v
  let ν (v : Place F) := (f v).poleExponent B.D B.j
  -- The mean order of the scale is at most the height of `u`.
  have o_le (v : Place F) : o v ≤ log⁺ (v.abs u⁻¹.val) := by
    cases eq : (f v).scaled <;> simp [o, Chart.order, Chart.scale, eq, posLog_def]
  have finite : o.HasFiniteSupport := Chart.hasFiniteSupport_order f u
  have mean_le : placeAverage o ≤ g := by
    grw [placeAverage_mono o_le, ← absLogHeight₁_eq_placeAverage, ← height_le 2]
    simp
  -- The multiplier `μ` has `log |μ| = -X (X ν + 1) o`.
  let μ (v) := aeval (point x y u) ((B.chartFamily (𝓞 F)).multiplier (f v))
  have μ_eq (v) : μ v = ((f v).scale u ^ (B.bound ^ 2 * ν v + B.bound : ℤ)).val :=
    eval₂_point_unitVarPow ..
  have log_eq (v : Place F) : log (v.abs (μ v)) = -B.bound * (B.bound * (ν v * o v) + o v) := by
    simp [μ_eq, o, Chart.order, log_zpow]
    ring
  -- Its mean is `X ≥ 1` times the gain `2 g` less the loss `g`.
  have le_mean : 0 + g ≤ placeAverage fun v ↦ log (v.abs (μ v)) := by
    have one_le : (1 : ℝ) ≤ B.bound := mod_cast by linarith [B.le_bound]
    rw [funext log_eq, placeAverage_const_mul, placeAverage_add, placeAverage_const_mul]
    linear_combination (B.bound : ℝ) * (cost_le + mean_le) + g * one_le
  have near (v l) : R.IsNear 0 (aeval (point x y u) ((B.chartFamily (𝓞 F)).coord (f v) l)) v := by
    rw [aeval_def, eval₂_coord]
    exact valid v l
  exact
    { isPoint := by simp [IsPoint]
      height_le
      abs_coordWeight_le := by simp [g_nonneg]
      abs_γ_le := by simp [g_nonneg]
      exists_chart _ := ⟨f, near, fun v ↦ (μ_eq v).trans_ne (Units.ne_zero _), le_mean⟩ }

include forms in
/-- **The abc inequality from polynomials that imitate `dx ^ D x ^ j`**, for `j < D`. Let the height
`h` of `x ≠ 0, 1` be at least `threshold`, and let `log (|D_F| N(I)) / [F : ℚ] ≤ 3 e h / r`. Then
`(D - j) h < D (rad + avg δ + 96 h / r)`. The subring `R ⊆ 𝓞 F` with modulus `I` is as in
`inVanishingRange`, and `δ_v` is the order of `I` less that of a uniformiser, if positive
(`differentialOrder`). For `F = ℚ`, `R = ℤ` and `I = 1` the second hypothesis is empty and
`δ = 0`. -/
theorem mul_absLogHeight₁_lt_mul_logRadical_add (j_lt : B.j < B.D)
    (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring)
    {x : F} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (large : B.threshold F ≤ absLogHeight₁ x)
    (discr_le : (log (rootDiscr F) + placeAverage R.modulusSize) / B.e ≤
      3 * (absLogHeight₁ x / B.r)) :
    (B.D - B.j) * absLogHeight₁ x < B.D *
      (logRadical x + placeAverage (differentialOrder R.modulusSize) +
        96 * (absLogHeight₁ x / B.r)) := by
  -- Otherwise the multipliers have the surplus `64 h`, which is at most the height of `x ^ X`.
  set h := absLogHeight₁ x
  set ρ := h / B.r
  set rad := logRadical x + placeAverage (differentialOrder R.modulusSize)
  by_contra! excess : B.D * (rad + 96 * ρ) ≤ (B.D - B.j) * h
  set φ := R.minkowskiThreshold
  set L := 1 + log (finrank ℚ F)
  have h_nonneg : 0 ≤ h := absLogHeight₁_nonneg x
  have r_pos : (0 : ℝ) < B.r := mod_cast B.r_pos
  have h_eq : B.r * ρ = h := mul_div_cancel₀ h r_pos.ne'
  have r_le : (64 * B.r : ℝ) ≤ B.bound := mod_cast by linarith [B.mul_le_bound]
  -- The height is large against the Minkowski threshold `φ = 8 L + log (|D_F| N(I)) / [F : ℚ]`.
  have one_le : 1 ≤ L := one_le_one_add_log_finrank F
  have degree_le : 64 * L ≤ ρ := (le_div_iff₀ r_pos).2 <|
    calc 64 * L * B.r ≤ B.sizeBound ^ 1 * L := by
          grw [mul_right_comm, r_le, B.bound_le_sizeBound, pow_one]
      _ ≤ h := large.trans' <|
          B.pow_mul_le_threshold F (Nat.succ_le_of_lt (by positivity [B.e_pos, B.r_pos]))
  have ρ_le : ρ ≤ h := div_le_self h_nonneg (mod_cast B.r_pos)
  have φ_le : φ ≤ 4 * h :=
    calc φ = 8 * L + (log (rootDiscr F) + placeAverage R.modulusSize) := add_assoc ..
      _ ≤ 8 * L + B.r * (3 * ρ) := by grw [(div_le_iff₀' (mod_cast B.e_pos)).1 discr_le, B.e_le]
      _ ≤ 4 * h := by linarith [degree_le, ρ_le, h_eq]
  obtain ⟨y, u, f, height_le, valid, cost_le⟩ := Chart.exists_isValidAt_placeAverage_le
    (R := R) (D := B.D) (j := B.j) B.e_pos B.e_le hx₀ hx₁
  replace height_le (l) : absLogHeight₁ (![x, y, u] l) ≤ 64 * h :=
    (height_le l).trans (by linarith [φ_le, degree_le, ρ_le])
  have error_le : 3 * ρ + placeAverage R.modulusSize / B.e + 3 ≤ 8 * ρ := by
    grw [← log_rootDiscr_nonneg F, zero_add] at discr_le
    linarith [degree_le]
  -- The excess `96 D ρ` pays for the rounding error `48 (D + j) ρ`.
  have j_le : (B.j + 1 : ℝ) ≤ B.D := mod_cast j_lt
  have mean_le := calc placeAverage (fun v ↦ (f v).poleExponent B.D B.j * (f v).order u v)
    _ ≤ B.D * rad - (B.D - B.j) * h + 6 * (B.D + B.j) * (8 * ρ) := by grw [cost_le, error_le]
    _ ≤ -(48 * (B.D - B.j) * ρ) := by linarith [excess]
    _ ≤ -(2 * ρ) := by
        gcongr
        linarith
  -- As `X ≥ 64 r`, the multipliers have the surplus `64 h`. So `X h < 64 h`, but `X ≥ 64`.
  have gain : 64 * h ≤ B.bound * ρ := by grw [← r_le, mul_assoc, h_eq]
  have gains : (B.atlas (𝓞 F)).HasLargeMultipliers R (64 * h) (64 * h) (point x y u) :=
    hasLargeMultipliers valid height_le (by linear_combination (B.bound : ℝ) * mean_le + 2 * gain)
  have lt : B.bound * h < 64 * h :=
    mul_absLogHeight₁_lt forms supplied (by linarith) (by linarith) gains
  exact lt.not_ge (mul_le_mul_of_nonneg_right (mod_cast B.le_bound) h_nonneg)

end FormBounds

end Abc
end
end

open MvPolynomial WittJet JetCount Real NumberField WittVanishing OrderWithModulus
noncomputable section
namespace Abc.Sharp70
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 300
theorem aux {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] (few : Few p) :
    ∃ P : JetRing K Unit (128 + 1), P ≠ 0 ∧ ∀ c : Fin 2,
      IsAuxiliary p (5632+2730) (poleOrder 5632 5632 (5632+2730))
        (translate _ (fun _ ↦ (c.val : WittVector p K)) P) := by
  have deg (c : Fin 2) (j : Unit) :
      (5632+2473) * ∑ k, (C (c : WittVector p K) + X k).degreeOf j + 256 < 5632+2730 := by
    grw [Fintype.sum_subsingleton _ j, degreeOf_add_le, degreeOf_C, degreeOf_X_self]
    decide
  refine exists_isAuxiliary (B := 512 * p ^ 128) (NeZero.pos _) (by decide)
    (margin := by exact le_of_eq (by ring)) deg (few := ?_)
  simpa [Few, mul_add] using few

abbrev params (r : ℕ) (hr : 1 ≤ r) : FormBounds := ⟨128,5632,2730,r,1,one_pos,hr⟩

open Valuation FormBounds in
theorem forms {r : ℕ} (hr : 1 ≤ r) (p : ℕ) [Fact p.Prime] (hp : r < p) (few : Few p) :
    ∃ P : JetRing 𝔽̄_[p] Unit _, (params r hr).ImitatesDifferential P := by
  set B := params r hr
  let K := 𝔽̄_[p]
  obtain ⟨P, ne, hP⟩ := aux (K := K) few
  -- The translates `Q c = P(c + x)` have degree at most `D + j`, and `Q 0 = P`.
  let Q (c : Fin 2) := WittJet.translate _ (fun _ ↦ (c.val : WittVector p K)) P
  have degree (c) : Q c ∈ totalWeightLE p K _ ((B.D + B.j) * p ^ B.m) := by
    simpa [B, params, Q] using mem_totalWeightLE_of_multidegree_le (hP c).degree_le
  have Q_zero : Q 0 = P := by simp [Q, ← Pi.zero_def]
  refine ⟨P, ne, by simpa [Q_zero] using degree 0,
    fun f S _ _ _ v U a w s hs size ↦ ?_⟩
  -- As `e = 1`, the chart has `i = 0`. So `U` and `w = a + (w - a)` have size `s`.
  have integers : f.localInteger a U.val w = ![a, U.val, w - a, w - a] := by
    simp [Chart.localInteger]
  rw [integers] at size
  have hU : v.WittSizeLE K (B.m + 1) s U.val := size 1
  have hw : v.WittSizeLE K (B.m + 1) s w := by simpa using (size 0).add (size 2)
  -- The denominator `U ^ ν` of the chart clears the pole of the translate `P(c + x)`.
  let k (_ : Unit) : ℤ := f.k
  set ν := f.poleExponent B.D B.j
  have k_le (j) : (k j).natAbs ≤ B.r := by grind only [f.k.2, Set.mem_Icc]
  obtain ⟨R, clears⟩ : HasPoleOrderLE p ν k (Q f.c) := by
    by_cases zero : f.k.val = 0
    · -- The scale does not occur, and `ν = 0`.
      simpa [ν, k, Chart.poleExponent, poleOrder, zero] using! hasPoleOrderLE_zero
    have ν_eq : ν = poleOrder B.D B.D (B.D + B.j) k := by
      simp [ν, k, Chart.poleExponent, Nat.one_le_iff_ne_zero, zero]
    exact ν_eq ▸ (hP f.c).pole k fun j ↦ (k_le j).trans_lt hp
  -- The product `U₀ ^ (ν p ^ m) P(c + U ^ k w)` is the value of the polynomial `R` at
  -- `z = (U, w)`.
  let z (o : Option Unit) := o.elim U.val fun _ ↦ w
  have value_eq : WittVector.ghostComponent B.m (U ^ ν).val *
      WittJet.eval K _ (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) P = WittJet.eval K _ z R := by
    simpa [Q, k, eval_translate] using clears U fun _ ↦ w
  -- The degree of `R` is at most `|ν| + (r + 1) (D + j) ≤ X ^ 2`, and `z` has size `s`.
  have R_mem : R ∈ totalWeightLE p K _ (B.bound ^ 2 * p ^ B.m) :=
    clears.mem_totalWeightLE k_le (degree f.c) (B.natAbs_poleExponent_add_le f)
  have value_mem : WittJet.eval K _ z R ∈ v.ball K ((B.bound ^ 2 * p ^ B.m) • s) :=
    eval_mem_nsmul_of_mem_totalWeightLE ball_mono hs (Option.rec hU fun _ ↦ hw) R_mem
  rw [value_eq]
  simpa [mul_right_comm] using value_mem

theorem tighter {B : FormBounds}
    (forms : ∀ (p : ℕ) [Fact p.Prime], B.r < p → ∃ P, B.ImitatesDifferential (p := p) P)
    (fit : (6:ℝ) * (B.D + B.j) * (3 + 3/64) + 2 ≤ (B.D / 2 - B.j) * B.r)
    {x : ℚ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (large : B.threshold ℚ ≤ absLogHeight₁ x) :
    absLogHeight₁ x < 2 * logRadical x := by
  let R := top ℚ
  have supplied : SmallInterpolantsAbove (B.m+1) 1 R.toSubring := smallInterpolantsAbove_rat
  set h := absLogHeight₁ x
  set ρ := h / B.r
  have r_pos : (0 : ℝ) < B.r := mod_cast B.r_pos
  have h_eq : B.r * ρ = h := mul_div_cancel₀ h r_pos.ne'
  have r_le : (64 * B.r : ℝ) ≤ B.bound := mod_cast by linarith [B.mul_le_bound]
  have degree_le : 64 ≤ ρ := (le_div_iff₀ r_pos).2 <|
    calc 64 * B.r ≤ B.sizeBound ^ 1 * (1+log (Module.finrank ℚ ℚ)) := by
           rw [Module.finrank_self, Nat.cast_one, log_one, add_zero, mul_one, pow_one]
           exact r_le.trans (by exact_mod_cast B.bound_le_sizeBound)
         _ ≤ h := large.trans' <|
           B.pow_mul_le_threshold ℚ (Nat.succ_le_of_lt (by positivity [B.e_pos, B.r_pos]))
  have h_nonneg := absLogHeight₁_nonneg x
  have ρ_le : ρ ≤ h := div_le_self h_nonneg (mod_cast B.r_pos)
  have phi : R.minkowskiThreshold = 8 := by
    simp [R, OrderWithModulus.minkowskiThreshold, modulusSize_top, logDegreeRootDiscr, log_rootDiscr_rat]
  have delta : placeAverage (differentialOrder R.modulusSize) ≤ 0 := by
    simpa [R, modulusSize_top] using placeAverage_mono (differentialOrder_le R.modulusSize)
  obtain ⟨y, u, f, height_le, valid, cost_le⟩ := Chart.exists_isValidAt_placeAverage_le
    (R := R) (D := B.D) (j := B.j) B.e_pos B.e_le hx₀ hx₁
  replace height_le (l) : absLogHeight₁ (![x, y, u] l) ≤ 64 * h :=
    (height_le l).trans (by linarith)
  by_contra! bad
  have error_le : 3 * ρ + placeAverage R.modulusSize / B.e + 3 ≤ (3+3/64) * ρ := by
    simp [R, modulusSize_top]; linarith
  have mean_le := calc placeAverage (fun v ↦ (f v).poleExponent B.D B.j * (f v).order u v)
    _ ≤ B.D * (h / 2 + (0:ℝ)) - (B.D - B.j) * h + 6 * (B.D + B.j) * ((3+3/64) * ρ) := by
      grw [cost_le, delta, error_le, show logRadical x ≤ h / 2 by linarith]
    _ ≤ -(2 * ρ) := by
      have tmp := mul_le_mul_of_nonneg_right fit (by linarith : 0 ≤ ρ)
      rw [mul_assoc _ (B.r : ℝ) ρ, h_eq] at tmp
      linarith
  have gain : 64 * h ≤ B.bound * ρ := by
    grw [← r_le, mul_assoc, h_eq]
  have gains := B.hasLargeMultipliers valid height_le
    (by linear_combination (B.bound : ℝ) * mean_le + 2 * gain)
  have lt : B.bound * h < 64 * h :=
    FormBounds.mul_absLogHeight₁_lt forms supplied (by linarith) (by linarith) gains
  exact lt.not_ge (mul_le_mul_of_nonneg_right (mod_cast B.le_bound) h_nonneg)

/-- Exact rational threshold with the base bounded by 2^20. -/
theorem budget {r n : ℕ} (hr : 1 ≤ r) (small : 64 * (r + 128 + (5632+2730)) ≤ 2^20)
    (bound : 20 * 263 * (211815584 * (25 * (160*r) * 129)) ≤ 2^n) :
    (params r hr).threshold ℚ ≤ (2:ℝ) ^ (2^n : ℕ) := by
  simp only [FormBounds.threshold, Module.finrank_self, Nat.cast_one, log_one, add_zero, one_pow, mul_one]
  change ((↑((params r hr).bound ^ 263) : ℝ) ^ (211815584 * (25 * (160*(r*1)) * 129))) ≤ _
  rw [mul_one, Nat.cast_pow]
  have le : ((params r hr).bound : ℝ) ≤ 2^20 := by
    exact_mod_cast (show (params r hr).bound ≤ 2^20 from small)
  grw [le, ← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by rw [← mul_assoc]; exact bound)

/-- Slope-two bound (additive log error 2^(2^70)) over the rationals, relative to the pinned upstream development. -/
theorem at70 (x : ℚ) (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    absLogHeight₁ x ≤ 2 * logRadical x + (2:ℝ) ^ (2^70 : ℕ) := by
  let B := params 1800 (by decide)
  by_cases big : B.threshold ℚ ≤ absLogHeight₁ x
  · have f : ∀ (p : ℕ) [Fact p.Prime], B.r < p → ∃ P, B.ImitatesDifferential (p := p) P :=
      fun p _ h => forms (by decide : 1 ≤ 1800) p h (few p h)
    exact le_add_of_le_of_nonneg (tighter f (by norm_num [B, params]) h₀ h₁ big).le (by positivity)
  · exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (logRadical_nonneg x))
      ((le_of_not_ge big).trans (budget (r := 1800) (by decide) (by decide) (by decide)))

#print axioms at70

open UniqueFactorizationMonoid

private theorem log_le_of_add_eq {E : ℕ}
    (abc : ∀ x : ℚ, x ≠ 0 → x ≠ 1 → absLogHeight₁ x ≤ 2 * logRadical x + E)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    log c ≤ 2 * log (radical (a * b * c) : ℕ) + E := by
  -- The height of `a / c` is at least `log c`, and its radical is at most that of `a b c`.
  have hc : 0 < c := by omega
  have coprime_sum : a.Coprime c := add_eq ▸ Nat.coprime_self_add_right.2 coprime
  let x : ℚ := (a : ℤ) / (c : ℤ)
  have den_eq : (x.den : ℤ) = c := Rat.den_div_eq_of_coprime (mod_cast hc) coprime_sum
  have hx₀ : x ≠ 0 := by positivity
  have hx₁ : x ≠ 1 := ((div_lt_one (mod_cast hc)).2 (mod_cast by omega)).ne
  have height_le : log c ≤ absLogHeight₁ x := by
    grw [← Rat.cast_id x, absLogHeight₁_ratCast, ← le_max_right, Int.ofNat_inj.1 den_eq]
  have radical_le : logRadical x ≤ log (radical (a * b * c) : ℕ) := by
    refine truncatedCount_le_log_of_p_dvd radical_ne_zero fun v meets =>
      (dvd_radical_iff_of_irreducible v.prime_p (by positivity)).2 ?_
    -- At a prime that does not divide `a b c`, both `x` and `x - 1` are units.
    by_contra not_dvd
    simp only [v.prime_p.dvd_mul, not_or, ← v.valuation_natCast_eq_one_iff] at not_dvd
    have sub_one_eq : x - 1 = -b / c := by simp [x, ← add_eq, field]
    rw [Set.mem_ofPred_eq, sub_one_eq] at meets
    simp [x, not_dvd] at meets
  grw [height_le, ← radical_le]
  exact abc x hx₀ hx₁

/-- Multiplicative form for positive coprime summands. -/
private theorem abc_of_height {E : ℕ}
    (abc : ∀ x : ℚ, x ≠ 0 → x ≠ 1 → absLogHeight₁ x ≤ 2 * logRadical x + E)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    (c : ℝ) ≤ exp E * (radical (a * b * c) : ℕ) ^ 2 := by
  have hc : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← log_le_log_iff hc (by positivity), log_mul (exp_ne_zero _) (by positivity), log_exp,
    log_pow, Nat.cast_ofNat, add_comm]
  exact log_le_of_add_eq abc ha hb coprime add_eq

-- Keep the exponent symbolic in the arithmetic proofs.
private theorem cast_two_pow (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private theorem height_nat (x : ℚ) (hx : x ≠ 0) (hy : x ≠ 1) :
    absLogHeight₁ x ≤ 2 * logRadical x + ((2 ^ 2 ^ 70 : ℕ) : ℝ) := by
  rw [cast_two_pow]
  exact at70 x hx hy

/-- The integer abc inequality at slope two with logarithmic error 2^(2^70). -/
theorem abc_explicit {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    (c : ℝ) ≤ exp ((2 : ℝ) ^ (2^70 : ℕ)) * (radical (a * b * c) : ℕ) ^ 2 := by
  rw [← cast_two_pow]
  exact abc_of_height height_nat ha hb coprime add_eq

#print axioms abc_explicit

private theorem fermat_of_height {E n : ℕ}
    (abc : ∀ x : ℚ, x ≠ 0 → x ≠ 1 → absLogHeight₁ x ≤ 2 * logRadical x + E)
    (hn : E + 6 < n) : FermatLastTheoremFor n := by
  have abc_one := @abc_of_height E abc
  have n_ne : n ≠ 0 := by omega
  refine Theorems.Bridge.fermatLastTheoremFor_of_coprime n_ne
    fun x y z hx hy coprime add_eq ↦ ?_
  have x_lt : x < z := lt_of_pow_lt_pow_left' n (by grind [pow_pos hy n])
  have y_lt : y < z := lt_of_pow_lt_pow_left' n (by grind [pow_pos hx n])
  have three_le : 3 ≤ z := by
    -- Otherwise `x = y = 1` and `z = 2`, but `2 ^ n > 2`.
    by_contra lt
    obtain ⟨rfl, rfl, rfl⟩ : x = 1 ∧ y = 1 ∧ z = 2 := by omega
    have lt_pow : 2 ^ 1 < 2 ^ n := Nat.pow_lt_pow_right one_lt_two (by omega)
    simp [← add_eq] at lt_pow
  have bound : z ^ n ≤ 3 ^ E * radical (x ^ n * y ^ n * z ^ n) ^ 2 := by
    have real_bound := abc_one (pow_pos hx n) (pow_pos hy n) (coprime.pow n n) add_eq
    grw [← Real.exp_one_pow, Real.exp_one_lt_three.le] at real_bound
    norm_num at real_bound
    exact_mod_cast real_bound
  refine bound.not_gt ?_
  calc 3 ^ E * radical (x ^ n * y ^ n * z ^ n) ^ 2
      ≤ z ^ E * (z * z * z) ^ 2 := by
        grw [Theorems.Bridge.radical_pow_mul_pow_mul_pow_le hx hy (by omega), x_lt, y_lt, three_le]
    _ = z ^ (E + 6) := by ring
    _ < z ^ n := Nat.pow_lt_pow_right (by omega) hn

/-- Explicit Fermat threshold for positive natural bases. -/
theorem fermat_last_theorem_sharp {n : ℕ} (hn : 2 ^ 2 ^ 70 + 6 < n) {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x ^ n + y ^ n ≠ z ^ n := by
  exact fermat_of_height height_nat hn x y z hx.ne' hy.ne' hz.ne'

#print axioms fermat_last_theorem_sharp

end Abc.Sharp70
end
