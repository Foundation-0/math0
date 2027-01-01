/-
The integer radical comparison and the finiteness argument are adapted from
lsernau/abc-lean, Theorems/AbcManyTerms.lean and New/Corollaries/ManyTermAbc/Main.lean,
revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Licensed under Apache-2.0. See LICENSE and NOTICE.
This version applies the generic hyperplane bound with an explicit exceptional locus.
-/
import GenericHyperplaneJacobian
import Definitions.NumberField.Radical

/-!
# Generic abc for m+1 terms

The first coordinate normalizes the point, and the sum determines the last.
Only the m-1 middle ratios are tested for a small integer polynomial relation.
The resulting coefficient of the truncated count and of the log root
discriminant is the same for every dimension.
-/

open NumberField IsDedekindDomain Real Module Size Vojta UniqueFactorizationMonoid
namespace GenericAbc

variable {m B E : ℕ} {K : Type} [Field K]

/-- The m-1 independent ratios, in their original order. -/
def independentRatios (x : Fin (m + 1) → K) (i : Fin (m - 1)) : K :=
  x (Fin.succ (⟨i.val, by omega⟩ : Fin m)) / x 0

theorem independentRatios_succ {n : ℕ} (x : Fin (n + 1 + 1) → K) :
    independentRatios (m := n + 1) x = fun i : Fin n => x i.castSucc.succ / x 0 := rfl

variable [NumberField K]

/-- The finite primes at which the orders of the coordinates are not all equal. -/
def orderPrimes {ι : Type} (x : ι → K) : Set (HeightOneSpectrum (𝓞 K)) :=
  {p | ∃ i j, p.valuation K (x i) ≠ p.valuation K (x j)}

theorem orderPrimes_finite {ι : Type} [Finite ι] {x : ι → K} (hx : ∀ i, x i ≠ 0) :
    (orderPrimes x).Finite :=
  (Set.finite_iUnion fun i => HeightOneSpectrum.finite_setOf_valuation_ne_one (hx i)).subset
    fun _ ⟨i, j, ne⟩ => Set.mem_iUnion.2
      (not_forall.1 fun units => ne ((units i).trans (units j).symm))

/-- The height bound with any finite set of primes containing the unequal orders. -/
theorem generic_many_term_abc_on (hm : 2 ≤ m) (hB : 2 ≤ B) (room : m ≤ 2 ^ (B - 1))
    (hE : inequalityConstant (m - 1 + finrank ℚ K) B ≤ E)
    {x : Fin (m + 1) → K} (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0)
    (free : ¬ HasRelationOfSize E (independentRatios x))
    {S : Set (HeightOneSpectrum (𝓞 K))} (finite : S.Finite)
    (cover : orderPrimes x ⊆ S) :
    (1 - 1 / (B : ℝ)) * absLogHeight x ≤
      truncatedCount S + log m + log (rootDiscr K) + E / (B : ℝ) := by
  cases m with
  | zero => omega
  | succ n =>
    let y (i : Fin (n + 1)) := x i.succ / x 0
    have eq : 1 + ∑ i, y i = 0 := by
      rw [Fin.sum_univ_succ] at sum
      unfold y
      rw [← Finset.sum_div, eq_neg_of_add_eq_zero_right sum, neg_div, div_self (hx 0)]
      simp
    have small (i : Fin n) : absLogHeight₁ (y i.castSucc) ≤ absLogHeight x :=
      absLogHeight₁_div_le_absLogHeight x _ _
    have cost : inequalityConstant (n + finrank ℚ K) B ≤ E := hE
    obtain ⟨v, dual, last, bounded⟩ := hyperplane_log_jacobians hB room cost eq free
      (absLogHeight_nonneg x) small
    have equal (p) (hp : p ∉ S) (i j) : p.valuation K (x i) = p.valuation K (x j) :=
      Classical.byContradiction fun ne => hp (cover ⟨i, j, ne⟩)
    have bound := hyperplane_height_bound hx sum (y := y) (fun _ => rfl)
      dual last bounded finite equal
    rw [add_div] at bound
    rw [sub_mul, one_mul, one_div_mul_eq_div]
    linarith only [bound]

/-- The exact single-pole inequality outside the bounded-size relation locus. -/
theorem generic_many_term_abc_explicit (hm : 2 ≤ m) (hB : 2 ≤ B) (room : m ≤ 2 ^ (B - 1))
    (hE : inequalityConstant (m - 1 + finrank ℚ K) B ≤ E)
    {x : Fin (m + 1) → K} (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0)
    (free : ¬ HasRelationOfSize E (independentRatios x)) :
    (1 - 1 / (B : ℝ)) * (Height.logHeight x / finrank ℚ K) ≤
      truncatedCount {p : HeightOneSpectrum (𝓞 K) |
        ∃ i j, p.valuation K (x i) ≠ p.valuation K (x j)} +
        log m + log (rootDiscr K) + E / (B : ℝ) := by
  rw [← absLogHeight_eq_logHeight_div_finrank]
  exact generic_many_term_abc_on hm hB room hE hx sum free (orderPrimes_finite hx) le_rfl

/-- Both arithmetic terms have coefficient B/(B-1). -/
theorem generic_many_term_abc_rpow (hm : 2 ≤ m) (hB : 2 ≤ B) (room : m ≤ 2 ^ (B - 1))
    (hE : inequalityConstant (m - 1 + finrank ℚ K) B ≤ E)
    {x : Fin (m + 1) → K} (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0)
    (free : ¬ HasRelationOfSize E (independentRatios x)) :
    absLogHeight x ≤ (B : ℝ) / (B - 1) *
      (truncatedCount (orderPrimes x) + log m + log (rootDiscr K) + E / (B : ℝ)) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have bound := generic_many_term_abc_on hm hB room hE hx sum free (orderPrimes_finite hx) le_rfl
  have inv : (B : ℝ) / (B - 1) * (1 - 1 / B) = 1 := by
    have pos : 0 < (B : ℝ) - 1 := by linarith
    field_simp
  have p : 0 ≤ (B : ℝ) / (B - 1) := div_nonneg (by positivity) (by linarith)
  simpa only [← mul_assoc, inv, one_mul] using mul_le_mul_of_nonneg_left bound p

/-- Use any explicit B meeting the size and slope requirements. -/
theorem generic_many_term_abc_epsilon (hm : 2 ≤ m) (hB : 2 ≤ B) (room : m ≤ 2 ^ (B - 1))
    {ε : ℝ} (hε : 0 < ε) (slope : 1 / ε ≤ (B : ℝ) - 1)
    (hE : inequalityConstant (m - 1 + finrank ℚ K) B ≤ E)
    {x : Fin (m + 1) → K} (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0)
    (free : ¬ HasRelationOfSize E (independentRatios x)) :
    absLogHeight x ≤ (1 + ε) * (truncatedCount (orderPrimes x) + log (rootDiscr K)) +
      (B : ℝ) / (B - 1) * (log m + E / (B : ℝ)) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have le : (B : ℝ) / (B - 1) ≤ 1 + ε := by
    rw [div_le_iff₀ (sub_pos.mpr hb)]
    linarith [(div_le_iff₀ hε).mp slope]
  have pos : 0 ≤ truncatedCount (orderPrimes x) + log (rootDiscr K) :=
    add_nonneg truncatedCount_nonneg (log_rootDiscr_nonneg K)
  refine (generic_many_term_abc_rpow hm hB room hE hx sum free).trans ?_
  linear_combination mul_le_mul_of_nonneg_right le pos

/-- At a prime outside the radical all the integral coordinates are units.
The comparison needs no pairwise coprimality. -/
theorem orderPrimes_int_le {ι : Type} [Fintype ι] {x : ι → ℤ} (hx : ∀ i, x i ≠ 0) :
    truncatedCount (orderPrimes (Int.cast ∘ x : ι → ℚ)) ≤
      log (radical (∏ j, x j).natAbs : ℕ) := by
  have prod_ne : (∏ j, x j).natAbs ≠ 0 := by simp [Finset.prod_eq_zero_iff, hx]
  refine truncatedCount_le_log_of_p_dvd radical_ne_zero fun v ⟨j, l, ne⟩ =>
    (dvd_radical_iff_of_irreducible v.prime_p prod_ne).2 ?_
  by_contra not_dvd
  have unit (i) : v.valuation ℚ (x i) = 1 := by
    have abs_unit : v.valuation ℚ (x i).natAbs = 1 := v.valuation_natCast_eq_one_iff.2 fun dvd =>
      not_dvd (dvd.trans (Int.natAbs_dvd_natAbs.2 (Finset.dvd_prod_of_mem x (by simp))))
    obtain eq | eq := abs_choice (x i : ℚ) <;> simpa [eq] using abs_unit
  exact ne ((unit j).trans (unit l).symm)

/-- The integer inequality for a primitive vector with all coordinates nonzero.
For the rational field the size parameter uses dimension plus degree equal to m. -/
theorem generic_many_term_abc_int (hm : 2 ≤ m) (hB : 2 ≤ B) (room : m ≤ 2 ^ (B - 1))
    (hE : inequalityConstant m B ≤ E) {x : Fin (m + 1) → ℤ}
    (coprime : Finset.univ.gcd x = 1) (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0)
    (free : ¬ HasRelationOfSize E (independentRatios (Int.cast ∘ x : _ → ℚ))) (i) :
    |(x i : ℝ)| ≤ exp ((B : ℝ) / (B - 1) * (log m + E / (B : ℝ))) *
      (radical (∏ j, x j) : ℤ) ^ ((B : ℝ) / (B - 1)) := by
  have height_le : log |(x i : ℝ)| ≤ absLogHeight (Int.cast ∘ x : _ → ℚ) := by
    rw [absLogHeight_eq_logHeight_div_finrank, Rat.logHeight_eq_max_abs_of_gcd_eq_one coprime,
      finrank_self, Nat.cast_one, div_one]
    exact log_le_log (by simp [hx]) (mod_cast Finite.le_ciSup (fun j => |x j|) i)
  have cost : inequalityConstant (m - 1 + finrank ℚ ℚ) B ≤ E := by
    rw [finrank_self, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact hE
  have bound := generic_many_term_abc_rpow hm hB room cost (x := Int.cast ∘ x)
    (fun j => by simpa using hx j) (by simpa using congr(($sum : ℚ))) free
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have pos : 0 ≤ (B : ℝ) / (B - 1) := div_nonneg (by positivity) (by linarith)
  have count := mul_le_mul_of_nonneg_left (orderPrimes_int_le hx) pos
  have discr : log (rootDiscr ℚ) = 0 := by simp
  rw [discr, add_zero] at bound
  rw [← Int.radical_natAbs_eq_radical, Int.cast_natCast, rpow_def_of_pos (by positivity),
    ← exp_add, ← log_le_iff_le_exp (by simp [hx])]
  linear_combination height_le + bound + count

/-- A convenient choice for the slope 1+ε. The explicit theorems also
allow smaller parameters when m ≤ 2^(B-1) can be checked directly. -/
noncomputable def abcParameter (m : ℕ) (ε : ℝ) : ℕ :=
  max (m + 1) (⌈1 / ε⌉₊ + 1)

theorem abcParameter_spec (hm : 2 ≤ m) (ε : ℝ) :
    2 ≤ abcParameter m ε ∧ m ≤ 2 ^ (abcParameter m ε - 1) ∧
    1 / ε ≤ (abcParameter m ε : ℝ) - 1 := by
  have m_le : m + 1 ≤ abcParameter m ε := le_max_left ..
  have ceil_le : ⌈1 / ε⌉₊ + 1 ≤ abcParameter m ε := le_max_right ..
  refine ⟨by omega, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_⟩
  have cast : (⌈1 / ε⌉₊ : ℝ) + 1 ≤ abcParameter m ε := by exact_mod_cast ceil_le
  exact (Nat.le_ceil _).trans (by linarith)

/-- The slope choice and the exceptional locus are both explicit. -/
theorem generic_many_term_abc_of_eps (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {x : Fin (m + 1) → K} (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0) :
    let b := abcParameter m ε
    let e := inequalityConstant (m - 1 + finrank ℚ K) b
    ¬ HasRelationOfSize e (independentRatios x) →
      absLogHeight x ≤ (1 + ε) * (truncatedCount (orderPrimes x) + log (rootDiscr K)) +
        (b : ℝ) / (b - 1) * (log m + e / (b : ℝ)) := by
  obtain ⟨two, room, slope⟩ := abcParameter_spec hm ε
  exact fun free => generic_many_term_abc_epsilon hm two room hε slope le_rfl hx sum free

/-- The primitive integer form with exponent literally 1+ε. -/
theorem generic_many_term_abc_int_of_eps (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε)
    {x : Fin (m + 1) → ℤ} (coprime : Finset.univ.gcd x = 1)
    (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0) :
    let b := abcParameter m ε
    let e := inequalityConstant m b
    ¬ HasRelationOfSize e (independentRatios (Int.cast ∘ x : _ → ℚ)) →
      ∀ i, |(x i : ℝ)| ≤ exp ((b : ℝ) / (b - 1) * (log m + e / (b : ℝ))) *
        (radical (∏ j, x j) : ℤ) ^ (1 + ε) := by
  intro b e free i
  obtain ⟨two, room, slope⟩ := abcParameter_spec hm ε
  refine (generic_many_term_abc_int hm two room le_rfl coprime hx sum free i).trans ?_
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hb : (1 : ℝ) < abcParameter m ε := by
    exact_mod_cast (show 1 < abcParameter m ε by omega)
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (show (1 : ℤ) ≤ radical (∏ j, x j) from Int.radical_pos _)
  · rw [div_le_iff₀ (sub_pos.mpr hb)]
    linarith [(div_le_iff₀ hε).mp slope]

#print axioms independentRatios_succ
#print axioms orderPrimes_finite
#print axioms generic_many_term_abc_on
#print axioms generic_many_term_abc_explicit
#print axioms generic_many_term_abc_rpow
#print axioms generic_many_term_abc_epsilon
#print axioms orderPrimes_int_le
#print axioms generic_many_term_abc_int
#print axioms abcParameter_spec
#print axioms generic_many_term_abc_of_eps
#print axioms generic_many_term_abc_int_of_eps
end GenericAbc
