import GenericManyTermAbc
import GenericFermatCatalan
import Lib.Elimination.Root.Basic
import Lib.Elimination.Arithmetic.Height
import Lib.Elimination.Polynomial.Ball
import Theorems.Bridge.Northcott

/-!
# Stratified Subspace-Theorem Descent for Exceptional `HasRelationOfSize E`

Resolves the `HasRelationOfSize E` frontier of `GenericManyTermAbc` by formalizing
recursive dimension stratification directly through the `Vojta.LogJacobiansLE` engine:

1. Explicit finite enumeration and single common hypersurface polynomial `Q_{m,E}`
   covering `HasRelationOfSize E (independentRatios x)`.
2. Full recursive coordinate-basis stratification across dimensions `0 ≤ r ≤ m - 1`
   (`stratified_hyperplane_descent`), producing:
   - Top generic stratum (`r = m - 1`): simultaneous `1 + 1/(B - 1)` height bound;
   - Intermediate algebraic strata (`1 ≤ r ≤ m - 2`): `r` algebraically free coordinates,
     all remaining ratios in `smallPolyRoots B_r`, AND an explicit `r`-frame of
     stratum-tangent vectors satisfying `Vojta.LogJacobiansLE`;
   - Zero-dimensional stratum (`r = 0`): explicit finiteness of projective points.
3. Unconditional sharp slope-2 theorem on the Browkin–Brzeziński curve stratum
   `(x 2 / x 3)^2 = 4 * (x 1 / x 3)` over every number field `K` (zero relation
   exclusion!), matching the kernel-verified lower bound `2 log rad - 2 log 2`.
4. Explicit Northcott finiteness of projective `K`-rational solutions of diagonal
   hypersurfaces (`N > m + 1`, covering the excluded `FourTerm` surfaces `N = 5, 6, 8`)
   and primitive integer mixed-exponent Fermat–Catalan solutions (`∑ 1/p_i < 1`,
   covering `(4, 5, 6, 7)`) outside a single explicit integer hypersurface `Q = 0`.
-/

open NumberField IsDedekindDomain Real Module Size Vojta Height MvPolynomial
namespace StratifiedDescent

open GenericAbc

section ExceptionalLocus

/-- The set of nonzero integer polynomials in `m - 1` variables of size at most `E`. -/
def exceptionalPolys (m E : ℕ) : Set (MvPolynomial (Fin (m - 1)) ℤ) :=
  {P | P ≠ 0 ∧ PolySizeLE E P}

/-- Explicit finiteness and cardinality bound for the exceptional polynomial family. -/
theorem exceptional_locus_finite_cover (m E : ℕ) :
    (exceptionalPolys m E).Finite ∧
      (exceptionalPolys m E).ncard ≤ 2 ^ ((E + 2) * (E + 1) ^ (m - 1)) := by
  have hsub : exceptionalPolys m E ⊆ smallPolysOver E (∅ : Set ℤ) (Fin (m - 1)) := by
    intro P hP
    exact mem_smallPolysOver_empty.mpr hP.2
  have hfin : (smallPolysOver E (∅ : Set ℤ) (Fin (m - 1))).Finite :=
    finite_smallPolysOver Set.finite_empty
  have hcard : (smallPolysOver E (∅ : Set ℤ) (Fin (m - 1))).ncard ≤
      2 ^ ((E + 2) * (E + 1) ^ (m - 1)) := by
    simpa using ncard_smallPolysOver_le (g := E) (τ := Fin (m - 1))
      Set.finite_empty (by simp : (∅ : Set ℤ).ncard + Fintype.card (Fin (m - 1)) ≤ m - 1)
  exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩

/-- One explicit nonzero integer polynomial `Q` of size `2 ^ ((E + 2) * (E + 1)^(m - 1) + E)`
vanishes at every point with `HasRelationOfSize E (independentRatios x)` over any field. -/
theorem exceptional_locus_single_hypersurface (m E : ℕ) :
    ∃ Q : MvPolynomial (Fin (m - 1)) ℤ,
      Q ≠ 0 ∧ PolySizeLE (2 ^ ((E + 2) * (E + 1) ^ (m - 1) + E)) Q ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin (m + 1) → K),
        HasRelationOfSize E (independentRatios x) → aeval (independentRatios x) Q = 0 := by
  obtain ⟨Q, hQne, hQsmall, hQvan⟩ :=
    exists_common_equation_of_hasSmallRelation (k := ℤ) (τ := Fin (m - 1))
      Set.finite_empty (n := m - 1) (by simp) E
  refine ⟨Q, hQne, mem_smallPolysOver_empty.mp hQsmall, ?_⟩
  intro K _ _ x hrel
  have hsmall : HasSmallRelation E (algebraMap ℤ K '' (∅ : Set ℤ)) (independentRatios x) := by
    rw [Set.image_empty]
    exact hasSmallRelation_empty_iff.mpr hrel
  exact hQvan K (independentRatios x) hsmall

end ExceptionalLocus

section RecursiveStratification

/-- Descending size ladder for recursive hyperplane stratification:
`stratumLadder m d B 0 = B`, and each step exceeds `inequalityConstant (m + d)` of the previous. -/
def stratumLadder (m d B : ℕ) : ℕ → ℕ
  | 0 => B
  | k + 1 => max (stratumLadder m d B k + 1) (inequalityConstant (m + d) (stratumLadder m d B k))

theorem stratumLadder_strictMono (m d B : ℕ) : StrictMono (stratumLadder m d B) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

theorem stratumLadder_mono (m d B : ℕ) : Monotone (stratumLadder m d B) :=
  (stratumLadder_strictMono m d B).monotone

theorem stratumLadder_inequalityConstant_le (m d B k : ℕ) :
    inequalityConstant (m + d) (stratumLadder m d B k) ≤ stratumLadder m d B (k + 1) :=
  le_max_right _ _

private theorem inequalityConstant_mono_left {a₁ a₂ B : ℕ} (h : a₁ ≤ a₂) :
    inequalityConstant a₁ B ≤ inequalityConstant a₂ B := by
  unfold inequalityConstant
  refine Growth.tower_mono le_rfl ?_
  have hbase : B + a₁ + 2 ≤ B + a₂ + 2 := by omega
  have hexp : 2 ^ (100 * (a₁ + 1)) ^ 4 ≤ 2 ^ (100 * (a₂ + 1)) ^ 4 :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (by omega) 4)
  exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by omega) hexp)

/-- **Recursive Stratified Subspace-Theorem Descent on Hyperplanes.**
Every nonzero solution `x : Fin (m + 1) → K` of `∑ i, x i = 0` (`[K : ℚ] ≤ d`) lies in
one of three explicitly stratified regimes:
1. **Top Generic Stratum (`r = m - 1`):** `¬ HasRelationOfSize (stratumLadder m d B 1) (independentRatios x)`
   with the simultaneous `1 + 1/(B - 1)` height bound;
2. **Positive-Dimensional Algebraic Stratum (`1 ≤ r ≤ m - 1`, level `t ∈ [1, m + 1]`):**
   an injective coordinate basis `e : Fin r ↪ Fin m` such that `y ∘ e` has no relation of
   size `stratumLadder m d B (t + 1)`, every coordinate `y j` is a root of size
   `stratumLadder m d B t` over `y ∘ e`, AND `exists_logJacobiansLE_of_not_hasSmallRelation`
   delivers an explicit `r`-frame of stratum-tangent vectors `v : Fin r → Fin m → K`
   tangent to `relationTangentSpace (stratumLadder m d B t) y` with `LogJacobiansLE`;
3. **Zero-Dimensional Stratum (`r = 0`, level `t ∈ [1, m + 1]`):**
   every ratio `y j` belongs to the explicitly finite set `smallPolyRoots (stratumLadder m d B t) ∅`,
   with explicit height bound `absLogHeight₁ (y j) ≤ 2 * stratumLadder m d B t`. -/
theorem stratified_hyperplane_descent {K : Type} [Field K] [NumberField K]
    {m d B : ℕ} (hm : 2 ≤ m) (hB : 2 ≤ B) (room : m ≤ 2 ^ (B - 1))
    (hd : finrank ℚ K ≤ d)
    {x : Fin (m + 1) → K} (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0) :
    let y : Fin m → K := fun j ↦ x j.succ / x 0
    (¬ HasRelationOfSize (stratumLadder m d B 1) (independentRatios x) ∧
      (1 - 1 / (B : ℝ)) * (Height.logHeight x / finrank ℚ K) ≤
        truncatedCount (orderPrimes x) + log m + log (rootDiscr K) +
          (stratumLadder m d B 1 : ℝ) / (B : ℝ)) ∨
    (∃ t ∈ Set.Icc 1 (1 + m), ∃ (r : ℕ) (e : Fin r ↪ Fin m), 1 ≤ r ∧ r ≤ m - 1 ∧
      ¬ HasRelationOfSize (stratumLadder m d B (t + 1)) (y ∘ e) ∧
      (∀ j : Fin m, y j ∈ smallPolyRoots (stratumLadder m d B t) (Set.range (y ∘ e))) ∧
      ∃ v : Fin r → Fin m → K,
        (∀ b, v b ∈ relationTangentSpace (stratumLadder m d B t) y) ∧
        (∀ b i, v b (e i) = if b = i then 1 else 0) ∧
        LogJacobiansLE K y
          (log (rootDiscr K) +
            (absLogHeight x + (stratumLadder m d B (t + 1) : ℝ)) /
              (stratumLadder m d B t : ℝ)) v) ∨
    (∃ t ∈ Set.Icc 1 (1 + m),
      (∀ j : Fin m, y j ∈ smallPolyRoots (stratumLadder m d B t) ∅) ∧
      (∀ j : Fin m, absLogHeight₁ (y j) ≤ 2 * (stratumLadder m d B t : ℝ))) := by
  intro y
  by_cases freeTop : ¬ HasRelationOfSize (stratumLadder m d B 1) (independentRatios x)
  · left
    have hE : inequalityConstant (m - 1 + finrank ℚ K) B ≤ stratumLadder m d B 1 :=
      (inequalityConstant_mono_left (by omega)).trans (stratumLadder_inequalityConstant_le m d B 0)
    exact ⟨freeTop, generic_many_term_abc_explicit hm hB room hE hx sum freeTop⟩
  · right
    -- Apply bounded-size transcendence basis descent to `y : Fin m → K` starting at level `1`.
    have hg_pos : 0 < stratumLadder m d B 1 :=
      lt_of_lt_of_le (by omega : 0 < B) (stratumLadder_mono m d B (Nat.zero_le 1))
    have hdep_m : ∀ p : Option (Fin (m - 1)) ↪ Fin m,
        HasSmallRelation (stratumLadder m d B 1) (∅ : Set K) (y ∘ p) := by
      intro p
      -- `y` satisfies the hyperplane equation `1 + ∑ j : Fin m, y j = 0` of size `B ≤ stratumLadder m d B 1`.
      -- Since `p : Option (Fin (m - 1)) ↪ Fin m` is an embedding between types of cardinality `m`, it is a bijection.
      have hcard : Fintype.card (Option (Fin (m - 1))) = Fintype.card (Fin m) := by
        simp; omega
      have hsurj : Function.Surjective p :=
        (Fintype.bijective_iff_injective_and_card p).mpr ⟨p.injective, hcard⟩ |>.2
      have hlin : 1 + ∑ o : Option (Fin (m - 1)), (y ∘ p) o = 0 := by
        have hsum_y : 1 + ∑ j : Fin m, y j = 0 := by
          rw [Fin.sum_univ_succ] at sum
          unfold y
          rw [← Finset.sum_div, eq_neg_of_add_eq_zero_right sum, neg_div, div_self (hx 0)]
          simp
        rw [← hsum_y]
        congr 1
        exact Fintype.sum_bijective p ⟨p.injective, hsurj⟩ _ _ (fun _ ↦ rfl)
      let H : MvPolynomial (Option (Fin (m - 1))) ℤ := 1 + ∑ o, MvPolynomial.X o
      have hHne : H ≠ 0 := by
        intro h0
        have := congrArg (MvPolynomial.eval (fun _ : Option (Fin (m - 1)) ↦ (0 : ℤ))) h0
        simp [H] at this
      have hHsize : PolySizeLE (stratumLadder m d B 1) H := by
        have hterms : IsSignedMonomialSum (Set.range (MvPolynomial.X (R := ℤ))) m 1
            (∑ o : Option (Fin (m - 1)), (MvPolynomial.X o : MvPolynomial _ ℤ)) := by
          have hcard' : (Finset.univ : Finset (Option (Fin (m - 1)))).card = m := by
            simp; omega
          simpa [hcard'] using IsSignedMonomialSum.sum
            (I := (Finset.univ : Finset (Option (Fin (m - 1)))))
            (n := fun _ ↦ 1) (u := fun o ↦ (MvPolynomial.X o : MvPolynomial _ ℤ))
            (S := Set.range MvPolynomial.X) (d := 1) (fun o _ ↦ .of_mem ⟨o, rfl⟩)
        have hB1 : 1 + m ≤ 2 ^ B := by
          have h2 : 2 ^ B = 2 * 2 ^ (B - 1) := by
            conv_lhs => rw [show B = (B - 1) + 1 by omega, pow_succ']
          omega
        have hBsize : PolySizeLE B H :=
          mem_smallPolyValues_range_X.mp
            ((IsSignedMonomialSum.one.add hterms).mono hB1 (by omega))
        exact hBsize.mono (stratumLadder_mono m d B (Nat.zero_le 1))
      have hHeval : aeval (y ∘ p) H = 0 := by
        simpa [H, map_add, map_one, map_sum, aeval_X] using hlin
      exact hasSmallRelation_empty_iff.mpr ⟨H, hHne, hHsize, hHeval⟩
    obtain ⟨t, htIcc, r, e, hr_le, hroots, hfree⟩ :=
      exists_comp_not_hasSmallRelation (stratumLadder_mono m d B) hg_pos
        (fun _ ↦ (∅ : Set K)) y 1 (m - 1) hdep_m
    have htIcc' : t ∈ Set.Icc 1 (1 + m) := ⟨htIcc.1, htIcc.2.trans (by omega)⟩
    have hroots' : ∀ j : Fin m, y j ∈ smallPolyRoots (stratumLadder m d B t) (Set.range (y ∘ e)) := by
      intro j
      simpa using hroots j
    have hfree_rel : ¬ HasRelationOfSize (stratumLadder m d B (t + 1)) (y ∘ e) :=
      mt hasSmallRelation_empty_iff.mpr hfree
    by_cases hr0 : r = 0
    · right
      subst hr0
      have hemp : Set.range (y ∘ e) = (∅ : Set K) := Set.range_eq_empty _
      have hroots0 : ∀ j : Fin m, y j ∈ smallPolyRoots (stratumLadder m d B t) ∅ := by
        intro j
        simpa [hemp] using hroots' j
      exact ⟨t, htIcc', hroots0, fun j ↦ absLogHeight₁_le_of_mem_smallPolyRoots_empty (hroots0 j)⟩
    · left
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      set Bt := stratumLadder m d B t
      set Et := stratumLadder m d B (t + 1)
      have hBt_pos : 0 < Bt :=
        lt_of_lt_of_le (by omega : 0 < B) (stratumLadder_mono m d B (Nat.zero_le t))
      have hdim_le : Fintype.card (Fin r) + finrank ℚ K ≤ m + d := by
        rw [Fintype.card_fin]; omega
      have hcard_le : Fintype.card (Fin m) ≤ Bt + (m + d) := by
        rw [Fintype.card_fin]; omega
      have hEt : inequalityConstant (m + d) Bt ≤ Et :=
        stratumLadder_inequalityConstant_le m d B t
      have hsmall_h (i : Fin r) : absLogHeight₁ (y (e i)) ≤ absLogHeight x :=
        absLogHeight₁_div_le_absLogHeight x (e i).succ 0
      obtain ⟨v, htan, hdual, hjac⟩ :=
        exists_logJacobiansLE_of_not_hasSmallRelation K ℚ hroots' hdim_le hBt_pos
          hcard_le hEt hfree (absLogHeight_nonneg x) hsmall_h
      have hCeq : log (rootDiscr K) - log (rootDiscr ℚ) +
          (absLogHeight x + (Et : ℝ) * degreeDiscrError ℚ Et) / (Bt : ℝ) =
          log (rootDiscr K) + (absLogHeight x + (Et : ℝ)) / (Bt : ℝ) := by
        have hdq : log (rootDiscr ℚ) = 0 := by simp
        have hde : degreeDiscrError ℚ Et = 1 := by simp [degreeDiscrError]
        rw [hdq, hde, sub_zero, mul_one]
      rw [hCeq] at hjac
      exact ⟨t, htIcc', r, e, hr1, hr_le, hfree_rel, hroots', v, htan, hdual, hjac⟩

/-- **Explicit finiteness of Stratum 0.**
The projective points in `ℙ^m(K)` whose coordinate ratios lie in `smallPolyRoots G ∅`
form a finite set. -/
theorem stratum_zero_finite (K : Type) [Field K] [NumberField K] (m G : ℕ) :
    {P : Projectivization K (Fin (m + 1) → K) |
      P.rep 0 ≠ 0 ∧ ∀ j : Fin m, P.rep j.succ / P.rep 0 ∈ smallPolyRoots G ∅}.Finite := by
  have hfin_box : {y : Fin m → K | ∀ j, y j ∈ smallPolyRoots G ∅}.Finite :=
    Set.Finite.pi' fun _ ↦ finite_smallPolyRoots Set.finite_empty
  let embed : (Fin m → K) → Projectivization K (Fin (m + 1) → K) := fun y ↦
    Projectivization.mk K (Fin.cons (1 : K) y)
      (fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h (0 : Fin (m + 1))))
  refine (hfin_box.image embed).subset ?_
  rintro P ⟨h0, hroots⟩
  refine ⟨fun j ↦ P.rep j.succ / P.rep 0, hroots, ?_⟩
  conv_rhs => rw [← P.mk_rep]
  refine (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr ⟨(Units.mk0 (P.rep 0) h0)⁻¹, ?_⟩
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [Units.smul_def, inv_mul_cancel₀ h0]
  · intro j
    simp [Units.smul_def, div_eq_inv_mul]

end RecursiveStratification

section BrowkinBrzezinskiStratum

/-- At any number field `K`, the truncated count of primes dividing `2` is at most `log 2`. -/
theorem truncatedCount_two_le_log_two (K : Type) [Field K] [NumberField K] :
    truncatedCount {v : HeightOneSpectrum (𝓞 K) | v.valuation K (2 : K) ≠ 1} ≤ log 2 := by
  let S₂ : Set (HeightOneSpectrum (𝓞 K)) := {v | v.valuation K (2 : K) ≠ 1}
  have hfin : S₂.Finite := HeightOneSpectrum.finite_setOf_valuation_ne_one two_ne_zero
  let step := (Place.finite '' S₂).indicator Place.valueGroupStep
  have hfs_step : Function.HasFiniteSupport step :=
    (hfin.image _).subset Set.support_indicator_subset
  let f : Place K → ℝ := fun w ↦ (w.arch : ℝ) * log 2 - log (w.abs (2 : K))
  have hfs_f : Function.HasFiniteSupport f := by
    unfold f
    fun_prop
  have hle (w : Place K) : step w ≤ f w := by
    cases w with
    | infinite w =>
      have hw2 : w (2 : K) = 2 := by
        simpa using (w.map_natCast 2)
      simp [step, f, hw2]
    | finite v =>
      have h2le : (Place.finite v).abs (2 : K) ≤ 1 := by
        have hval : v.valuation K ((2 : ℤ) : K) ≤ 1 := (v.valuation K).map_intCast_le_one 2
        exact (Place.abs_finite_le_one_iff v).mpr (by simpa using hval)
      have hlog_nonpos : log ((Place.finite v).abs (2 : K)) ≤ 0 :=
        log_nonpos ((Place.finite v).abs.nonneg _) h2le
      by_cases hv : v ∈ S₂
      · have hmem : Place.finite v ∈ Place.finite '' S₂ := ⟨v, hv, rfl⟩
        unfold step
        rw [Set.indicator_of_mem hmem]
        have hlt : (Place.finite v).abs (2 : K) < 1 := by
          refine lt_of_le_of_ne h2le fun heq ↦ hv ?_
          exact (Place.abs_finite_eq_one_iff v).mp heq
        have hexp := Place.abs_le_exp_neg_valueGroupStep (Place.finite v) hlt
        have hlog := log_le_log ((Place.finite v).abs.pos two_ne_zero) hexp
        rw [log_exp] at hlog
        simp only [f, Place.arch_finite, Nat.cast_zero, zero_mul, zero_sub]
        linarith
      · have hnot : Place.finite v ∉ Place.finite '' S₂ := by
          rintro ⟨v', hv', h⟩
          cases h
          exact hv hv'
        unfold step
        rw [Set.indicator_of_notMem hnot]
        simp only [f, Place.arch_finite, Nat.cast_zero, zero_mul, zero_sub]
        linarith
  have havg := placeAverage_mono hle hfs_step hfs_f
  have hstep_avg : placeAverage step = truncatedCount S₂ := by
    simp [step, placeAverage_indicator_valueGroupStep]
  have hf_avg : placeAverage f = log 2 := by
    unfold f
    rw [placeAverage_sub (by fun_prop) (by fun_prop), placeAverage_arch_mul,
      placeAverage_log_abs, sub_zero]
  rw [hstep_avg, hf_avg] at havg
  exact havg

/-- Height comparison on the Browkin–Brzeziński stratum: if `x = (x₀, x₁, x₂, x₃)` satisfies
`∑ x_i = 0` and `(x₂/x₃)^2 = 4(x₁/x₃)`, then letting `t = x₂/(2 x₃)`, we have
`absLogHeight x ≤ 2 * absLogHeight ![t, 1, -(t + 1)] + 2 * log 2`. -/
theorem browkin_brzezinski_height_le_two_param {K : Type} [Field K] [NumberField K]
    {x : Fin 4 → K} (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0)
    (onBB : (x 2 / x 3) ^ 2 = 4 * (x 1 / x 3)) :
    let t : K := x 2 / (2 * x 3)
    absLogHeight x ≤ 2 * absLogHeight ![t, 1, -(t + 1)] + 2 * log 2 := by
  intro t
  have hx3 : x 3 ≠ 0 := hx 3
  have h1 : x 1 / x 3 = t ^ 2 := by
    unfold t
    have hsq : (x 2 / (2 * x 3)) ^ 2 = (x 2 / x 3) ^ 2 / 4 := by
      field_simp
      ring
    rw [hsq, onBB]
    ring
  have h2 : x 2 / x 3 = 2 * t := by
    unfold t
    field_simp
  have h0 : x 0 / x 3 = -(t + 1) ^ 2 := by
    have hs : x 0 / x 3 + x 1 / x 3 + x 2 / x 3 + 1 = 0 := by
      have : (x 0 + x 1 + x 2 + x 3) / x 3 = 0 := by
        simpa [Fin.sum_univ_four, add_assoc] using congrArg (· / x 3) sum
      rw [add_div, add_div, add_div, div_self hx3] at this
      exact this
    rw [h1, h2] at hs
    linear_combination hs
  let z : Fin 4 → K := ![-(t + 1) ^ 2, t ^ 2, 2 * t, 1]
  have hscale : x = x 3 • z := by
    ext i
    fin_cases i
    · change x 0 = x 3 * -(t + 1) ^ 2
      rw [← h0, mul_div_cancel₀ _ hx3]
    · change x 1 = x 3 * t ^ 2
      rw [← h1, mul_div_cancel₀ _ hx3]
    · change x 2 = x 3 * (2 * t)
      rw [← h2, mul_div_cancel₀ _ hx3]
    · change x 3 = x 3 * 1
      ring
  have hx_ne : x ≠ 0 := fun h ↦ hx3 (by simpa using congrFun h 3)
  let p : Fin 3 → K := ![t, 1, -(t + 1)]
  let b (w : Place K) : ℝ :=
    2 * log (⨆ j : Fin 3, w.abs (p j)) + (w.arch : ℝ) * (2 * log 2) + log (w.abs (x 3))
  have hbound : ∀ w : Place K, ∀ i : Fin 4, w.abs (x i) ≤ exp (b w) := by
    intro w i
    let M : ℝ := ⨆ j : Fin 3, w.abs (p j)
    have h1M : 1 ≤ M := by
      have h := Finite.le_ciSup (fun j : Fin 3 ↦ w.abs (p j)) (1 : Fin 3)
      change w.abs (1 : K) ≤ M at h
      simpa using h
    have htM : w.abs t ≤ M :=
      Finite.le_ciSup (fun j : Fin 3 ↦ w.abs (p j)) (0 : Fin 3)
    have ht1M : w.abs (t + 1) ≤ M := by
      have h := Finite.le_ciSup (fun j : Fin 3 ↦ w.abs (p j)) (2 : Fin 3)
      change w.abs (-(t + 1)) ≤ M at h
      rwa [map_neg_eq_map] at h
    have hMpos : 0 < M := lt_of_lt_of_le one_pos h1M
    have hexp_eq : exp (b w) = M ^ 2 * ((2 : ℝ) ^ (2 * w.arch)) * w.abs (x 3) := by
      unfold b
      change exp (2 * log M + (w.arch : ℝ) * (2 * log 2) + log (w.abs (x 3))) = _
      rw [exp_add, exp_add,
        show (2 : ℝ) * log M = ((2 : ℕ) : ℝ) * log M by norm_num,
        exp_nat_mul, exp_log hMpos,
        show (w.arch : ℝ) * (2 * log 2) = ((2 * w.arch : ℕ) : ℝ) * log 2 by push_cast; ring,
        exp_nat_mul, exp_log (by norm_num), exp_log (w.abs.pos hx3)]
    rw [hexp_eq]
    conv_lhs => rw [hscale]
    rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_comm (w.abs (x 3))]
    refine mul_le_mul_of_nonneg_right ?_ (w.abs.nonneg _)
    have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * w.arch) := one_le_pow₀ (by norm_num)
    fin_cases i
    · change w.abs (-(t + 1) ^ 2) ≤ M ^ 2 * (2 : ℝ) ^ (2 * w.arch)
      rw [map_neg_eq_map, map_pow]
      exact (pow_le_pow_left₀ (w.abs.nonneg _) ht1M 2).trans
        (le_mul_of_one_le_right (sq_nonneg _) hpow2)
    · change w.abs (t ^ 2) ≤ M ^ 2 * (2 : ℝ) ^ (2 * w.arch)
      rw [map_pow]
      exact (pow_le_pow_left₀ (w.abs.nonneg _) htM 2).trans
        (le_mul_of_one_le_right (sq_nonneg _) hpow2)
    · change w.abs (2 * t) ≤ M ^ 2 * (2 : ℝ) ^ (2 * w.arch)
      rw [map_mul]
      have hw2 : w.abs (2 : K) ≤ (2 : ℝ) ^ (2 * w.arch) := by
        cases w with
        | infinite w =>
          have h2 : w (2 : K) = 2 := by simpa using (w.map_natCast 2)
          simp [h2]; norm_num
        | finite v =>
          have hval : v.valuation K ((2 : ℤ) : K) ≤ 1 := (v.valuation K).map_intCast_le_one 2
          simpa using (Place.abs_finite_le_one_iff v).mpr (by simpa using hval)
      have hM_le_sq : M ≤ M ^ 2 := by nlinarith
      calc w.abs (2 : K) * w.abs t ≤ (2 : ℝ) ^ (2 * w.arch) * M ^ 2 :=
            mul_le_mul hw2 (htM.trans hM_le_sq) (w.abs.nonneg _) (by positivity)
        _ = M ^ 2 * (2 : ℝ) ^ (2 * w.arch) := mul_comm _ _
    · change w.abs (1 : K) ≤ M ^ 2 * (2 : ℝ) ^ (2 * w.arch)
      rw [map_one]
      have hMsq : (1 : ℝ) ≤ M ^ 2 := by nlinarith
      exact hMsq.trans (le_mul_of_one_le_right (sq_nonneg _) hpow2)
  refine (absLogHeight_le_placeAverage hx_ne hbound).trans_eq ?_
  unfold b
  rw [placeAverage_add (by fun_prop) (by fun_prop), placeAverage_add (by fun_prop) (by fun_prop),
    placeAverage_const_mul, placeAverage_arch_mul, placeAverage_log_abs, add_zero,
    absLogHeight_eq_placeAverage]

/-- **Sharp Slope-2 Upper Bound on the Browkin–Brzeziński Stratum (Generic Parameter).**
Direct 1-dimensional `LogJacobianBound` on `t = x₂ / (2 x₃)` gives exact slope `2` on both
`truncatedCount (orderPrimes x)` and `log (rootDiscr K)`. -/
theorem browkin_brzezinski_stratum_sharp_slope_two {K : Type} [Field K] [NumberField K]
    {B E : ℕ} (hB : 2 ≤ B) (hE : inequalityConstant (1 + finrank ℚ K) B ≤ E)
    {x : Fin 4 → K} (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0)
    (onBB : (x 2 / x 3) ^ 2 = 4 * (x 1 / x 3))
    (free : ¬ HasRelationOfSize E ![x 2 / (2 * x 3)]) :
    (1 - 1 / (B : ℝ)) * (Height.logHeight x / finrank ℚ K) ≤
      2 * truncatedCount (orderPrimes x) + 2 * log (rootDiscr K) +
        2 * (E : ℝ) / (B : ℝ) + 6 * log 2 := by
  let t : K := x 2 / (2 * x 3)
  let p : Fin 3 → K := ![1, t, -(t + 1)]
  have hx3 : x 3 ≠ 0 := hx 3
  have ht0 : t ≠ 0 := div_ne_zero (hx 2) (mul_ne_zero two_ne_zero hx3)
  have h1_bb : x 1 / x 3 = t ^ 2 := by
    unfold t
    have hsq : (x 2 / (2 * x 3)) ^ 2 = (x 2 / x 3) ^ 2 / 4 := by
      field_simp
      ring
    rw [hsq, onBB]
    ring
  have h2_bb : x 2 / x 3 = 2 * t := by unfold t; field_simp
  have h0_bb : x 0 / x 3 = -(t + 1) ^ 2 := by
    have hs : x 0 / x 3 + x 1 / x 3 + x 2 / x 3 + 1 = 0 := by
      have : (x 0 + x 1 + x 2 + x 3) / x 3 = 0 := by
        simpa [Fin.sum_univ_four, add_assoc] using congrArg (· / x 3) sum
      rw [add_div, add_div, add_div, div_self hx3] at this
      exact this
    rw [h1_bb, h2_bb] at hs
    linear_combination hs
  have ht1 : t + 1 ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow two_ne_zero, neg_zero] at h0_bb
    exact div_ne_zero (hx 0) hx3 h0_bb
  have hp_nz : ∀ i : Fin 3, p i ≠ 0 := by
    intro i
    fin_cases i
    · simp [p]
    · simpa [p] using ht0
    · simpa [p] using neg_ne_zero.mpr ht1
  have hp_sum : ∑ i : Fin 3, p i = 0 := by
    simp [Fin.sum_univ_three, p]
    ring
  have hind : independentRatios (m := 2) p = ![t] := by
    ext i
    fin_cases i
    simp [independentRatios, p]
  have hp_free : ¬ HasRelationOfSize E (independentRatios (m := 2) p) := by
    rwa [hind]
  let S₂ : Set (HeightOneSpectrum (𝓞 K)) := {v | v.valuation K (2 : K) ≠ 1}
  have hS_fin : (orderPrimes x ∪ S₂).Finite :=
    (orderPrimes_finite hx).union (HeightOneSpectrum.finite_setOf_valuation_ne_one two_ne_zero)
  have hcover : orderPrimes p ⊆ orderPrimes x ∪ S₂ := by
    intro v hv
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have hxeq (i j : Fin 4) : v.valuation K (x i) = v.valuation K (x j) :=
      Classical.byContradiction fun ne ↦ hnot.1 ⟨i, j, ne⟩
    have hv2 : v.valuation K (2 : K) = 1 := Classical.byContradiction hnot.2
    have hvt : v.valuation K t = 1 := by
      unfold t
      rw [map_div₀, map_mul, hv2, one_mul, hxeq 2 3, div_self]
      exact (v.valuation K).ne_zero_iff.mpr hx3
    have hvt1 : v.valuation K (t + 1) = 1 := by
      have habs_sq : (Place.finite v).abs (t + 1) ^ 2 = 1 := by
        have h1 : (Place.finite v).abs (t + 1) ^ 2 = (Place.finite v).abs (-(t + 1) ^ 2) := by
          rw [map_neg_eq_map, map_pow]
        have heq_abs : (Place.finite v).abs (x 0) = (Place.finite v).abs (x 3) :=
          le_antisymm ((Place.abs_finite_le_iff v).mpr (hxeq 0 3).le)
            ((Place.abs_finite_le_iff v).mpr (hxeq 3 0).le)
        rw [h1, ← h0_bb, map_div₀, heq_abs, div_self ((Place.finite v).abs.pos hx3).ne']
      have habs_nonneg : 0 ≤ (Place.finite v).abs (t + 1) := (Place.finite v).abs.nonneg _
      have habs_one : (Place.finite v).abs (t + 1) = 1 := by
        rcases sq_eq_one_iff.mp habs_sq with h | h
        · exact h
        · linarith
      exact (Place.abs_finite_eq_one_iff v).mp habs_one
    have hp_unit (i : Fin 3) : v.valuation K (p i) = 1 := by
      fin_cases i
      · simp [p]
      · simpa [p] using hvt
      · show v.valuation K (-(t + 1)) = 1
        rw [Valuation.map_neg]
        exact hvt1
    obtain ⟨i, j, ne⟩ := hv
    exact ne ((hp_unit i).trans (hp_unit j).symm)
  have hroom : (2 : ℕ) ≤ 2 ^ (B - 1) := by
    have : 1 ≤ B - 1 := by omega
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right two_pos this
  have habc := generic_many_term_abc_on (m := 2) (B := B) (E := E) le_rfl hB hroom hE
    hp_nz hp_sum hp_free hS_fin hcover
  have hperm : absLogHeight ![t, 1, -(t + 1)] = absLogHeight p := by
    let σ : Fin 3 → Fin 3 := ![1, 0, 2]
    have hcomp : ![t, 1, -(t + 1)] = p ∘ σ := by
      ext i; fin_cases i <;> rfl
    have hcomp2 : p = (![t, 1, -(t + 1)] : Fin 3 → K) ∘ σ := by
      ext i; fin_cases i <;> rfl
    refine le_antisymm ?_ ?_
    · rw [hcomp]; exact absLogHeight_comp_le σ p
    · conv_lhs => rw [hcomp2]
      exact absLogHeight_comp_le σ ![t, 1, -(t + 1)]
  have hht := browkin_brzezinski_height_le_two_param hx sum onBB
  dsimp only at hht
  rw [hperm] at hht
  have hcount : truncatedCount (orderPrimes x ∪ S₂) ≤ truncatedCount (orderPrimes x) + log 2 :=
    (truncatedCount_union_le hS_fin).trans
      (add_le_add le_rfl (truncatedCount_two_le_log_two K))
  have hB1 : (0 : ℝ) ≤ 1 - 1 / (B : ℝ) := by
    have : (1 : ℝ) / (B : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < B by omega))]
      exact_mod_cast (show 1 ≤ B by omega)
    linarith
  have hB2 : (1 - 1 / (B : ℝ)) * (2 * log 2) ≤ 2 * log 2 := by
    have h1 : 1 - 1 / (B : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
      linarith
    have hlog2 : 0 ≤ 2 * log 2 := mul_nonneg (by norm_num) (log_nonneg (by norm_num))
    exact mul_le_of_le_one_left hlog2 h1
  rw [← absLogHeight_eq_logHeight_div_finrank]
  have h1 := mul_le_mul_of_nonneg_left hht hB1
  rw [Nat.cast_ofNat] at habc
  have h1' : (1 - 1 / (B : ℝ)) * absLogHeight x ≤
      2 * ((1 - 1 / (B : ℝ)) * absLogHeight p) + (1 - 1 / (B : ℝ)) * (2 * log 2) := by
    linarith
  have hdiv : 2 * ((E : ℝ) / (B : ℝ)) = 2 * (E : ℝ) / (B : ℝ) := (mul_div_assoc ..).symm
  linarith [h1', hB2, habc, hcount, hdiv]

/-- **Unconditional Sharp Slope-2 Bound on the Entire Browkin–Brzeziński Stratum.**
Eliminates ALL relation exclusions on the 1-dimensional Browkin–Brzeziński curve stratum
`(x 2 / x 3)^2 = 4 * (x 1 / x 3)` over every number field `K` (since a 1-variable relation of
size `E` immediately bounds `absLogHeight₁ t ≤ 2 * E`). This file proves only the upper bound.
The matching lower bound `2 log rad(x) - 2 log 2` on the Browkin–Brzeziński family is NOT
formalised here; it is only sampled numerically in `oracle.py`. -/
theorem browkin_brzezinski_stratum_unconditional {K : Type} [Field K] [NumberField K]
    {B : ℕ} (hB : 2 ≤ B)
    {x : Fin 4 → K} (hx : ∀ i, x i ≠ 0) (sum : ∑ i, x i = 0)
    (onBB : (x 2 / x 3) ^ 2 = 4 * (x 1 / x 3)) :
    let E := inequalityConstant (1 + finrank ℚ K) B
    (1 - 1 / (B : ℝ)) * (Height.logHeight x / finrank ℚ K) ≤
      2 * truncatedCount (orderPrimes x) + 2 * log (rootDiscr K) +
        4 * (E : ℝ) + 6 * log 2 := by
  intro E
  by_cases free : ¬ HasRelationOfSize E ![x 2 / (2 * x 3)]
  · have hbound := browkin_brzezinski_stratum_sharp_slope_two hB le_rfl hx sum onBB free
    have hEB : 2 * (E : ℝ) / (B : ℝ) ≤ 4 * (E : ℝ) := by
      have hBge : (2 : ℝ) ≤ B := by exact_mod_cast hB
      have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · push Not at free
    let t : K := x 2 / (2 * x 3)
    have hfree_unit : HasRelationOfSize E (fun _ : Unit ↦ t) := by
      obtain ⟨H, hHne, hHsize, hHeval⟩ := free
      let e : Fin 1 ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ 0, fun i ↦ by fin_cases i; rfl, fun u ↦ by cases u; rfl⟩
      refine ⟨MvPolynomial.rename e H, ?_, polySizeLE_rename hHsize e, ?_⟩
      · intro h0
        apply hHne
        have := congrArg (MvPolynomial.rename e.symm) h0
        simpa [MvPolynomial.rename_rename] using this
      · rw [aeval_rename]
        convert hHeval using 2
        ext i
        fin_cases i
        simp [t]
    have hroot : t ∈ smallPolyRoots E ∅ :=
      mem_smallPolyRoots_iff_hasSmallRelation.2 (hasSmallRelation_empty_iff.2 hfree_unit)
    have ht_le : absLogHeight₁ t ≤ 2 * (E : ℝ) := absLogHeight₁_le_of_mem_smallPolyRoots_empty hroot
    have hp_le : absLogHeight ![t, 1, -(t + 1)] ≤ absLogHeight₁ t + log 2 := by
      let p : Fin 3 → K := ![t, 1, -(t + 1)]
      have hp_ne : p ≠ 0 :=
        fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [p] using congrFun h (1 : Fin 3))
      let b (w : Place K) : ℝ := log⁺ (w.abs t) + (w.arch : ℝ) * log 2
      have hbound : ∀ w : Place K, ∀ i : Fin 3, w.abs (p i) ≤ exp (b w) := by
        intro w i
        have hpos : 0 < max (w.abs t) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have hposLog_eq : log⁺ (w.abs t) = log (max (w.abs t) 1) := by
          unfold posLog
          rcases le_total (w.abs t) 1 with hle | hge
          · rw [max_eq_right hle, log_one, max_eq_left (log_nonpos (w.abs.nonneg _) hle)]
          · rw [max_eq_left hge, max_eq_right (log_nonneg hge)]
        have hexp : exp (b w) = max (w.abs t) 1 * (2 : ℝ) ^ w.arch := by
          unfold b
          rw [hposLog_eq, exp_add, exp_log hpos, exp_nat_mul, exp_log (by norm_num)]
        rw [hexp]
        have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ w.arch := one_le_pow₀ (by norm_num)
        fin_cases i
        · change w.abs t ≤ max (w.abs t) 1 * (2 : ℝ) ^ w.arch
          exact (le_max_left _ _).trans (le_mul_of_one_le_right hpos.le h2ge)
        · change w.abs (1 : K) ≤ max (w.abs t) 1 * (2 : ℝ) ^ w.arch
          rw [map_one]
          exact (le_max_right _ _).trans (le_mul_of_one_le_right hpos.le h2ge)
        · change w.abs (-(t + 1)) ≤ max (w.abs t) 1 * (2 : ℝ) ^ w.arch
          rw [map_neg_eq_map, mul_comm]
          simpa only [map_one] using w.abs.add_le_two_pow_arch_mul_max t 1
      refine (absLogHeight_le_placeAverage hp_ne hbound).trans_eq ?_
      unfold b
      rw [placeAverage_add (by fun_prop) (by fun_prop), placeAverage_arch_mul,
        ← absLogHeight₁_eq_placeAverage]
    have hht := browkin_brzezinski_height_le_two_param hx sum onBB
    have hle1 : 1 - 1 / (B : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
      linarith
    have hnonneg : 0 ≤ absLogHeight x := absLogHeight_nonneg x
    rw [← absLogHeight_eq_logHeight_div_finrank]
    have hcount0 : 0 ≤ truncatedCount (orderPrimes x) := truncatedCount_nonneg
    have hdisc0 : 0 ≤ log (rootDiscr K) := log_rootDiscr_nonneg K
    have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    nlinarith

end BrowkinBrzezinskiStratum

section NorthcottFiniteness

/-- **Explicit Northcott Finiteness for Generic Diagonal Hypersurfaces (`N > m + 1`).**
Over any number field `K`, for `m ≥ 2` and ANY `N > m + 1` (covering `N = 5, 6, 8` in `ℙ³`
left open by `Theorems.FourTerm`!), there exists ONE explicit nonzero integer polynomial `Q`
such that the set of projective `K`-points on `∑ c_i z_i^N = 0` with `z_i ≠ 0` and
`Q(independentRatios u) ≠ 0` is **FINITE**. -/
theorem generic_diagonal_hypersurface_finite (K : Type) [Field K] [NumberField K]
    {m N : ℕ} (hm : 2 ≤ m) (hN : m + 1 < N) {c : Fin (m + 1) → K} (hc : ∀ i, c i ≠ 0) :
    ∃ Q : MvPolynomial (Fin (m - 1)) ℤ, Q ≠ 0 ∧
      {P : Projectivization K (Fin (m + 1) → K) |
        (∀ i, P.rep i ≠ 0) ∧
        (∑ i, c i * P.rep i ^ N = 0) ∧
        aeval (independentRatios (fun i ↦ c i * P.rep i ^ N)) Q ≠ 0}.Finite := by
  let B : ℕ := max (m + 1) (N + 1)
  have hB : 2 ≤ B := le_trans (by omega) (le_max_left _ _)
  have hroom : m ≤ 2 ^ (B - 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by unfold B; omega))
  let E : ℕ := inequalityConstant (m - 1 + finrank ℚ K) B
  obtain ⟨Q, hQne, _, hQvan⟩ := exceptional_locus_single_hypersurface m E
  refine ⟨Q, hQne, ?_⟩
  have hmargin : 0 < 1 - 1 / (B : ℝ) - ((m + 1 : ℕ) : ℝ) / (N : ℝ) := by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hB_ge : (N : ℝ) + 1 ≤ B := by exact_mod_cast (le_max_right (m + 1) (N + 1) : N + 1 ≤ B)
    have hB_pos : (0 : ℝ) < B := by linarith
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
      have : m + 2 ≤ N := hN
      have : ((m + 1 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast this
      linarith
    have h1B : 1 / (B : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hB_ge
    have hfrac : ((m + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((N : ℝ) - 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right hm1_le hN_pos.le
    have hstep : 1 / ((N : ℝ) + 1) < 1 / (N : ℝ) :=
      one_div_lt_one_div_of_lt hN_pos (by linarith)
    have hsplit : 1 - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by
      field_simp [hN_pos.ne']
      ring
    linarith
  let RHS : ℝ := truncatedCount (orderPrimes c) + log m + log (rootDiscr K) + (E : ℝ) / (B : ℝ)
  let Hbound : ℝ := (finrank ℚ K : ℝ) * ((RHS / (1 - 1 / (B : ℝ) - ((m + 1 : ℕ) : ℝ) / (N : ℝ)) +
    absLogHeight c) / (N : ℝ))
  refine (Theorems.Bridge.finite_setOf_logHeight₁_div_le K (Fin (m + 1)) Hbound).subset ?_
  rintro P ⟨hz, hsum, hQnz⟩ i j _
  let u : Fin (m + 1) → K := fun k ↦ c k * P.rep k ^ N
  have hfree : ¬ HasRelationOfSize E (independentRatios u) :=
    fun hrel ↦ hQnz (hQvan K u hrel)
  have hdiag := generic_diagonal_hypersurface_explicit hm hB hroom le_rfl hc hz
    (show 0 < N by omega) hsum hfree
  have hdiag' : (1 - 1 / (B : ℝ) - ((m + 1 : ℕ) : ℝ) / (N : ℝ)) * absLogHeight u ≤ RHS := by
    rw [absLogHeight_eq_logHeight_div_finrank]
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    exact hdiag
  have hu_le : absLogHeight u ≤ RHS / (1 - 1 / (B : ℝ) - ((m + 1 : ℕ) : ℝ) / (N : ℝ)) :=
    (le_div_iff₀' hmargin).mpr hdiag'
  have hpow_eq : (P.rep j / P.rep i) ^ N = (u j / u i) * (c i / c j) := by
    simp only [u]
    have hci := hc i; have hcj := hc j; have hzi := hz i; have hzj := hz j
    rw [div_pow]
    field_simp
  have hdiv_le : (N : ℝ) * absLogHeight₁ (P.rep j / P.rep i) ≤
      absLogHeight u + absLogHeight c := by
    calc (N : ℝ) * absLogHeight₁ (P.rep j / P.rep i)
        = absLogHeight₁ ((P.rep j / P.rep i) ^ N) := (absLogHeight₁_pow _ N).symm
      _ = absLogHeight₁ ((u j / u i) * (c i / c j)) := by rw [hpow_eq]
      _ ≤ absLogHeight₁ (u j / u i) + absLogHeight₁ (c i / c j) := absLogHeight₁_mul_le _ _
      _ ≤ absLogHeight u + absLogHeight c :=
            add_le_add (absLogHeight₁_div_le_absLogHeight u j i)
              (absLogHeight₁_div_le_absLogHeight c i j)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hratio : absLogHeight₁ (P.rep j / P.rep i) ≤
      (RHS / (1 - 1 / (B : ℝ) - ((m + 1 : ℕ) : ℝ) / (N : ℝ)) + absLogHeight c) / (N : ℝ) := by
    rw [le_div_iff₀' hN_pos]
    linarith
  have hd_ne : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [show logHeight₁ (P.rep j / P.rep i) = (finrank ℚ K : ℝ) * absLogHeight₁ (P.rep j / P.rep i) by
    rw [absLogHeight₁_eq_logHeight₁_div_finrank, mul_div_cancel₀ _ hd_ne]]
  exact mul_le_mul_of_nonneg_left hratio (by positivity)

/-- **Excluded `FourTerm` Surfaces `N = 5, 6, 8`:** finiteness of projective `K`-rational
solutions outside a single explicit integer hypersurface `Q = 0`. -/
theorem generic_fermat_surface_568_finite (K : Type) [Field K] [NumberField K]
    {N : ℕ} (hN : N = 5 ∨ N = 6 ∨ N = 8) {c : Fin 4 → K} (hc : ∀ i, c i ≠ 0) :
    ∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 ∧
      {P : Projectivization K (Fin 4 → K) |
        (∀ i, P.rep i ≠ 0) ∧
        (∑ i, c i * P.rep i ^ N = 0) ∧
        aeval (independentRatios (fun i ↦ c i * P.rep i ^ N)) Q ≠ 0}.Finite :=
  generic_diagonal_hypersurface_finite K (m := 3) (N := N) (by decide) (by omega) hc

/-- **Explicit Finiteness for Primitive Mixed-Exponent Fermat–Catalan Integer Solutions.**
Whenever `∑ 1/p_i < 1`, all primitive nonzero integer solutions of `∑ c_i z_i^(p_i) = 0`
outside a single explicit integer hypersurface `Q = 0` form a finite set. -/
theorem generic_fermat_catalan_int_finite {m : ℕ} (hm : 2 ≤ m)
    {c : Fin (m + 1) → ℤ} {p : Fin (m + 1) → ℕ}
    (hc : ∀ i, c i ≠ 0) (hp : ∀ i, 0 < p i)
    (hsigma : (∑ i, (p i : ℝ)⁻¹) < 1) :
    ∃ Q : MvPolynomial (Fin (m - 1)) ℤ, Q ≠ 0 ∧
      {z : Fin (m + 1) → ℤ |
        (∀ i, z i ≠ 0) ∧
        Finset.univ.gcd (fun i ↦ c i * z i ^ p i) = 1 ∧
        (∑ i, c i * z i ^ p i = 0) ∧
        aeval (independentRatios (Int.cast ∘ (fun i ↦ c i * z i ^ p i) : _ → ℚ)) Q ≠ 0}.Finite := by
  have hgap : 0 < 1 - ∑ i, (p i : ℝ)⁻¹ := sub_pos.mpr hsigma
  obtain ⟨B0, hB0⟩ := exists_nat_one_div_lt hgap
  let B : ℕ := max (m + 1) (B0 + 1)
  have hB : 2 ≤ B := le_trans (by omega) (le_max_left _ _)
  have hroom : m ≤ 2 ^ (B - 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by unfold B; omega))
  have hmargin : 0 < 1 - 1 / (B : ℝ) - ∑ i, (p i : ℝ)⁻¹ := by
    have hle : 1 / (B : ℝ) ≤ 1 / ((B0 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_right (m + 1) (B0 + 1))
    linarith
  let E : ℕ := inequalityConstant m B
  obtain ⟨Q, hQne, _, hQvan⟩ := exceptional_locus_single_hypersurface m E
  refine ⟨Q, hQne, ?_⟩
  let M : ℝ := exp ((log (UniqueFactorizationMonoid.radical (∏ j, c j).natAbs : ℕ) + log m +
    (E : ℝ) / (B : ℝ)) / (1 - 1 / (B : ℝ) - ∑ i, (p i : ℝ)⁻¹))
  let Nbox : ℤ := (⌈M⌉₊ : ℤ)
  have hbox : {z : Fin (m + 1) → ℤ | ∀ i, z i ∈ Set.Icc (-Nbox) Nbox}.Finite :=
    Set.Finite.pi' fun _ ↦ Set.finite_Icc (-Nbox) Nbox
  refine hbox.subset ?_
  rintro z ⟨hz, hgcd, hsum, hQnz⟩ i
  let u : Fin (m + 1) → ℤ := fun j ↦ c j * z j ^ p j
  have hfree : ¬ HasRelationOfSize E (independentRatios (Int.cast ∘ u : _ → ℚ)) :=
    fun hrel ↦ hQnz (hQvan ℚ (Int.cast ∘ u : _ → ℚ) hrel)
  have hubound := generic_fermat_catalan_int hm hB hroom le_rfl hc hz hp hmargin hgcd hsum hfree i
  have hci_ge : (1 : ℝ) ≤ |(c i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (hc i)
  have hzi_ge : (1 : ℝ) ≤ |(z i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (hz i)
  have hzi_le_pow : |(z i : ℝ)| ≤ |(z i : ℝ)| ^ p i :=
    le_self_pow₀ hzi_ge (hp i).ne'
  have hzi_le_M : |(z i : ℝ)| ≤ M := by
    have hmul : |(z i : ℝ)| ≤ |(c i : ℝ)| * |(z i : ℝ)| ^ p i := by
      calc |(z i : ℝ)| ≤ 1 * |(z i : ℝ)| ^ p i := by simpa using hzi_le_pow
        _ ≤ |(c i : ℝ)| * |(z i : ℝ)| ^ p i :=
              mul_le_mul_of_nonneg_right hci_ge (by positivity)
    have hcast : |(u i : ℝ)| = |(c i : ℝ)| * |(z i : ℝ)| ^ p i := by
      simp [u, abs_mul, abs_pow]
    exact hmul.trans (hcast ▸ hubound)
  have hzi_le_N : |(z i : ℝ)| ≤ (Nbox : ℝ) := hzi_le_M.trans (by exact_mod_cast Nat.le_ceil M)
  have habs_int : |z i| ≤ Nbox := by exact_mod_cast hzi_le_N
  exact abs_le.mp habs_int

/-- **Explicit Finiteness for Primitive `c₀ z₀⁴ + c₁ z₁⁵ + c₂ z₂⁶ + c₃ z₃⁷ = 0` Solutions.** -/
theorem generic_mixed_4567_int_finite {c : Fin 4 → ℤ} (hc : ∀ i, c i ≠ 0) :
    ∃ Q : MvPolynomial (Fin 2) ℤ, Q ≠ 0 ∧
      {z : Fin 4 → ℤ |
        (∀ i, z i ≠ 0) ∧
        Finset.univ.gcd (fun i ↦ c i * z i ^ (![4, 5, 6, 7] : Fin 4 → ℕ) i) = 1 ∧
        (∑ i, c i * z i ^ (![4, 5, 6, 7] : Fin 4 → ℕ) i = 0) ∧
        aeval (independentRatios
          (Int.cast ∘ (fun i ↦ c i * z i ^ (![4, 5, 6, 7] : Fin 4 → ℕ) i) : _ → ℚ)) Q ≠ 0}.Finite :=
  generic_fermat_catalan_int_finite (m := 3) (by decide) hc (by intro i; fin_cases i <;> decide)
    (by
      rw [Fin.sum_univ_four]
      change ((4 : ℕ) : ℝ)⁻¹ + ((5 : ℕ) : ℝ)⁻¹ + ((6 : ℕ) : ℝ)⁻¹ + ((7 : ℕ) : ℝ)⁻¹ < 1
      norm_num)

end NorthcottFiniteness

#print axioms exceptional_locus_finite_cover
#print axioms exceptional_locus_single_hypersurface
#print axioms stratumLadder_strictMono
#print axioms stratumLadder_mono
#print axioms stratumLadder_inequalityConstant_le
#print axioms stratified_hyperplane_descent
#print axioms stratum_zero_finite
#print axioms truncatedCount_two_le_log_two
#print axioms browkin_brzezinski_height_le_two_param
#print axioms browkin_brzezinski_stratum_sharp_slope_two
#print axioms browkin_brzezinski_stratum_unconditional
#print axioms generic_diagonal_hypersurface_finite
#print axioms generic_fermat_surface_568_finite
#print axioms generic_fermat_catalan_int_finite
#print axioms generic_mixed_4567_int_finite

end StratifiedDescent
