import GenericManyTermAbc

/-!
# Generic diagonal equations

The local deficit of coordinate i averages to the projective height. At an
unequal-order prime one deficit pays for p i valuation steps. For equal
exponents one may divide all inputs by a largest input at that prime.
-/

open NumberField IsDedekindDomain Real Module Size Vojta UniqueFactorizationMonoid
namespace GenericAbc

variable {K : Type} [Field K] [NumberField K] {m B E N : ℕ}
  {u c z : Fin (m + 1) → K} {p : Fin (m + 1) → ℕ}
  {S : Set (HeightOneSpectrum (𝓞 K))}

/-- A prime where some ratio is a p-th power in absolute value and
strictly smaller than one costs at most one p-th of a coordinate deficit. -/
theorem weighted_order_count (hu : ∀ i, u i ≠ 0) (hp : ∀ i, 0 < p i)
    (finite : S.Finite)
    (gap : ∀ v ∈ orderPrimes u, v ∉ S → ∃ i j, ∃ t : K,
      (Place.finite v).abs t < 1 ∧
      (Place.finite v).abs (u i / u j) = (Place.finite v).abs t ^ p i) :
    truncatedCount (orderPrimes u) ≤ truncatedCount S +
      (∑ i, (p i : ℝ)⁻¹) * absLogHeight u := by
  let D (i) (w : Place K) := (p i : ℝ)⁻¹ * (log (⨆ j, w.abs (u j)) - log (w.abs (u i)))
  have fs (i) : Function.HasFiniteSupport (D i) := by unfold D; fun_prop
  have high (w : Place K) (i) : log (w.abs (u i)) ≤ log (⨆ j, w.abs (u j)) :=
    log_le_log (w.abs.pos (hu i)) (Finite.le_ciSup (fun j => w.abs (u j)) i)
  have pos (w) (i) : 0 ≤ D i w := mul_nonneg (by positivity) (sub_nonneg.mpr (high w i))
  let T := orderPrimes u \ S
  let step := (Place.finite '' T).indicator Place.valueGroupStep
  have ft : T.Finite := (orderPrimes_finite hu).sdiff
  have fst : Function.HasFiniteSupport step := (ft.image _).subset Set.support_indicator_subset
  have local_le (w : Place K) : step w ≤ ∑ i, D i w := by
    by_cases h : w ∈ Place.finite '' T
    · rw [show step w = w.valueGroupStep from Set.indicator_of_mem h _]
      obtain ⟨v, hv, rfl⟩ := h
      obtain ⟨i, j, t, ht, he⟩ := gap v hv.1 hv.2
      refine le_trans ?_ (Finset.single_le_sum (fun k _ => pos _ k) (Finset.mem_univ i))
      set w := Place.finite v
      have est : log (w.abs (u i / u j)) ≤ log (exp (-w.valueGroupStep) ^ p i) :=
        log_le_log (w.abs.pos (div_ne_zero (hu i) (hu j)))
          (he.trans_le (pow_le_pow_left₀ (w.abs.nonneg _) (w.abs_le_exp_neg_valueGroupStep ht) _))
      rw [map_div₀, log_div (w.abs.pos (hu i)).ne' (w.abs.pos (hu j)).ne', log_pow, log_exp] at est
      unfold D
      rw [le_inv_mul_iff₀ (by exact_mod_cast hp i : (0 : ℝ) < p i)]
      linarith only [est, high w j]
    · rw [show step w = 0 from Set.indicator_of_notMem h _]
      exact Finset.sum_nonneg fun i _ => pos w i
  have count : truncatedCount T ≤ (∑ i, (p i : ℝ)⁻¹) * absLogHeight u := by
    have avg := placeAverage_mono local_le fst
    have mean (i) : placeAverage (D i) = (p i : ℝ)⁻¹ * absLogHeight u := by
      unfold D
      rw [placeAverage_const_mul, placeAverage_sub, placeAverage_log_abs, sub_zero,
        absLogHeight_eq_placeAverage]
    have total : placeAverage step = truncatedCount T := by
      simp [step, placeAverage_indicator_valueGroupStep]
    rw [total, placeAverage_sum (f := D) (fun i _ => fs i)] at avg
    simpa only [mean, Finset.sum_mul] using avg
  have cover : orderPrimes u ⊆ S ∪ T := by unfold T; grind
  have mono {A B : Set (HeightOneSpectrum (𝓞 K))} (fb : B.Finite) (sub : A ⊆ B) :
      truncatedCount A ≤ truncatedCount B := by
    have le := Set.indicator_le_indicator_of_subset (Set.image_mono (f := Place.finite) sub)
      (show (0 : Place K → ℝ) ≤ Place.valueGroupStep from fun w => w.valueGroupStep_nonneg)
    simpa [placeAverage_indicator_valueGroupStep] using
      placeAverage_mono le (((fb.subset sub).image _).subset Set.support_indicator_subset)
        ((fb.image _).subset Set.support_indicator_subset)
  exact (mono (finite.union ft) cover).trans
    ((truncatedCount_union_le (finite.union ft)).trans (add_le_add_right count _))

/-- The abstract height deduction for local power ratios. -/
theorem generic_power_ratio_bound (hm : 2 ≤ m) (hB : 2 ≤ B) (room : m ≤ 2 ^ (B - 1))
    (hE : inequalityConstant (m - 1 + finrank ℚ K) B ≤ E)
    (hu : ∀ i, u i ≠ 0) (hp : ∀ i, 0 < p i) (sum : ∑ i, u i = 0)
    (free : ¬ HasRelationOfSize E (independentRatios u)) (finite : S.Finite)
    (gap : ∀ v ∈ orderPrimes u, v ∉ S → ∃ i j, ∃ t : K,
      (Place.finite v).abs t < 1 ∧
      (Place.finite v).abs (u i / u j) = (Place.finite v).abs t ^ p i) :
    (1 - 1 / (B : ℝ) - ∑ i, (p i : ℝ)⁻¹) * (Height.logHeight u / finrank ℚ K) ≤
      truncatedCount S + log m + log (rootDiscr K) + E / (B : ℝ) := by
  rw [← absLogHeight_eq_logHeight_div_finrank]
  have abc := generic_many_term_abc_on hm hB room hE hu sum free (orderPrimes_finite hu) le_rfl
  linear_combination abc + weighted_order_count hu hp finite gap

private theorem coeff_abs_eq {v : HeightOneSpectrum (𝓞 K)}
    (eq : ∀ i j, v.valuation K (c i) = v.valuation K (c j)) (i j) :
    (Place.finite v).abs (c i) = (Place.finite v).abs (c j) :=
  le_antisymm ((Place.abs_finite_le_iff v).mpr (eq i j).le)
    ((Place.abs_finite_le_iff v).mpr (eq j i).le)

/-- Mixed exponents require a local primitive representative away from S. -/
theorem generic_fermat_catalan_explicit (hm : 2 ≤ m) (hB : 2 ≤ B) (room : m ≤ 2 ^ (B - 1))
    (hE : inequalityConstant (m - 1 + finrank ℚ K) B ≤ E)
    (hc : ∀ i, c i ≠ 0) (hz : ∀ i, z i ≠ 0) (hp : ∀ i, 0 < p i)
    (finite : S.Finite) (coeff : ∀ v ∉ S, ∀ i j, v.valuation K (c i) = v.valuation K (c j))
    (integral : ∀ v ∉ S, ∀ i, v.valuation K (z i) ≤ 1)
    (primitive : ∀ v ∉ S, ∃ i, v.valuation K (z i) = 1) :
    let u := fun i => c i * z i ^ p i
    ∑ i, u i = 0 → ¬ HasRelationOfSize E (independentRatios u) →
    (1 - 1 / (B : ℝ) - ∑ i, (p i : ℝ)⁻¹) * (Height.logHeight u / finrank ℚ K) ≤
      truncatedCount S + log m + log (rootDiscr K) + E / (B : ℝ) := by
  intro u sum free
  have hu (i) : u i ≠ 0 := mul_ne_zero (hc _) (pow_ne_zero _ (hz _))
  refine generic_power_ratio_bound hm hB room hE hu hp sum free finite ?_
  intro v hv good
  obtain ⟨j, hj⟩ := primitive v good
  have ex : ∃ i, v.valuation K (z i) < 1 := by
    by_contra! all
    have eq (i) := (integral v good i).antisymm (all i)
    obtain ⟨a, b, ne⟩ := hv
    apply ne
    simp [u, map_mul, map_pow, eq, coeff v good a b]
  obtain ⟨i, hi⟩ := ex
  refine ⟨i, j, z i, (Place.abs_finite_lt_one_iff v).mpr hi, ?_⟩
  unfold u
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, (Place.abs_finite_eq_one_iff v).mpr hj,
    one_pow, mul_one, coeff_abs_eq (coeff v good) i j, mul_div_cancel_left₀ _
      ((Place.finite v).abs.pos (hc j)).ne']

/-- Equal powers allow local normalization by a largest input at each prime. -/
theorem generic_diagonal_hypersurface_explicit (hm : 2 ≤ m) (hB : 2 ≤ B)
    (room : m ≤ 2 ^ (B - 1)) (hE : inequalityConstant (m - 1 + finrank ℚ K) B ≤ E)
    (hc : ∀ i, c i ≠ 0) (hz : ∀ i, z i ≠ 0) (hN : 0 < N) :
    let u := fun i => c i * z i ^ N
    ∑ i, u i = 0 → ¬ HasRelationOfSize E (independentRatios u) →
    (1 - 1 / (B : ℝ) - (m + 1 : ℝ) / N) * (Height.logHeight u / finrank ℚ K) ≤
      truncatedCount (orderPrimes c) + log m + log (rootDiscr K) + E / (B : ℝ) := by
  intro u sum free
  have hu (i) : u i ≠ 0 := mul_ne_zero (hc _) (pow_ne_zero _ (hz _))
  have sigma : (m + 1 : ℝ) / N = ∑ _i : Fin (m + 1), (N : ℝ)⁻¹ := by simp [div_eq_mul_inv]
  rw [sigma]
  refine generic_power_ratio_bound hm hB room hE hu (p := fun _ => N) (fun _ => hN)
    sum free (orderPrimes_finite hc) ?_
  intro v hv good
  have eq (i j) : v.valuation K (c i) = v.valuation K (c j) :=
    Classical.byContradiction fun ne => good ⟨i,j,ne⟩
  have ex : ∃ i j, v.valuation K (z i) < v.valuation K (z j) := by
    by_contra! all
    obtain ⟨a,b,ne⟩ := hv
    apply ne
    simp only [u, map_mul, map_pow, eq a b, le_antisymm (all b a) (all a b)]
  obtain ⟨i,j,lt⟩ := ex
  let w := Place.finite v
  refine ⟨i, j, z i / z j, ?_, ?_⟩
  · rw [map_div₀, div_lt_one (w.abs.pos (hz j))]
    exact lt_of_not_ge fun le => lt.not_ge ((Place.abs_finite_le_iff v).mp le)
  · unfold u
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_div₀, div_pow, coeff_abs_eq eq i j,
      mul_div_mul_left _ _ (w.abs.pos (hc j)).ne']

theorem generic_fermat_surface_five {c z : Fin 4 → K}
    (hE : inequalityConstant (2 + finrank ℚ K) 6 ≤ E)
    (hc : ∀ i, c i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    let u := fun i => c i * z i ^ 5
    ∑ i, u i = 0 → ¬ HasRelationOfSize E (independentRatios u) →
    (1 / 30 : ℝ) * (Height.logHeight u / finrank ℚ K) ≤
      truncatedCount (orderPrimes c) + log 3 + log (rootDiscr K) + E / (6 : ℝ) := by
  intro u sum free
  have bound := generic_diagonal_hypersurface_explicit (m := 3) (B := 6) (N := 5)
    (by decide) (by decide) (by decide) hE hc hz (by decide) sum free
  norm_num at bound ⊢
  exact bound

theorem generic_fermat_surface_six {c z : Fin 4 → K}
    (hE : inequalityConstant (2 + finrank ℚ K) 4 ≤ E)
    (hc : ∀ i, c i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    let u := fun i => c i * z i ^ 6
    ∑ i, u i = 0 → ¬ HasRelationOfSize E (independentRatios u) →
    (1 / 12 : ℝ) * (Height.logHeight u / finrank ℚ K) ≤
      truncatedCount (orderPrimes c) + log 3 + log (rootDiscr K) + E / (4 : ℝ) := by
  intro u sum free
  have bound := generic_diagonal_hypersurface_explicit (m := 3) (B := 4) (N := 6)
    (by decide) (by decide) (by decide) hE hc hz (by decide) sum free
  norm_num at bound ⊢
  exact bound

theorem generic_fermat_surface_eight {c z : Fin 4 → K}
    (hE : inequalityConstant (2 + finrank ℚ K) 3 ≤ E)
    (hc : ∀ i, c i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    let u := fun i => c i * z i ^ 8
    ∑ i, u i = 0 → ¬ HasRelationOfSize E (independentRatios u) →
    (1 / 6 : ℝ) * (Height.logHeight u / finrank ℚ K) ≤
      truncatedCount (orderPrimes c) + log 3 + log (rootDiscr K) + E / (3 : ℝ) := by
  intro u sum free
  have bound := generic_diagonal_hypersurface_explicit (m := 3) (B := 3) (N := 8)
    (by decide) (by decide) (by decide) hE hc hz (by decide) sum free
  norm_num at bound ⊢
  exact bound

/-- Primitivity of the integer terms suffices for both the height comparison
and the local unit requirement. The error counts only coefficient primes. -/
theorem generic_fermat_catalan_int {c z : Fin (m+1) → ℤ}
    (hm : 2 ≤ m) (hB : 2 ≤ B) (room : m ≤ 2 ^ (B - 1))
    (hE : inequalityConstant m B ≤ E) (hc : ∀ i, c i ≠ 0) (hz : ∀ i, z i ≠ 0)
    (hp : ∀ i, 0 < p i) (margin : 0 < 1 - 1 / (B : ℝ) - ∑ i, (p i : ℝ)⁻¹) :
    let u := fun i => c i * z i ^ p i
    Finset.univ.gcd u = 1 → ∑ i, u i = 0 →
    ¬ HasRelationOfSize E (independentRatios (Int.cast ∘ u : _ → ℚ)) →
    ∀ i, |(u i : ℝ)| ≤ exp ((log (radical (∏ j, c j).natAbs : ℕ) + log m + E / (B : ℝ)) /
      (1 - 1 / (B : ℝ) - ∑ i, (p i : ℝ)⁻¹)) := by
  intro u gcd sum free i
  let C := (Int.cast ∘ c : _ → ℚ)
  let Z := (Int.cast ∘ z : _ → ℚ)
  have cn (j) : C j ≠ 0 := by simp [C, hc]
  have zn (j) : Z j ≠ 0 := by simp [Z, hz]
  have prim (v : HeightOneSpectrum (𝓞 ℚ)) : ∃ j, v.valuation ℚ (Z j) = 1 := by
    by_contra! none
    have dv : (v.p : ℤ) ∣ Finset.univ.gcd u := by
      apply Finset.dvd_gcd
      intro j _
      have dj : (v.p : ℤ) ∣ z j := by
        rw [Int.natCast_dvd]
        by_contra notdvd
        have unit := v.valuation_natCast_eq_one_iff.mpr notdvd
        apply none j
        obtain eq | eq := abs_choice (z j : ℚ) <;> simpa [Z, eq] using unit
      exact dvd_mul_of_dvd_right (dj.trans (dvd_pow_self _ (hp j).ne')) _
    rw [gcd, Int.natCast_dvd] at dv
    exact v.prime_p.not_dvd_one dv
  have cost : inequalityConstant (m - 1 + finrank ℚ ℚ) B ≤ E := by
    rw [finrank_self, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact hE
  have bound := generic_fermat_catalan_explicit hm hB room cost cn zn hp
    (orderPrimes_finite cn) (fun _ h j k => Classical.byContradiction fun ne => h ⟨j,k,ne⟩)
    (fun v _ j => (v.valuation ℚ).map_intCast_le_one (z j)) (fun v _ => prim v)
  have eq : (fun j => C j * Z j ^ p j) = (Int.cast ∘ u : _ → ℚ) := by
    ext j
    simp [C,Z,u]
  dsimp only at bound
  rw [eq] at bound
  specialize bound (by simpa using congr(($sum : ℚ))) free
  rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one gcd, finrank_self, Nat.cast_one, div_one,
    show log (rootDiscr ℚ) = 0 by simp, add_zero] at bound
  have nz : u i ≠ 0 := mul_ne_zero (hc _) (pow_ne_zero _ (hz _))
  rw [← log_le_iff_le_exp (by simp [nz]), le_div_iff₀ margin, mul_comm]
  have h : log |(u i : ℝ)| ≤ log (↑(⨆ j, |u j|) : ℝ) :=
    log_le_log (by simp [nz]) (mod_cast Finite.le_ciSup (fun j => |u j|) i)
  exact (mul_le_mul_of_nonneg_left h margin.le).trans
    (bound.trans (by gcongr; exact orderPrimes_int_le hc))

/-- The mixed equation with exponent vector (4,5,6,7). -/
theorem generic_mixed_4567_int {c z : Fin 4 → ℤ} (hE : inequalityConstant 3 5 ≤ E)
    (hc : ∀ i, c i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    let u := fun i => c i * z i ^ (![4,5,6,7] : Fin 4 → ℕ) i
    Finset.univ.gcd u = 1 → ∑ i, u i = 0 →
    ¬ HasRelationOfSize E (independentRatios (Int.cast ∘ u : _ → ℚ)) →
    ∀ i, |(u i : ℝ)| ≤ exp ((log (radical (∏ j, c j).natAbs : ℕ) + log 3 + E / (5 : ℝ)) /
      (17 / 420)) := by
  intro u gcd sum free i
  let q : Fin 4 → ℕ := ![4,5,6,7]
  have margin : 1 - 1 / ((5 : ℕ) : ℝ) - ∑ i, (q i : ℝ)⁻¹ = 17 / 420 := by
    norm_num [Fin.sum_univ_four, q]
  have bound := generic_fermat_catalan_int (p := q) (m := 3) (B := 5)
    (by decide) (by decide) (by decide) hE hc hz (by decide) (by rw [margin]; norm_num)
    gcd sum free i
  rw [margin] at bound
  simpa only [Nat.cast_ofNat] using bound

#print axioms weighted_order_count
#print axioms generic_power_ratio_bound
#print axioms generic_fermat_catalan_explicit
#print axioms generic_diagonal_hypersurface_explicit
#print axioms generic_fermat_surface_five
#print axioms generic_fermat_surface_six
#print axioms generic_fermat_surface_eight
#print axioms generic_fermat_catalan_int
#print axioms generic_mixed_4567_int
end GenericAbc
