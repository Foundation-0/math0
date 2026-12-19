import New.Vojta.Inequality.LogJacobianBound
import New.WittVanishing.Interpolant.Subrings
import Lib.Elimination.Arithmetic.Height
import Lib.Height.Combination
import Theorems.Bridge.Radical
import Mathlib.Data.Nat.Nth

/-!
# Spacing of triples of powerful numbers

The two gaps are independent. In the normalised coordinates x = n/a and y = b/a,
the three functions x, x+1 and x+y give three logarithmic minors. A common pole
allowance for the minors bounds the projective height of their reciprocals.
-/

open NumberField IsDedekindDomain Real Module Size Vojta Matrix

namespace Erdos364

noncomputable section

private def terms (x y : ℚ) : Fin 4 → ℚ := ![x, y, x+1, x+y]

private def recip (x y : ℚ) : Fin 3 → ℚ := ![1/x, 1/(x+1), 1/(x+y)]

/-- Recover x² as a quotient of linear forms in the three reciprocals. -/
private theorem recover {x y : ℚ} (hx : 0 < x) (hy : 1 < y) :
    2 * absLogHeight₁ x ≤ absLogHeight (recip x y) + 5 * absLogHeight₁ y + log 2 + log 3 := by
  let A : Matrix (Fin 2) (Fin 3) ℚ := !![y-1, -y, 1; 0, -y, y^2]
  have eq : (A *ᵥ recip x y) 1 / (A *ᵥ recip x y) 0 = x ^ 2 := by
    have hy0 : 0 < y := by linarith
    have h1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy.ne'
    simp [A, recip, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have hn : (y - 1) * x⁻¹ + (-(y * (x + 1)⁻¹) + (x + y)⁻¹) ≠ 0 := by
      field_simp
      exact div_ne_zero (by nlinarith) (by positivity)
    rw [div_eq_iff hn]
    field_simp
    ring
  have estimate := absLogHeight₁_div_le_absLogHeight (A *ᵥ recip x y) 1 0
  rw [eq, absLogHeight₁_pow] at estimate
  have hA : absLogHeight (fun p : Fin 2 × Fin 3 ↦ A p.1 p.2) ≤ 5 * absLogHeight₁ y + log 2 := by
    refine (absLogHeight_le_affineAbsLogHeight _).trans ((affineAbsLogHeight_le_sum _).trans ?_)
    simp [Fintype.sum_prod_type, A, Fin.sum_univ_succ, absLogHeight₁_pow]
    linarith [absLogHeight₁_sub_le y 1, show absLogHeight₁ (1 : ℚ) = 0 by simp]
  have est := estimate.trans (absLogHeight_mulVec_le A (recip x y))
  norm_num at est
  linarith

private theorem poles {κ : Type} [Fintype κ] [DecidableEq κ] {x y : ℚ} {C : ℝ}
    {v : κ → Fin 4 → ℚ} {S : Set (HeightOneSpectrum (𝓞 ℚ))} (fin : S.Finite)
    (units : ∀ p ∉ S, ∀ i, (Place.finite p).abs (terms x y i) = 1)
    (jac : LogJacobiansLE ℚ (terms x y) C v) (hx : x ≠ 0)
    (I : Fin 3 → κ → Fin 4) {m : ℚ} (hm : m ≠ 0)
    (he : ∀ i, (of fun b j ↦ v b (I i j) / terms x y (I i j)).det = m * recip x y i) :
    absLogHeight (recip x y) ≤ C + truncatedCount S := by
  obtain ⟨γ, fs, avg, localBound⟩ := jac
  let step := (Place.finite '' S).indicator Place.valueGroupStep
  have ft : Function.HasFiniteSupport step := (fin.image _).subset Set.support_indicator_subset
  have mean : placeAverage step = truncatedCount S := by
    simp [step, placeAverage_indicator_valueGroupStep]
  have hn : (fun i ↦ m * recip x y i) ≠ 0 := fun h ↦
    mul_ne_zero hm (one_div_ne_zero hx) (congrFun h 0)
  rw [← absLogHeight_const_mul (recip x y) hm]
  refine (absLogHeight_le_placeAverage (f := fun w ↦ γ w + step w) hn ?_ (by fun_prop)).trans ?_
  · intro w i
    rw [← he]
    have h := localBound (I i) w
    have full := h.le_pole
    rw [w.under_self] at full
    by_cases mem : w ∈ Place.finite '' S
    · simpa only [step, Set.indicator_of_mem mem] using full
    rw [show step w = 0 from Set.indicator_of_notMem mem _]
    cases w with
    | infinite w => simpa using full
    | finite p =>
      have hp : p ∉ S := fun h ↦ mem ⟨p, h, rfl⟩
      exact h.le_of_abs_log_le le_rfl (by simp [units p hp])
  · rw [placeAverage_add fs ft, mean]
    exact add_le_add_left avg _

variable {σ : GrowthScale} {s : ℕ} {x y : ℚ}

open MvPolynomial in
private theorem velocities {u : Fin 4 → ℚ} (hu : u ∈ relationTangentSpace (σ (s+10)) (terms x y)) :
    u 2 = u 0 ∧ u 3 = u 0 + u 1 := by
  have a := hu (X 2 - (X 0 + 1)) (by small) (by simp [terms])
  have b := hu (X 3 - (X 0 + X 1)) (by small) (by simp [terms])
  simp [sub_eq_zero] at a b
  exact ⟨a, b⟩

private theorem roots {S : Set ℚ} (hx : x ∈ S) (hy : y ∈ smallPolyRoots (σ s) S) :
    ∀ i, terms x y i ∈ smallPolyRoots (σ (s+10)) S := by
  have a : x ∈ smallPolyRoots (σ s) S := mem_smallPolyRoots_of_mem hx
  intro i
  fin_cases i
  · exact mem_smallPolyRoots_of_le a le_self_add
  · exact mem_smallPolyRoots_of_le hy le_self_add
  · exact add_mem_smallPolyRoots a one_mem_smallPolyRoots
  · exact add_mem_smallPolyRoots a hy

private theorem fixed_velocity {u : Fin 4 → ℚ} (hy : y ∈ smallPolyRoots (σ s) ∅)
    (hu : u ∈ relationTangentSpace (σ (s+10)) (terms x y)) : u 1 = 0 := by
  let f : Unit → Fin 4 := fun _ ↦ 1
  let e : Empty → Unit := Empty.elim
  have hr : ∀ i, (terms x y ∘ f) i ∈
      smallPolyRoots (σ s) (∅ ∪ Set.range ((terms x y ∘ f) ∘ e)) := by
    intro i
    exact smallPolyRoots_mono le_rfl (Set.empty_subset _) hy
  have hv : u ∘ f ∈ relationTangentSpace (σ (s+2)) (terms x y ∘ f) :=
    relationTangentSpace_anti (σ.mono (by omega)) Set.Subset.rfl (comp_mem_relationTangentSpace hu f)
  have heq : u ∘ f = 0 := injOn_funLeft_relationTangentSpace hr hv (Submodule.zero_mem _)
    (funext fun i ↦ isEmptyElim i)
  exact congrFun heq ()

private def basis : Fin 2 → Fin 4 := ![0,1]
private def first : Fin 1 → Fin 4 := ![0]

private theorem scale_bound (σ : GrowthScale) (s : ℕ) : 8 ≤ σ (s+10) :=
  (σ.le_dim_of_le_add_two (by omega : 8 ≤ s+10+2)).trans (σ.dim_le_size _)

private theorem two_dim {S : Set (HeightOneSpectrum (𝓞 ℚ))} (fin : S.Finite)
    (units : ∀ p ∉ S, ∀ i, (Place.finite p).abs (terms x y i) = 1)
    (hx : 0 < x) (hy : 1 < y)
    {E : ℕ} (hE : inequalityConstant 3 (σ (s+10)) ≤ E)
    (free : ¬ HasSmallRelation E ∅ (terms x y ∘ basis)) :
    absLogHeight (recip x y) ≤
      (absLogHeight₁ x + absLogHeight₁ y + E) / 8 + truncatedCount S := by
  have h8 := scale_bound σ s
  have smalls : ∀ i, terms x y i ∈ smallPolyRoots (σ (s+10)) (Set.range (terms x y ∘ basis)) :=
    roots ⟨0, rfl⟩ (mem_smallPolyRoots_of_mem ⟨1, rfl⟩)
  have h₁ := absLogHeight₁_nonneg x
  have h₂ := absLogHeight₁_nonneg y
  obtain ⟨v, hv, dual, jac⟩ := exists_logJacobiansLE_of_not_hasSmallRelation ℚ ℚ
    smalls (by simp) (by omega) (by simp; omega) hE free (add_nonneg h₁ h₂)
      (by intro i; fin_cases i
          · exact le_add_of_nonneg_right h₂
          · exact le_add_of_nonneg_left h₁)
  have h : absLogHeight (recip x y) ≤ _ :=
    poles fin units jac hx.ne' (fun i ↦ ![(![0,2,3] : Fin 3 → Fin 4) i, 1])
      (m := 1 / y) (one_div_ne_zero (by linarith)) (by
        have e : v 0 0 = 1 := dual 0 0
        have f : v 0 1 = 0 := dual 0 1
        have g : v 1 1 = 1 := dual 1 1
        obtain ⟨a, b⟩ := velocities (hv 0)
        intro i
        fin_cases i <;> simp [det_fin_two, terms, recip, a, b, e, f, g, mul_comm])
  simp only [sub_self, zero_add, degreeDiscrError] at h
  simp at h
  exact h.trans (add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by exact_mod_cast h8)) _)

private theorem one_dim {S : Set (HeightOneSpectrum (𝓞 ℚ))} (fin : S.Finite)
    (units : ∀ p ∉ S, ∀ i, (Place.finite p).abs (terms x y i) = 1)
    (hx : 0 < x) (hy : y ∈ smallPolyRoots (σ s) ∅)
    {E : ℕ} (hE : inequalityConstant 3 (σ (s+10)) ≤ E)
    (free : ¬ HasSmallRelation E ∅ (terms x y ∘ first)) :
    absLogHeight (recip x y) ≤
      (absLogHeight₁ x + E) / 8 + truncatedCount S := by
  have h8 := scale_bound σ s
  have smalls : ∀ i, terms x y i ∈ smallPolyRoots (σ (s+10)) (Set.range (terms x y ∘ first)) :=
    roots ⟨0, rfl⟩ (smallPolyRoots_mono le_rfl (Set.empty_subset _) hy)
  have h₁ := absLogHeight₁_nonneg x
  obtain ⟨v, hv, dual, jac⟩ := exists_logJacobiansLE_of_not_hasSmallRelation ℚ ℚ
    smalls (by simp) (by omega) (by simp; omega) hE free h₁
      (by intro i; fin_cases i; exact le_rfl)
  have h : absLogHeight (recip x y) ≤ _ :=
    poles fin units jac hx.ne' (fun i (_ : Fin 1) ↦ (![0,2,3] : Fin 3 → Fin 4) i)
      (m := 1) one_ne_zero (by
        have e : v 0 0 = 1 := dual 0 0
        have f := fixed_velocity hy (hv 0)
        obtain ⟨a, b⟩ := velocities (hv 0)
        intro i
        fin_cases i <;> simp [terms, recip, a, b, e, f])
  simp [degreeDiscrError] at h
  exact h.trans (add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by exact_mod_cast h8)) _)

/-- The constant is uniform in the two coordinates and in the set of primes. -/
private theorem height_control (σ : GrowthScale) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x y : ℚ}, 0 < x → 1 < y →
      ∀ S : Set (HeightOneSpectrum (𝓞 ℚ)), S.Finite →
      (∀ p ∉ S, ∀ i, (Place.finite p).abs (terms x y i) = 1) →
      15 / 8 * absLogHeight₁ x ≤ truncatedCount S + K * (absLogHeight₁ y + 1) := by
  obtain ⟨E, hE⟩ : ∃ E, inequalityConstant 3 (σ (0+10)) ≤ E := ⟨_, le_rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, inequalityConstant 3 (σ (E+10)) ≤ F := ⟨_, le_rfl⟩
  refine ⟨10 + 4*(E:ℝ) + 4*(F:ℝ), by positivity, ?_⟩
  intro x y hx hy S fin units
  have h := recover hx hy
  have h₂ := absLogHeight₁_nonneg y
  have l₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have l₃ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have t := truncatedCount_nonneg (S := S)
  have e := Nat.cast_nonneg (α := ℝ) E
  have f := Nat.cast_nonneg (α := ℝ) F
  have ey := mul_nonneg e h₂
  have fy := mul_nonneg f h₂
  by_cases dep : HasSmallRelation E ∅ (terms x y ∘ basis)
  · let g : Option Unit → Fin 2 := fun o ↦ o.elim 0 (fun _ ↦ 1)
    have hg : Function.Surjective g := by
      intro i
      fin_cases i
      · exact ⟨none, rfl⟩
      · exact ⟨some (), rfl⟩
    rcases hasSmallRelation_optionElim_iff.mp (dep.comp_surjective hg) with smallY | overY
    · have yr : y ∈ smallPolyRoots (σ E) ∅ :=
        smallPolyRoots_mono ((σ.le_dim_of_le_add_two (by omega : E ≤ E+2)).trans
          (σ.dim_le_size _)) Set.Subset.rfl
          (mem_smallPolyRoots_iff_hasSmallRelation.mpr smallY)
      by_cases rel : HasSmallRelation F ∅ (terms x y ∘ first)
      · have xr : x ∈ smallPolyRoots F ∅ :=
          mem_smallPolyRoots_iff_hasSmallRelation.mpr
            (rel.comp_surjective (e := fun _ : Unit ↦ (0 : Fin 1)) (by
              intro i
              fin_cases i
              exact ⟨(), rfl⟩))
        linarith [absLogHeight₁_le_of_mem_smallPolyRoots_empty xr]
      · linarith [one_dim fin units hx yr hF rel]
    · change x ∈ smallPolyRoots E (∅ ∪ Set.range (fun _ : Unit ↦ y)) at overY
      rw [Set.empty_union] at overY
      have hh : affineAbsLogHeight (fun _ : Unit ↦ y) ≤ absLogHeight₁ y := by
        simpa using affineAbsLogHeight_le_sum (fun _ : Unit ↦ y)
      linarith [absLogHeight₁_le_of_mem_smallPolyRoots overY, mul_le_mul_of_nonneg_left hh e]
  · linarith [two_dim (s := 0) (σ := σ) fin units hx hy hE dep]

open UniqueFactorizationMonoid


private theorem good_primes {n a b : ℕ} (hn : 0 < n) (ha : 0 < a)
    (p : HeightOneSpectrum (𝓞 ℚ))
    (hp : p ∉ primesDividing ℚ (radical (n * (n+a) * (n+b)) * a * b)) :
    ∀ i, (Place.finite p).abs (terms ((n:ℚ)/a) ((b:ℚ)/a) i) = 1 := by
  have prod_ne : n * (n+a) * (n+b) ≠ 0 := by positivity
  change ¬ p.p ∣ radical (n * (n+a) * (n+b)) * a * b at hp
  simp only [p.prime_p.dvd_mul, dvd_radical_iff_of_irreducible p.prime_p prod_ne,
    not_or] at hp
  obtain ⟨⟨⟨⟨hn', hna⟩, hnb⟩, ha'⟩, hb'⟩ := hp
  have unit (c : ℕ) (hc : ¬p.p ∣ c) : (Place.finite p).abs (c:ℚ) = 1 :=
    (Place.abs_finite_eq_one_iff p).mpr (p.valuation_natCast_eq_one_iff.mpr hc)
  have e : (n:ℚ)/a + 1 = ((n+a:ℕ):ℚ)/a := by
    push_cast
    field_simp
  have f : (n:ℚ)/a + (b:ℚ)/a = ((n+b:ℕ):ℚ)/a := by rw [← add_div, Nat.cast_add]
  intro i
  fin_cases i
  · simp [terms, map_div₀, unit _ hn', unit _ ha']
  · simp [terms, map_div₀, unit _ hb', unit _ ha']
  · change (Place.finite p).abs ((n:ℚ)/a + 1) = 1
    rw [e, map_div₀, unit _ hna, unit _ ha', div_one]
  · change (Place.finite p).abs ((n:ℚ)/a + (b:ℚ)/a) = 1
    rw [f, map_div₀, unit _ hnb, unit _ ha', div_one]


private theorem log_span {a b : ℕ} (ha : 0 < a) (hab : a < b) : 1 ≤ 2 * log (b:ℝ) := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  have h' : (2:ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  linarith [log_le_log (by norm_num) h']

/-- A joint radical estimate with a variable ratio of gaps. -/
theorem joint_radical :
    ∃ K : ℝ, 0 < K ∧ ∀ n a b : ℕ, 0 < n → 0 < a → a < b →
      15 / 8 * log (n:ℝ) ≤ log ((radical (n * (n+a) * (n+b)) : ℕ) : ℝ) + K * log (b:ℝ) := by
  obtain ⟨K, hK, h⟩ := height_control 𝒮
  refine ⟨4*K + 5, by positivity, ?_⟩
  intro n a b hn ha hab
  have hb := ha.trans hab
  let r := radical (n * (n+a) * (n+b))
  have hr : 0 < r := Nat.radical_pos _
  have ne : r * a * b ≠ 0 := by positivity
  have fin := finite_setOf_p_dvd (K := ℚ) ne
  have t := truncatedCount_le_log_of_p_dvd (S := primesDividing ℚ (r*a*b)) ne (fun _ hv ↦ hv)
  rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at t
  have hy : 1 < (b:ℚ)/a := (one_lt_div (by positivity)).mpr (by exact_mod_cast hab)
  have j := h (x := (n:ℚ)/a) (by positivity) hy _ fin (good_primes hn ha)
  have u := absLogHeight₁_div_le (b:ℚ) (a:ℚ)
  have v := absLogHeight₁_mul_le ((n:ℚ)/a) (a:ℚ)
  rw [div_mul_cancel₀ _ (by positivity)] at v
  simp only [absLogHeight₁_natCast] at u v
  have ab := log_le_log (show 0 < (a:ℝ) by positivity) (show (a:ℝ) ≤ b by exact_mod_cast hab.le)
  have bb := log_span ha hab
  have hh : absLogHeight₁ ((b:ℚ)/a) + 1 ≤ 4 * log (b:ℝ) := by linarith
  change _ ≤ log (r:ℝ) + _
  linarith [mul_le_mul_of_nonneg_left hh hK.le]


end

end Erdos364

namespace Nat

/-- The prime factor convention of Formal Conjectures includes zero. -/
def Full (k n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

abbrev Powerful : ℕ → Prop := (2).Full

end Nat

namespace Erdos364

open Nat UniqueFactorizationMonoid

private theorem full_product {u v : ℕ} (hu : Powerful u) (hv : Powerful v) :
    Powerful (u * v) := by
  intro p hp
  obtain ⟨pp, dvd, ne⟩ := Nat.mem_primeFactors.mp hp
  rcases pp.dvd_mul.mp dvd with left | right
  · exact dvd_mul_of_dvd_left (hu p (Nat.mem_primeFactors.mpr ⟨pp, left, left_ne_zero_of_mul ne⟩)) _
  · exact dvd_mul_of_dvd_right (hv p (Nat.mem_primeFactors.mpr ⟨pp, right, right_ne_zero_of_mul ne⟩)) _

private theorem radical_upper {n a b : ℕ} (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b)
    (hm : Powerful (n * (n+a) * (n+b))) :
    2 * log ((radical (n * (n+a) * (n+b)) : ℕ) : ℝ) ≤ 3 * log (n:ℝ) + 2 * log (b:ℝ) := by
  have hb : 2 ≤ b := by omega
  have hn' : 0 < n := by omega
  have hb' : 0 < b := by omega
  let M := n * (n+a) * (n+b)
  have pos : 0 < M := by unfold M; positivity
  have hd : radical M ^ 2 ∣ M := Theorems.Bridge.radical_sq_dvd
    (fun p pp dvd ↦ hm p (Nat.mem_primeFactors.mpr ⟨pp, dvd, pos.ne'⟩))
  have nb : n + b ≤ n*b := by nlinarith
  have le : M ≤ n * (n*b) * (n*b) := Nat.mul_le_mul (Nat.mul_le_mul_left n (by omega)) nb
  have q : ((radical M : ℕ):ℝ)^2 ≤ (n:ℝ) * (n*b) * (n*b) := by
    exact_mod_cast (Nat.le_of_dvd pos hd).trans le
  have hr := Nat.radical_pos M
  have z := log_le_log (by positivity) q
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at z
  norm_num at z
  change 2 * log ((radical M : ℕ):ℝ) ≤ _
  linarith

/-- In fact it suffices for the product of the three entries to be powerful. -/
theorem powerful_span :
    ∃ c : ℝ, 0 < c ∧ ∀ n a b : ℕ, 0 < a → a < b →
      Powerful (n * (n+a) * (n+b)) → (n:ℝ)^c < (b:ℝ) := by
  obtain ⟨K, hK, h⟩ := joint_radical
  let C := 4*(K+1)
  have pos : 0 < C := by unfold C; positivity
  have hc : 0 < 1 / C := by positivity
  refine ⟨1 / C, hc, ?_⟩
  intro n a b ha hab hm
  have hb : (1:ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  by_cases hn : 2 ≤ n
  · have hn' : 0 < n := by omega
    have t := h n a b hn' ha hab
    have u := radical_upper hn ha hab hm
    have z := log_span ha hab
    have w := mul_nonneg hK.le (log_nonneg hb.le)
    apply (log_lt_log_iff (by positivity) (by linarith)).mp
    rw [log_rpow (by positivity), one_div, inv_mul_eq_div, div_lt_iff₀ pos]
    unfold C
    linarith
  · have : n ≤ 1 := by omega
    interval_cases n
    · rw [Nat.cast_zero, Real.zero_rpow hc.ne']
      linarith
    · rwa [Nat.cast_one, Real.one_rpow]


private theorem many_powerful : (Set.ofPred Powerful).Infinite := by
  apply (Set.infinite_range_of_injective (Nat.pow_left_injective (n := 2) (by decide))).mono
  rintro _ ⟨m, rfl⟩ p hp
  obtain ⟨pp, h, _⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow h) 2

/-- The strong spacing question in Erdős 364, including the initial index. -/
theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c := by
  obtain ⟨c, hc, bound⟩ := powerful_span
  refine ⟨c, hc, ?_⟩
  intro k
  let u := Nat.nth Powerful
  have h : ∀ j, Powerful (u j) := Nat.nth_mem_of_infinite many_powerful
  have v : StrictMono u := Nat.nth_strictMono many_powerful
  have i : u k < u (k+1) := v (by omega)
  have j : u (k+1) < u (k+2) := v (by omega)
  have H := bound (u k) (u (k+1) - u k) (u (k+2) - u k) (by omega) (by omega)
    (by rw [Nat.add_sub_of_le i.le, Nat.add_sub_of_le (i.trans j).le]
        exact full_product (full_product (h k) (h _)) (h _))
  rw [Nat.cast_sub (i.trans j).le] at H
  exact H

end Erdos364

#print axioms Erdos364.joint_radical
#print axioms Erdos364.powerful_span
#print axioms Erdos364.erdos_364.variants.strong
