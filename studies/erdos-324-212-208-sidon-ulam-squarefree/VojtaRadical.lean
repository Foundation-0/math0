import Theorems.Vojta
import Theorems.Bridge.ProjectiveLineHeights
import New.Vojta.Abc.Rational

/-!
# Langevin–Granville radical lower bound for products of distinct linear factors

We prove a general unconditional polynomial radical theorem over `ℤ`
(`vojta_radical_linear_factors`) directly from `Theorems.vojta_truncated` on the projective line
`ℙ¹` (`Theorems.Bridge.LineCharts`):

For every `m ≥ 2`, every injective tuple `a : Fin m → ℤ`, and every `ε > 0`, there exists `C > 0`
such that for all natural numbers `n ≥ 1` with `∀ i, (n : ℤ) + a i ≠ 0`,
`(n : ℝ) ^ ((m : ℝ) - 1 - ε) ≤ C * (UniqueFactorizationMonoid.radical (∏ i, ((n : ℤ) + a i).natAbs) : ℝ)`.

This bypasses Belyi maps completely by placing the reduced normal-crossings divisor
`D = ∑ i, [-a i] + [∞]` directly on `ℙ¹` (`K = -2∞`, `A = ∞`, `S = ∅`), where `K + D` has degree
`m - 1`, `h_A(n) = log n`, and the truncated counting function of `D` at `n` is bounded above by
`log N + log rad(∏ |n + a i|)`.
-/

open AlgebraicGeometry CategoryTheory Filter Height IsDedekindDomain IsLocalRing Module
open NumberField Polynomial Real SmoothProperVariety TopologicalSpace UniqueFactorizationMonoid
open Theorems.Bridge

namespace PostAbcErdos

-- Generic `k`-field setup for `ℙ¹` with divisor `D = div(∏ (t + a_i)) + (m + 1) ∞`, avoiding
-- any `Algebra ℚ V.K` vs `DivisionRing.toRatAlgebra` diamond before instantiating `k = ℚ`.
section GenericField

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
private lemma derivation_prod_eq_sum {A : Type} [CommRing A] [Algebra k A]
    (δ : Derivation k A A) {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → A)
    (hg : ∀ i ∈ s, δ (g i) = 1) :
    δ (∏ i ∈ s, g i) = ∑ j ∈ s, ∏ r ∈ s.erase j, g r := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Derivation.map_one_eq_zero]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Derivation.leibniz, hg i (Finset.mem_insert_self i s),
      smul_eq_mul, smul_eq_mul, mul_one,
      ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi,
      Finset.erase_insert hi, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := fun h => hi (h ▸ hj)
    have hmem : i ∉ s.erase j := fun h => hi (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hmem]

/-- For `f = ∏ i, (t + a i)` with distinct `a i ∈ ℤ`, the divisor `D = div f + (m + 1) ∞` on `ℙ¹`
has normal crossings everywhere. -/
private lemma isNormalCrossings_linear_factors {V : SmoothProperVariety k} (L : LineCharts V)
    {m : ℕ} (a : Fin m → ℤ) (ha : Function.Injective a)
    {f : V.K} (hf_def : f = ∏ i : Fin m, (L.t + algebraMap k V.K (a i : k))) (hf : f ≠ 0) :
    (L.divisor f hf (m + 1 : ℤ)).IsNormalCrossings := by
  intro x _
  let ι : V.X.presheaf.stalk x ≃+* localRing x := stalkEquivLocalRing x
  have : IsNoetherianRing (localRing x) := isNoetherianRing_of_ringEquiv _ ι
  let 𝔪 := maximalIdeal (localRing x)
  let i0 : Fin V.dim := ⟨0, L.dim_eq ▸ one_pos⟩
  by_cases hx : x ∈ L.U.1
  · -- Affine chart `Spec k[t]`: derivative of `∏ (t + a_i)` does not vanish at any simple root.
    have ht_mem : L.t ∈ localRing x := L.mem_iff.1 hx
    let t_loc : localRing x := ⟨L.t, ht_mem⟩
    let fac (i : Fin m) : localRing x :=
      t_loc + algebraMap k (localRing x) (a i : k)
    let h_loc : localRing x := ∏ i : Fin m, fac i
    have hh_val : (h_loc : V.K) = f := by
      rw [hf_def]
      change (localRing x).val h_loc = _
      simp only [h_loc, fac, map_prod, map_add, AlgHom.commutes]
      rfl
    have hnc : HasNormalCrossings h_loc := by
      refine hasNormalCrossings_of_notMem_sq fun hsq => ?_
      have hmem : h_loc ∈ 𝔪 := Ideal.pow_le_self two_ne_zero hsq
      have hz := isLocalCoordinates_localRing_const L.coordinates hx
      let δ := (FunctionField.partials k (fun _ : Fin V.dim => L.t) i0).restrictSubalgebra
        (localRing x) fun _ => hz.partials_mem i0
      have hδt : δ t_loc = 1 :=
        Subtype.ext ((hz.basis.1.partials_apply i0 i0).trans (ite_eq_left rfl))
      have hδfac (i : Fin m) : δ (fac i) = 1 := by
        change δ (t_loc + algebraMap k (localRing x) (a i : k)) = 1
        rw [map_add, hδt, Derivation.map_algebraMap, add_zero]
      have hδh_mem : δ h_loc ∈ 𝔪 := by
        simpa only [pow_one] using δ.apply_mem_pow 𝔪 1 hsq
      have hprime : 𝔪.IsPrime := (IsLocalRing.maximalIdeal.isMaximal _).isPrime
      obtain ⟨j0, -, hj0_mem⟩ : ∃ j0 ∈ Finset.univ, fac j0 ∈ 𝔪 := by
        exact (hprime.prod_mem_iff.mp hmem)
      have hother : ∀ j : Fin m, j ≠ j0 → fac j ∉ 𝔪 := by
        intro j hne hj_mem
        have hdiff : fac j - fac j0 ∈ 𝔪 := Ideal.sub_mem _ hj_mem hj0_mem
        have hdiff_eq : fac j - fac j0 = algebraMap k (localRing x) ((a j - a j0 : ℤ) : k) := by
          simp only [fac, Int.cast_sub, map_sub]
          ring
        rw [hdiff_eq] at hdiff
        have hq_ne : ((a j - a j0 : ℤ) : k) ≠ 0 := by
          have : a j ≠ a j0 := fun h => hne (ha h)
          exact_mod_cast sub_ne_zero.mpr this
        have hu : IsUnit (algebraMap k (localRing x) ((a j - a j0 : ℤ) : k)) :=
          (Ne.isUnit hq_ne).map (algebraMap k (localRing x))
        exact (IsLocalRing.mem_maximalIdeal _).mp hdiff hu
      have hleib : δ h_loc = ∑ j : Fin m, ∏ r ∈ Finset.univ.erase j, fac r :=
        derivation_prod_eq_sum δ Finset.univ fac (fun i _ => hδfac i)
      have hsum_erase : ∑ j ∈ Finset.univ.erase j0, ∏ r ∈ Finset.univ.erase j, fac r ∈ 𝔪 := by
        refine Ideal.sum_mem _ fun j hj => ?_
        have hj0_in : j0 ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, Finset.mem_univ j0⟩
        rw [← Finset.mul_prod_erase _ _ hj0_in]
        exact Ideal.mul_mem_right _ _ hj0_mem
      have hterm_j0 : ∏ r ∈ Finset.univ.erase j0, fac r ∈ 𝔪 := by
        have hsplit : δ h_loc = (∏ r ∈ Finset.univ.erase j0, fac r) +
            ∑ j ∈ Finset.univ.erase j0, ∏ r ∈ Finset.univ.erase j, fac r := by
          rw [hleib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have : ∏ r ∈ Finset.univ.erase j0, fac r =
            δ h_loc - ∑ j ∈ Finset.univ.erase j0, ∏ r ∈ Finset.univ.erase j, fac r := by
          linear_combination -hsplit
        rw [this]
        exact Ideal.sub_mem _ hδh_mem hsum_erase
      obtain ⟨r, hr_mem, hr_m⟩ := hprime.prod_mem_iff.mp hterm_j0
      exact hother r (Finset.ne_of_mem_erase hr_mem) hr_m
    refine ⟨ι.symm h_loc, ?_, hnc.map ι.symm (Associated.refl _)⟩
    rw [L.eqn_of_mem hx, ← hh_val]
    exact congrArg Subtype.val (ι.apply_symm_apply h_loc)
  · -- At infinity `x ∉ L.U.1`: local coordinate `s = t⁻¹ ∈ 𝔪`, `D.eqn x = s * ∏ (1 + a_i * s)`.
    have hx' : x ∈ L.U'.1 := L.covers hx
    have hs_mem : L.t⁻¹ ∈ localRing x := L.mem_iff'.1 hx'
    let s_loc : localRing x := ⟨L.t⁻¹, hs_mem⟩
    have hs_in_m : s_loc ∈ 𝔪 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have ht_mem : L.t ∈ localRing x := by
        simpa [s_loc] using hu.isUnitIn.inv_mem
      exact hx (L.mem_iff.2 ht_mem)
    let U_loc : localRing x := ∏ i : Fin m, (1 + algebraMap k (localRing x) (a i : k) * s_loc)
    let h_loc : localRing x := s_loc * U_loc
    have hh_val : (h_loc : V.K) = f / L.t ^ (m + 1 : ℤ) := by
      have ht_ne : L.t ≠ 0 := L.t_ne_zero
      have hpow : (L.t⁻¹ : V.K) ^ m = ∏ _i : Fin m, L.t⁻¹ := by simp
      have hprod_eq : (U_loc : V.K) = (L.t⁻¹ : V.K) ^ m * f := by
        rw [hf_def, hpow, ← Finset.prod_mul_distrib]
        change (localRing x).val U_loc = _
        simp only [U_loc, map_prod, map_add, map_mul, map_one, AlgHom.commutes]
        refine Finset.prod_congr rfl fun i _ => ?_
        change 1 + algebraMap k V.K (a i : k) * L.t⁻¹ =
          L.t⁻¹ * (L.t + algebraMap k V.K (a i : k))
        field_simp [ht_ne]
      change (s_loc : V.K) * (U_loc : V.K) = f / L.t ^ (m + 1 : ℤ)
      rw [hprod_eq]
      change L.t⁻¹ * (L.t⁻¹ ^ m * f) = f / L.t ^ (m + 1 : ℤ)
      rw [zpow_add₀ ht_ne, zpow_natCast, zpow_one, inv_pow]
      field_simp [ht_ne]
    have hnc : HasNormalCrossings h_loc := by
      refine hasNormalCrossings_of_notMem_sq fun hsq => ?_
      have hz' := isLocalCoordinates_localRing_const L.coordinates' hx'
      let δ := (FunctionField.partials k (fun _ : Fin V.dim => L.t⁻¹) i0).restrictSubalgebra
        (localRing x) fun _ => hz'.partials_mem i0
      have hδs : δ s_loc = 1 :=
        Subtype.ext ((hz'.basis.1.partials_apply i0 i0).trans (ite_eq_left rfl))
      have hδh_mem : δ h_loc ∈ 𝔪 := by
        simpa only [pow_one] using δ.apply_mem_pow 𝔪 1 hsq
      have hδh_eq : δ h_loc = U_loc + s_loc * δ U_loc := by
        change δ (s_loc * U_loc) = U_loc + s_loc * δ U_loc
        rw [Derivation.leibniz, hδs, smul_eq_mul, smul_eq_mul, mul_one, add_comm]
      have hU_mem : U_loc ∈ 𝔪 := by
        have : U_loc = δ h_loc - s_loc * δ U_loc := by linear_combination -hδh_eq
        rw [this]
        exact Ideal.sub_mem _ hδh_mem (Ideal.mul_mem_right _ _ hs_in_m)
      have hprime : 𝔪.IsPrime := (IsLocalRing.maximalIdeal.isMaximal _).isPrime
      obtain ⟨j, -, hj_m⟩ := hprime.prod_mem_iff.mp hU_mem
      have hone_m : (1 : localRing x) ∈ 𝔪 := by
        have : (1 : localRing x) =
            (1 + algebraMap k (localRing x) (a j : k) * s_loc) -
              algebraMap k (localRing x) (a j : k) * s_loc := by ring
        rw [this]
        exact Ideal.sub_mem _ hj_m (Ideal.mul_mem_left _ _ hs_in_m)
      exact (IsLocalRing.mem_maximalIdeal _).mp hone_m isUnit_one
    refine ⟨ι.symm h_loc, ?_, hnc.map ι.symm (Associated.refl _)⟩
    rw [L.eqn_of_notMem hx, ← hh_val]
    exact congrArg Subtype.val (ι.apply_symm_apply h_loc)

/-- Any proper closed subset `Z ⊂ ℙ¹` contains only finitely many rational affine points `t = n`. -/
private lemma finite_nat_pt_mem_closed {V : SmoothProperVariety k} (L : LineCharts V)
    {Z : Closeds V.X} (hZ : Z ≠ ⊤) :
    {n : ℕ | ∃ P : V.Point k, P.pt ∈ L.U.1 ∧ P.value L.t = (n : k) ∧ P.pt ∈ Z}.Finite := by
  classical
  have chart : V.isModel.IsAffineChart L.U (Algebra.adjoin k {L.t}) := by
    simpa using L.coordinates.isAffineChart L.genericPoint_mem
  let e : k[X] ≃ₐ[k] Algebra.adjoin k {L.t} :=
    algEquivOfTranscendental k L.t L.transcendental
  let πMap : Spec (.of k[X]) ⟶ V.X :=
    Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) ≫ chart.fromSpec
  have hclosed : IsClosed (πMap ⁻¹' (Z : Set V.X)) := Z.isClosed.preimage πMap.continuous
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hclosed
  have hI_ne_bot : I ≠ ⊥ := by
    intro hbot
    rw [hbot, PrimeSpectrum.zeroLocus_bot] at hI
    have hgen_in_range : genericPoint V.X ∈ Set.range πMap := by
      have h1 : genericPoint V.X ∈ Set.range chart.fromSpec :=
        chart.range_fromSpec.ge L.genericPoint_mem
      obtain ⟨y, hy⟩ := h1
      let fInv : Spec (.of (Algebra.adjoin k {L.t})) ⟶ Spec (.of k[X]) :=
        Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom)
      have hcomp : fInv ≫ πMap = chart.fromSpec := by
        dsimp only [fInv, πMap]
        rw [← Category.assoc, ← Spec.map_comp]
        have hring : CommRingCat.ofHom e.symm.toAlgHom.toRingHom ≫
            CommRingCat.ofHom e.toAlgHom.toRingHom = 𝟙 _ := by
          ext x; simp
        rw [hring, Spec.map_id, Category.id_comp]
      refine ⟨fInv y, ?_⟩
      calc πMap (fInv y) = (fInv ≫ πMap) y := rfl
        _ = chart.fromSpec y := by rw [hcomp]
        _ = genericPoint V.X := hy
    obtain ⟨y, hy⟩ := hgen_in_range
    have hy_mem : y ∈ πMap ⁻¹' (Z : Set V.X) := by rw [hI]; trivial
    have hgen_mem : genericPoint V.X ∈ (Z : Set V.X) := hy ▸ hy_mem
    have htop : (Z : Set V.X) = Set.univ :=
      Set.eq_univ_of_univ_subset
        ((genericPoint_spec V.X) ▸ Z.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hgen_mem))
    exact hZ (SetLike.ext' htop)
  obtain ⟨q, hq_mem, hq_ne⟩ : ∃ q ∈ I, q ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne_bot
  have hroots_fin : {n : ℕ | q.eval (n : k) = 0}.Finite := by
    have hfin_rat : {r : k | q.eval r = 0}.Finite := by
      refine (q.roots.toFinset.finite_toSet).subset fun r hr => ?_
      simpa [Polynomial.mem_roots hq_ne, Polynomial.IsRoot] using hr
    exact hfin_rat.preimage (Nat.cast_injective.injOn)
  refine hroots_fin.subset fun n ⟨P, hPU, hPt, hPZ⟩ => ?_
  let φ : Algebra.adjoin k {L.t} →ₐ[k] k :=
    (Polynomial.aeval (n : k)).comp e.symm.toAlgHom
  let p : Spec (.of k) ⟶ V.X := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ chart.fromSpec
  have over_base : p ≫ V.toBase = Spec.algebraMap k k :=
    chart.toAffineChart.point_comp φ
  have hp_mem : p (closedPoint k) ∈ L.U.1 := chart.range_fromSpec.le ⟨_, rfl⟩
  let Pn : V.Point k :=
    ⟨p (closedPoint k), (Scheme.stalkClosedPointTo p).hom, inferInstance, fun c b eq => by
      rw [← evalAt_algebraMap, eq, V.algebraMap_eq]
      exact evalAt_constants over_base c⟩
  have hPn_val : Pn.value L.t = (n : k) := by
    obtain ⟨s, hs⟩ := chart.equiv.surjective ⟨L.t, Algebra.self_mem_adjoin_singleton k _⟩
    have germ : L.t = V.X.presheaf.germ L.U _ L.genericPoint_mem s :=
      congr($hs.1).symm.trans (sectionValue_fromSpecStalk _ s)
    change evalAt p L.t = (n : k)
    rw [germ, evalAt_germ hp_mem, chart.sectionValue_comp_fromSpec, hs]
    have heX : e Polynomial.X = ⟨L.t, Algebra.self_mem_adjoin_singleton k _⟩ := by
      simp [e]
    rw [← heX]
    change (Polynomial.aeval (n : k)) (e.symm (e Polynomial.X)) = (n : k)
    rw [e.symm_apply_apply, Polynomial.aeval_X]
  have hP_eq : P = Pn := L.eq_of_value_eq hPU hp_mem (hPt.trans hPn_val.symm)
  have hpZ : Pn.pt ∈ (Z : Set V.X) := hP_eq ▸ hPZ
  have hp_factor : p = Spec.map (CommRingCat.ofHom (Polynomial.aeval (n : k)).toRingHom) ≫ πMap := by
    dsimp only [p, πMap, φ]
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  let x_spec : Spec (.of k[X]) :=
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval (n : k)).toRingHom)) (closedPoint k)
  have hx_mem : x_spec ∈ πMap ⁻¹' (Z : Set V.X) := by
    show πMap x_spec ∈ (Z : Set V.X)
    have : πMap x_spec = Pn.pt := by
      change (Spec.map (CommRingCat.ofHom (Polynomial.aeval (n : k)).toRingHom) ≫ πMap)
        (closedPoint k) = p (closedPoint k)
      rw [← hp_factor]
    rw [this]
    exact hpZ
  rw [hI] at hx_mem
  have hq_in_x : q ∈ x_spec.asIdeal := hx_mem hq_mem
  have hq_zero : (Polynomial.aeval (n : k)) q = 0 := by
    have hmem : (Polynomial.aeval (n : k)).toRingHom q ∈ (closedPoint k).asIdeal := hq_in_x
    have hbot_k : (closedPoint k).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top _).resolve_right (closedPoint k).isPrime.ne_top
    exact Ideal.mem_bot.mp (hbot_k ▸ hmem)
  simpa [Polynomial.aeval_def, Polynomial.eval₂_at_apply] using hq_zero

private theorem exists_linear_factors_vojta_setup (k : Type) [Field k] [CharZero k]
    {m : ℕ} (a : Fin m → ℤ) (ha : Function.Injective a) :
    ∃ (V : SmoothProperVariety k) (L : LineCharts V) (f : V.K) (hf : f ≠ 0),
      (L.infinity (-2)).IsCanonical ∧
      (L.divisor f hf (m + 1 : ℤ)).IsNormalCrossings ∧
      (L.infinity 1).IsBig ∧
      (∀ (Z : Closeds V.X), Z ≠ ⊤ →
        {n : ℕ | ∃ P : V.Point k, P.pt ∈ L.U.1 ∧ P.value L.t = (n : k) ∧ P.pt ∈ Z}.Finite) ∧
      (∀ (P : V.Point k), P.pt ∈ L.U.1 →
        P.value f = ∏ i : Fin m, (P.value L.t + (a i : k))) := by
  obtain ⟨V, ⟨L⟩⟩ := exists_lineCharts k
  let f : V.K := ∏ i : Fin m, (L.t + algebraMap k V.K (a i : k))
  have hf : f ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ hzero => ?_
    have hteq : L.t = algebraMap k V.K (-(a i : k)) := by
      rw [map_neg]
      linear_combination hzero
    exact L.transcendental (hteq ▸ isAlgebraic_algebraMap _)
  refine ⟨V, L, f, hf, ⟨_, L.isDivisorOf_wedge⟩,
    isNormalCrossings_linear_factors L a ha rfl hf, L.isBig_infinity,
    fun Z hZ => finite_nat_pt_mem_closed L hZ, fun P hPU => ?_⟩
  have hom := isAlgHomOn_value P
  have hreg_t : L.t ∈ localRing P.pt := L.mem_iff.1 hPU
  have hreg_fac (i : Fin m) : L.t + algebraMap k V.K (a i : k) ∈ localRing P.pt :=
    add_mem hreg_t ((localRing P.pt).algebraMap_mem _)
  have hprod_aux (s : Finset (Fin m)) :
      P.value (∏ i ∈ s, (L.t + algebraMap k V.K (a i : k))) =
        ∏ i ∈ s, P.value (L.t + algebraMap k V.K (a i : k)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hom.map_one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,
        hom.map_mul (hreg_fac i) (prod_mem fun j _ => hreg_fac j), ih]
  rw [show f = ∏ i ∈ Finset.univ, (L.t + algebraMap k V.K (a i : k)) from rfl, hprod_aux]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hom.map_add hreg_t ((localRing P.pt).algebraMap_mem _), hom.map_algebraMap]
  rfl

end GenericField

/-- **Langevin–Granville radical theorem for products of distinct linear factors.**
For every `m ≥ 2`, every injective tuple `a : Fin m → ℤ`, and every `ε > 0`, there exists `C > 0`
such that for all `n ≥ 1` with `∀ i, (n : ℤ) + a i ≠ 0`,
`(n : ℝ) ^ ((m : ℝ) - 1 - ε) ≤ C * ((radical (∏ i, ((n : ℤ) + a i).natAbs) : ℕ) : ℝ)`. -/
theorem vojta_radical_linear_factors {m : ℕ} (_hm : 2 ≤ m) (a : Fin m → ℤ)
    (ha : Function.Injective a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (∀ i : Fin m, (n : ℤ) + a i ≠ 0) →
      (n : ℝ) ^ ((m : ℝ) - 1 - ε) ≤
        C * ((radical (∏ i : Fin m, ((n : ℤ) + a i).natAbs) : ℕ) : ℝ) := by
  obtain ⟨V, L, f, hf, hK_can, hD_nc, hA_big, hZ_fin, hPf_eq⟩ :=
    exists_linear_factors_vojta_setup ℚ a ha
  let Kdiv : V.Divisor := L.infinity (-2)
  let Ddiv : V.Divisor := L.divisor f hf (m + 1 : ℤ)
  let Adiv : V.Divisor := L.infinity 1
  obtain ⟨Z, hZ_ne, hZ_supp, hvojta⟩ := Theorems.vojta_truncated V hK_can hD_nc hA_big hε 1
  obtain ⟨lK, hlK⟩ := exists_isWeilFunction Kdiv
  obtain ⟨lD, hlD⟩ := exists_isWeilFunction Ddiv
  obtain ⟨lA, hlA⟩ := exists_isWeilFunction Adiv
  obtain ⟨CV, hCV⟩ := hvojta ∅ lK lD lA hlK hlD hlA
  obtain ⟨CK, hCK⟩ := L.exists_abs_height_sub_le hlK
  obtain ⟨CD, hCD⟩ := L.exists_abs_height_sub_le hlD
  obtain ⟨CA, hCA⟩ := L.exists_abs_height_sub_le hlA
  obtain ⟨N, hN_close⟩ := L.exists_abs_normalised_sub_le hlD
  -- Outside a finite set `E` of natural numbers, `P_n.pt ∉ Z`.
  let E_set : Set ℕ :=
    {n : ℕ | ∃ P : V.Point ℚ, P.pt ∈ L.U.1 ∧ P.value L.t = (n : ℚ) ∧ P.pt ∈ Z}
  have hE_fin : E_set.Finite := hZ_fin Z hZ_ne
  obtain ⟨B_exc, hB_exc⟩ := hE_fin.bddAbove
  -- Uniform log-inequality for every `n > B_exc` with `n ≥ 1` and `∀ i, n + a i ≠ 0`.
  let C_log : ℝ := CK + CD + ε * CA + CV + Real.log (N : ℕ)
  have hmain_large (n : ℕ) (_hn1 : 1 ≤ n) (hn_exc : B_exc < n)
      (hfn : ∀ i : Fin m, (n : ℤ) + a i ≠ 0) :
      ((m : ℝ) - 1 - ε) * Real.log n ≤
        Real.log (radical (∏ i : Fin m, ((n : ℤ) + a i).natAbs) : ℕ) + C_log := by
    obtain ⟨P, hPU, hPt⟩ := L.exists_value_eq (n : ℚ)
    have hP_not_Z : P.pt ∉ Z := fun hmem =>
      not_lt.mpr (hB_exc ⟨P, hPU, hPt, hmem⟩) hn_exc
    have hP_not_K : P.pt ∉ Kdiv.support := fun h => hP_not_Z (hZ_supp (.inl (.inl h)))
    have hP_not_D : P.pt ∉ Ddiv.support := fun h => hP_not_Z (hZ_supp (.inl (.inr h)))
    have hP_not_A : P.pt ∉ Adiv.support := fun h => hP_not_Z (hZ_supp (.inr h))
    have hV := hCV ℚ (by simp) P hP_not_Z
    rw [log_rootDiscr_rat, add_zero] at hV
    have hK_bd := hCK ℚ P hPU hP_not_K
    have hD_bd := hCD ℚ P hPU hP_not_D
    have hA_bd := hCA ℚ P hPU hP_not_A
    rw [hPt, absLogHeight₁_natCast] at hK_bd hD_bd hA_bd
    have hK_lo : (-2 : ℝ) * Real.log n - CK ≤ lK.height P := by
      have := (abs_sub_le_iff.mp hK_bd).2; push_cast at this; linarith
    have hD_lo : ((m : ℝ) + 1) * Real.log n - CD ≤ lD.height P := by
      have := (abs_sub_le_iff.mp hD_bd).2; push_cast at this; linarith
    have hA_hi : lA.height P ≤ Real.log n + CA := by
      have := (abs_sub_le_iff.mp hA_bd).1; push_cast at this; linarith
    -- Bound `lD.truncatedCount P ∅` via `N` and `radical (∏ |n + a i|)`.
    let M_int : ℤ := ∏ i : Fin m, ((n : ℤ) + a i)
    let M : ℕ := ∏ i : Fin m, ((n : ℤ) + a i).natAbs
    have hM_eq : M_int.natAbs = M := by
      simp [M_int, M]
    have hM_pos : 0 < M := Finset.prod_pos fun i _ => Int.natAbs_pos.mpr (hfn i)
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hPf : P.value f = (M_int : ℚ) := by
      rw [hPf_eq P hPU, hPt]
      simp [M_int]
    let S_pl : Set (Place ℚ) := {w : Place ℚ | w.abs (N : ℚ) ≠ 1 ∨ w.abs (M : ℚ) ≠ 1}
    have hS_fin : S_pl.Finite := by
      have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_ne
      exact ((Place.hasFiniteSupport_log_abs (N : ℚ)).union
        (Place.hasFiniteSupport_log_abs (M : ℚ))).subset fun w hw =>
          hw.imp (log_ne_zero_of_pos_of_ne_one (w.abs.pos hN0))
            (log_ne_zero_of_pos_of_ne_one (w.abs.pos hM0))
    have hfin_zero (v : HeightOneSpectrum (𝓞 ℚ)) (hw : Place.finite v ∉ S_pl) :
        lD.normalised P (Place.finite v) = 0 := by
      set w := Place.finite v
      have hNw : w.abs (N : ℚ) = 1 := by
        by_contra h; exact hw (Or.inl h)
      have hMw : w.abs (M : ℚ) = 1 := by
        by_contra h; exact hw (Or.inr h)
      have hclose := hN_close ℚ P hPU hP_not_D w
      rw [hPt, hPf, hNw, Real.log_one, abs_zero] at hclose
      have hnw_le : w.abs (n : ℚ) ≤ 1 := by
        have hint : IsIntegral ℤ (n : ℚ) := by
          simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := (n : ℤ)))
        exact Place.abs_finite_le_one_of_isIntegral v hint
      have hposlog : log⁺ (w.abs (n : ℚ)) = 0 := (posLog_eq_zero_iff _).2 (by simpa using hnw_le)
      have hMabs : w.abs (M_int : ℚ) = 1 := by
        have habs : w.abs (M_int : ℚ) = w.abs ((M_int.natAbs : ℕ) : ℚ) := by
          rcases Int.natAbs_eq M_int with hpos | hneg
          · exact congrArg (fun z : ℤ => w.abs (z : ℚ)) hpos
          · exact (congrArg (fun z : ℤ => w.abs (z : ℚ)) hneg).trans (by
              rw [Int.cast_neg, map_neg_eq_map]; rfl)
        rw [habs, hM_eq, hMw]
      rw [hposlog, mul_zero, hMabs, Real.log_one, sub_zero, sub_zero] at hclose
      exact abs_nonpos_iff.mp hclose
    have hpt_le (w : Place ℚ) :
        min (lD.normalised P w) w.valueGroupStep ≤ S_pl.indicator Place.valueGroupStep w := by
      cases w with
      | infinite v =>
        rw [Place.valueGroupStep_infinite]
        exact (min_le_right _ _).trans (Set.indicator_nonneg (fun u _ => u.valueGroupStep_nonneg) _)
      | finite v =>
        by_cases hw : Place.finite v ∈ S_pl
        · rw [Set.indicator_of_mem hw]
          exact min_le_right _ _
        · rw [Set.indicator_of_notMem hw, hfin_zero v hw]
          exact min_le_left _ _
    have htrunc_le : lD.truncatedCount P ∅ ≤ Real.log (N : ℕ) + Real.log (radical M : ℕ) := by
      have htc_eq : lD.truncatedCount P ∅ =
          placeAverage (fun w : Place ℚ => min (lD.normalised P w) w.valueGroupStep) := by
        rw [lD.truncatedCount_eq_placeAverage]
        simp only [Finset.notMem_empty, not_false_eq_true, Set.ofPred_true, Set.indicator_univ]
      have havg_le : placeAverage (fun w : Place ℚ => min (lD.normalised P w) w.valueGroupStep) ≤
          placeAverage (S_pl.indicator Place.valueGroupStep) := by
        have hfin_lhs : (Function.support fun w : Place ℚ =>
            min (lD.normalised P w) w.valueGroupStep).Finite := by
          refine (hS_fin.union (Set.finite_range Place.infinite)).subset fun w hw => ?_
          cases w with
          | infinite v => exact Or.inr ⟨v, rfl⟩
          | finite v =>
            by_contra hnot
            have hw' : Place.finite v ∉ S_pl := fun h => hnot (Or.inl h)
            have h0 : min (lD.normalised P (Place.finite v)) (Place.finite v).valueGroupStep = 0 := by
              rw [hfin_zero v hw', min_eq_left (Place.finite v).valueGroupStep_nonneg]
            exact hw h0
        exact placeAverage_mono hpt_le hfin_lhs (hS_fin.subset Set.support_indicator_subset)
      have havg_eq : placeAverage (S_pl.indicator Place.valueGroupStep) =
          NumberField.truncatedCount
            {v : HeightOneSpectrum (𝓞 ℚ) | v.valuation ℚ (N : ℚ) ≠ 1 ∨ v.valuation ℚ (M : ℚ) ≠ 1} := by
        simpa [S_pl, Place.abs_finite_eq_one_iff] using
          placeAverage_indicator_valueGroupStep (K := ℚ) S_pl
      have htc_le : NumberField.truncatedCount
            {v : HeightOneSpectrum (𝓞 ℚ) | v.valuation ℚ (N : ℚ) ≠ 1 ∨ v.valuation ℚ (M : ℚ) ≠ 1} ≤
          Real.log ((N : ℕ) * radical M : ℕ) := by
        refine truncatedCount_le_log_of_p_dvd (mul_ne_zero N.ne_zero (Nat.radical_pos M).ne') ?_
        intro v hv
        rcases hv with hNv | hMv
        · have hNdvd : v.p ∣ (N : ℕ) := by
            by_contra hnd
            exact hNv (v.valuation_natCast_eq_one_iff.mpr hnd)
          exact dvd_mul_of_dvd_left hNdvd _
        · have hMdvd : v.p ∣ M := by
            by_contra hnd
            exact hMv (v.valuation_natCast_eq_one_iff.mpr hnd)
          exact dvd_mul_of_dvd_right
            ((dvd_radical_iff_of_irreducible v.prime_p hM_ne).mpr hMdvd) _
      calc lD.truncatedCount P ∅
          = placeAverage (fun w : Place ℚ => min (lD.normalised P w) w.valueGroupStep) := htc_eq
        _ ≤ placeAverage (S_pl.indicator Place.valueGroupStep) := havg_le
        _ = NumberField.truncatedCount
              {v : HeightOneSpectrum (𝓞 ℚ) | v.valuation ℚ (N : ℚ) ≠ 1 ∨ v.valuation ℚ (M : ℚ) ≠ 1} := havg_eq
        _ ≤ Real.log ((N : ℕ) * radical M : ℕ) := htc_le
        _ = Real.log (N : ℕ) + Real.log (radical M : ℕ) := by
            rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr N.ne_zero)
              (Nat.cast_ne_zero.mpr (Nat.radical_pos M).ne')]
    have hcomb : ((m : ℝ) - 1 - ε) * Real.log n ≤
        Real.log (radical M : ℕ) + C_log := by
      simp only [C_log]
      nlinarith
    simpa [M] using hcomb
  -- Absorb the finitely many exceptions `n ≤ B_exc` into a single positive constant `C`.
  let C_big : ℝ := max 1 (max (Real.exp C_log) ((max B_exc 1 : ℝ) ^ ((m : ℝ) - 1 - ε)))
  have hC_pos : 0 < C_big := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨C_big, hC_pos, fun n hn1 hfn => ?_⟩
  by_cases hgt : B_exc < n
  · have hlog := hmain_large n hn1 hgt hfn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrad_pos : (0 : ℝ) < ((radical (∏ i : Fin m, ((n : ℤ) + a i).natAbs) : ℕ) : ℝ) := by
      exact_mod_cast Nat.radical_pos _
    have hexp_le : (n : ℝ) ^ ((m : ℝ) - 1 - ε) ≤
        Real.exp C_log * ((radical (∏ i : Fin m, ((n : ℤ) + a i).natAbs) : ℕ) : ℝ) := by
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hn_pos _) (mul_pos (Real.exp_pos _) hrad_pos),
        Real.log_rpow hn_pos, Real.log_mul (Real.exp_ne_zero _) hrad_pos.ne', Real.log_exp]
      linarith
    exact hexp_le.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hrad_pos.le)
  · have hn_le : n ≤ B_exc := not_lt.mp hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrad_ge1 : (1 : ℝ) ≤ ((radical (∏ i : Fin m, ((n : ℤ) + a i).natAbs) : ℕ) : ℝ) := by
      exact_mod_cast Nat.radical_pos _
    have hpow_le : (n : ℝ) ^ ((m : ℝ) - 1 - ε) ≤ C_big := by
      by_cases hexp_nonneg : 0 ≤ (m : ℝ) - 1 - ε
      · calc (n : ℝ) ^ ((m : ℝ) - 1 - ε)
            ≤ (max B_exc 1 : ℝ) ^ ((m : ℝ) - 1 - ε) := by
              refine Real.rpow_le_rpow hn_pos.le ?_ hexp_nonneg
              exact le_trans (Nat.cast_le.mpr hn_le) (le_max_left _ _)
          _ ≤ C_big := (le_max_right _ _).trans (le_max_right _ _)
      · have h1 : (n : ℝ) ^ ((m : ℝ) - 1 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (le_of_not_ge hexp_nonneg)
        exact h1.trans (le_max_left _ _)
    calc (n : ℝ) ^ ((m : ℝ) - 1 - ε) ≤ C_big := hpow_le
      _ = C_big * 1 := (mul_one _).symm
      _ ≤ C_big * ((radical (∏ i : Fin m, ((n : ℤ) + a i).natAbs) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hrad_ge1 hC_pos.le

end PostAbcErdos
