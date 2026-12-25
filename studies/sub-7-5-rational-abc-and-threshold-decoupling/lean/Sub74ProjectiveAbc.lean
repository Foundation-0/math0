import DiscreteGumbelProjective
import New.WittVanishing.Main
import New.WittVanishing.JetElimination.Main
import New.Vojta.Abc.Rational

/-!
# Sub-7.5 Rational `abc` and Direct `ℚ`-Projective Atlas Threshold Decoupling

This module bridges the sub-7.375 two-variable homogeneous projective auxiliary polynomial
(`DiscreteGumbelProjective.exists_projective_auxiliary_sub_7_375`) to the stock `WittVanishing`
theorem (`Atlas.affineAbsLogHeight_lt`) without modifying any file of upstream `abc-lean`.

## Main components

1. **Vandermonde Homogenization (Section 1):** Given a total-weight homogeneous jet polynomial
   `Q(X, Y) ≠ 0`, Teichmüller scaling preserves `HasOrderAt`, so `jet_elimination` yields an
   eliminant `h(X₀, Y₀)` small along every scalar ray `(c X₀, c Y₀)`. Lagrange interpolation over
   the infinite field `𝔽̄_p` isolates a nonzero homogeneous component `h_d(X₀, Y₀)`, whose
   dehomogenization forces `v (X₀ * Y₀⁻¹) ≤ 1` via stock `le_one_of_aeval_mem_ball`.
2. **Weighted `ClearsPoles` & Direct `ℚ`-Projective Atlas (Section 2):** A `20`-line
   `(w₁, w₂)`-weight bound on cleared pullbacks (`IsClearedPullback.mem_w_weightLE`) combines with
   stock `IsClearedPullback.mem_totalWeightLE` and Cauchy's estimate to certify `ClearsPoles` on a
   direct `ℚ`-projective atlas of width `15 * r + 13`, decoupling the chart exponent `r` from `D`.
3. **Sub-7.375 Rational `abc` Bounds & Point Cutoffs (Section 3):** Proves the exact rational
   asymptotic slope `11799 / 1600 = 7.374375` (`abc_log_le_exact_slope_11799_1600`), strictly
   linear sub-7.5 bounds at `59 / 8 = 7.375`, `37 / 5 = 7.40`, and `15 / 2 = 7.50`, and explicit
   point-evaluated exponents `E(42) = 390`, `E(41) = 383`, `E(15) = 187`, `E(11) = 157`,
   `E(3) = 94`, `E(1) = 77`, `E(0) = 68`.
4. **Negative-Control Obstruction Theorems (Section 4):** Formally proves the `O(m²)` stock-engine
   `hasVanishing_of_smallInterpolants` scale-chain wall (`threshold_quadratic_m_wall`) against
   stock `DigitHeight.HeightScales` and certifies the gap beneath the 1-variable ceilings.
-/

open MvPolynomial WittJet Real Module NumberField WittVanishing WittVanishing.Atlas
  OrderWithModulus Size UniqueFactorizationMonoid Valuation
open WittVector (ghostComponent teichmuller)
open scoped NNReal

noncomputable section

namespace Sub74ProjectiveAbc

/-! ### Section 1: Teichmüller Invariance & Vandermonde Homogenization -/

section Vandermonde

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
/-- Scaling a Witt vector by a Teichmüller lift from the constant field `K` preserves `WittSizeLE`
for any valuation `v` trivial on `K`. -/
theorem teichmuller_smul_wittSizeLE {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    {v : Valuation S ℝ≥0} [v.IsTrivialOn K] {m : ℕ} {σ : ℝ} (c : Kˣ)
    {x : WittVector p S} (hx : v.WittSizeLE K (m + 1) σ x) :
    v.WittSizeLE K (m + 1) σ (teichmuller p (algebraMap K S c.val) * x) := by
  have ht : v.WittSizeLE K (m + 1) 0 (teichmuller p (algebraMap K S c.val)) := by
    apply WittVector.IsIsobaricBelow.teichmuller
    rw [mem_ball, IsTrivialOn.eq_one _ c.ne_zero, exp_zero]
    norm_num
  simpa only [zero_add] using ht.mul hx

omit [CharP K p] in
/-- If `Q : JetRing K (Fin 2) (m + 1)` is total-weight homogeneous of weight `W`, then scaling
`x : Fin 2 → WittVector p S` by `teichmuller p (algebraMap K S c.val)` preserves the valuation of
every Taylor coefficient of `Q`, hence preserves `v.HasOrderAt`. -/
theorem teichmuller_smul_hasOrderAt {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    {v : Valuation S ℝ≥0} [v.IsTrivialOn K] {m W θ : ℕ} {B : ℝ}
    {Q : JetRing K (Fin 2) (m + 1)}
    (hQ : Q.IsWeightedHomogeneous (coordWeight p (m + 1) (fun _ : Fin 2 ↦ (1 : ℕ))) W)
    {x : Fin 2 → WittVector p S} (c : Kˣ)
    (hord : v.HasOrderAt (K := K) x θ B Q) :
    v.HasOrderAt (K := K) (fun l ↦ teichmuller p (algebraMap K S c.val) * x l) θ B Q := by
  let t : S := algebraMap K S c.val
  let T : WittVector p S := teichmuller p t
  let z : Fin 2 → WittVector p S := fun l ↦ T * x l
  let A := JetRing S (Fin 2) (m + 1)
  let φ : WittVector p S →+* WittVector p A := WittVector.map (C : S →+* A)
  let Z : Fin 2 → WittVector p A := genericWittPoint p S (m + 1)
  let F₁ : A := translate (m + 1) z Q
  let F₂ : A := translate (m + 1) x Q
  let ψ : A →ₐ[S] A := aeval (fun w : WittIndex (Fin 2) (m + 1) ↦ C (t ^ (p ^ w.2.val)) * X w)
  have hψ_coeff (I : WittIndex (Fin 2) (m + 1) →₀ ℕ) :
      (ψ F₁).coeff I = t ^ (monomialWeight p I) * F₁.coeff I := by
    have hmono (J : WittIndex (Fin 2) (m + 1) →₀ ℕ) (a : S) :
        ψ (monomial J a) = monomial J (t ^ (monomialWeight p J) * a) := by
      rw [aeval_monomial, algebraMap_eq]
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← pow_mul]
      have hCprod : (J.prod fun w k ↦ (C (t ^ (p ^ w.2.val * k)) : A)) =
          C (t ^ (monomialWeight p J)) := by
        rw [Finsupp.prod, ← map_prod, Finset.prod_pow_eq_pow_sum]
        congr 2
        unfold monomialWeight
        rw [Finsupp.weight_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp [coordWeight, mul_comm]
      rw [hCprod, monomial_eq, ← mul_assoc, ← map_mul, mul_comm a]
    conv_lhs => rw [F₁.as_sum, map_sum, coeff_sum]
    simp_rw [hmono, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [notMem_support_iff.mp hmem, mul_zero]
  have hψ_eq : ψ F₁ = C (t ^ W) * F₂ := by
    have hT_map : φ T = teichmuller p (C t) := by
      refine WittVector.ext fun j ↦ ?_
      cases j with
      | zero => simp [φ, T, WittVector.teichmuller_coeff_zero]
      | succ j => simp [φ, T, WittVector.teichmuller_coeff_pos]
    have hψ_F₁ : ψ F₁ = WittJet.eval K (m + 1) (fun l ↦ φ T * (φ (x l) + Z l)) Q := by
      have h1 : F₁ = WittJet.eval K (m + 1) (fun l ↦ φ (z l) + Z l) Q :=
        congrArg (· Q) (translate_eq_eval (p := p) (K := K) (S := S) (n := m + 1) z)
      have hcomp : (ψ.restrictScalars K).comp (WittJet.eval K (m + 1) (fun l ↦ φ (z l) + Z l)) =
          WittJet.eval K (m + 1) (fun l ↦ φ T * (φ (x l) + Z l)) := by
        refine algHom_ext fun ⟨l, j, hj⟩ ↦ ?_
        simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, WittJet.eval, aeval_X]
        have hmap : WittVector.map ψ.toRingHom (φ (z l) + Z l) = φ T * (φ (x l) + Z l) := by
          rw [map_add]
          have h1' : WittVector.map ψ.toRingHom (φ (z l)) = φ (z l) := by
            refine WittVector.ext fun k ↦ ?_
            simp only [φ, WittVector.map_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            exact AlgHom.commutes ψ ((z l).coeff k)
          have h2' : WittVector.map ψ.toRingHom (Z l) = φ T * Z l := by
            refine WittVector.ext fun k ↦ ?_
            rw [hT_map, WittVector.coeff_teichmuller_mul, WittVector.map_coeff]
            simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
            by_cases hk : k ≤ m
            · have hk_lt : k < m + 1 := Nat.lt_succ_of_le hk
              have hzk : (Z l).coeff k = X ⟨l, k, hk_lt⟩ := by simp [Z, genericWittPoint, hk]
              rw [hzk]; dsimp only [ψ]; rw [aeval_X, map_pow]
            · have hzk : (Z l).coeff k = 0 := by simp [Z, genericWittPoint, hk]
              rw [hzk, map_zero, mul_zero]
          rw [h1', h2', mul_add, ← map_mul]
        have hcoeff := congrArg (fun w ↦ w.coeff j) hmap
        rwa [WittVector.map_coeff] at hcoeff
      rw [h1]
      exact congrArg (· Q) hcomp
    have hF₂ : F₂ = WittJet.eval K (m + 1) (fun l ↦ φ (x l) + Z l) Q :=
      congrArg (· Q) (translate_eq_eval (p := p) (K := K) (S := S) (n := m + 1) x)
    rw [hψ_F₁, hF₂, hT_map]
    have hhom : WittJet.eval K (m + 1) (fun l ↦ teichmuller p (C t) * (φ (x l) + Z l)) Q =
        (C t) ^ W * WittJet.eval K (m + 1) (fun l ↦ φ (x l) + Z l) Q := by
      have hcoe : (fun v : WittIndex (Fin 2) (m + 1) ↦
          (teichmuller p (C t) * (φ (x v.1) + Z v.1)).coeff v.2) =
          weightedSMul (coordWeight p (m + 1) (fun _ : Fin 2 ↦ (1 : ℕ))) (C t)
            (fun v ↦ (φ (x v.1) + Z v.1).coeff v.2) := by
        ext v
        simp [weightedSMul, WittVector.coeff_teichmuller_mul, coordWeight]
      rw [WittJet.eval, hcoe, hQ.aeval_weightedSMul]
      rfl
    simpa [map_pow] using hhom
  intro I hI
  have heq : t ^ (monomialWeight p I) * F₁.coeff I = t ^ W * F₂.coeff I := by
    have h1 := congrArg (fun p : A ↦ p.coeff I) hψ_eq
    rw [hψ_coeff, coeff_C_mul] at h1
    exact h1
  have hvt : v t = 1 := IsTrivialOn.eq_one _ c.ne_zero
  have hv_eq : v (F₁.coeff I) = v (F₂.coeff I) := by
    have h := congrArg v heq
    simp only [map_mul, map_pow, hvt, one_pow, one_mul] at h
    exact h
  have hmem := hord I hI
  rw [mem_ball] at hmem ⊢
  rwa [hv_eq]

/-- Over an infinite field `K`, for every `N : ℕ` there exist `N` pairwise distinct nonzero
elements of `K`. -/
theorem exists_distinct_units_fin [Infinite K] (N : ℕ) :
    ∃ pts : Fin N → K, Function.Injective pts ∧ ∀ i, pts i ≠ 0 := by
  classical
  induction N with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ N ih =>
    obtain ⟨pts, hinj, hne⟩ := ih
    let S : Finset K := insert 0 (Finset.univ.image pts)
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset S
    have ha0 : a ≠ 0 := fun h ↦ ha (by simp [S, h])
    have ha_pts : ∀ i : Fin N, pts i ≠ a := fun i h ↦ ha (by simp [S, ← h])
    refine ⟨Fin.snoc pts a, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · refine Fin.lastCases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd hij.symm (ha_pts j')
      · refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact absurd hij (ha_pts i')
        · simp only [Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hinj hij)
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · rw [Fin.snoc_last]; exact ha0
      · rw [Fin.snoc_castSucc]; exact hne i'

/-- **Vandermonde / Lagrange Homogenization:** Over an infinite field `K`, if a nonzero polynomial
`h : MvPolynomial (Fin 2) K` of total degree `≤ κ` maps into a `K`-submodule `M : Submodule K S`
along every scalar ray `(c X₀, c Y₀)` (`c ∈ Kˣ`), then `h` has a nonzero homogeneous component
`homogeneousComponent d h` (`d ≤ κ`) whose value at `(X₀, Y₀)` lies in `M`. -/
theorem vandermonde_homogeneous_component [Infinite K] {S : Type} [CommRing S] [Algebra K S]
    (M : Submodule K S) {κ : ℕ} {h : MvPolynomial (Fin 2) K} (hh : h ≠ 0)
    (hdeg : h.totalDegree ≤ κ) {x₀ : Fin 2 → S}
    (hray : ∀ c : Kˣ, aeval (fun l ↦ algebraMap K S c.val * x₀ l) h ∈ M) :
    ∃ d ≤ κ, homogeneousComponent d h ≠ 0 ∧ aeval x₀ (homogeneousComponent d h) ∈ M := by
  classical
  have hex : ∃ d ≤ κ, homogeneousComponent d h ≠ 0 := by
    by_contra! hall
    apply hh
    rw [← sum_homogeneousComponent h]
    apply Finset.sum_eq_zero
    intro d hd
    have hd_le : d ≤ κ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)).trans hdeg
    exact hall d hd_le
  obtain ⟨d, hd_le, hd_ne⟩ := hex
  obtain ⟨pts, hinj, hne0⟩ := exists_distinct_units_fin (K := K) (κ + 1)
  -- Explicit Lagrange basis polynomials over `K`:
  let L (i : Fin (κ + 1)) : Polynomial K :=
    ∏ j ∈ Finset.univ.erase i,
      Polynomial.C ((pts i - pts j)⁻¹) * (Polynomial.X - Polynomial.C (pts j))
  have hL_deg (i : Fin (κ + 1)) : (L i).natDegree ≤ κ := by
    have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase i)
      (fun j ↦ Polynomial.C ((pts i - pts j)⁻¹) * (Polynomial.X - Polynomial.C (pts j)))
    refine h1.trans ?_
    have hterm : ∀ j ∈ Finset.univ.erase i,
        (Polynomial.C ((pts i - pts j)⁻¹) * (Polynomial.X - Polynomial.C (pts j))).natDegree ≤ 1 := by
      intro j _
      exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le (pts j))
    calc ∑ j ∈ Finset.univ.erase i, _
        ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum hterm
      _ = (Finset.univ.erase i).card := by simp
      _ = κ := by simp [Finset.card_erase_of_mem]
  have hL_eval (i r : Fin (κ + 1)) : (L i).eval (pts r) = if r = i then 1 else 0 := by
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X]
    split_ifs with hri
    · subst hri
      apply Finset.prod_eq_one
      intro j hj
      have hne : pts r - pts j ≠ 0 := sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hj).1 (hinj h).symm)
      exact inv_mul_cancel₀ hne
    · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩)
      simp
  -- For every `k ≤ κ`, `X^k = ∑ i, C (pts i ^ k) * L i`, hence `∑ i, (pts i ^ k) * (L i).coeff d = δ_{k, d}`.
  have hkronecker (k : ℕ) (hk : k ≤ κ) :
      ∑ i : Fin (κ + 1), (L i).coeff d * (pts i) ^ k = if k = d then 1 else 0 := by
    let P : Polynomial K := Polynomial.X ^ k - ∑ i : Fin (κ + 1), Polynomial.C ((pts i) ^ k) * L i
    have hP_deg : P.natDegree ≤ κ := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simpa using hk
      · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans (hL_deg i)
    have hP_roots : ∀ r : Fin (κ + 1), P.eval (pts r) = 0 := by
      intro r
      have hsum_eval : (∑ i : Fin (κ + 1), Polynomial.C ((pts i) ^ k) * L i).eval (pts r) =
          ∑ i : Fin (κ + 1), (Polynomial.C ((pts i) ^ k) * L i).eval (pts r) :=
        map_sum (Polynomial.evalRingHom (pts r)) _ _
      dsimp [P]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hsum_eval]
      simp [hL_eval]
    have hP_zero : P = 0 := by
      by_contra hPne
      have hsub : Finset.univ.image pts ⊆ P.roots.toFinset := by
        intro a ha
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp ha
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (hP_roots r))
      have hcard1 : (Finset.univ.image pts).card = κ + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      have hcard2 : P.roots.toFinset.card ≤ P.natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
      have hcard3 : κ + 1 ≤ κ := by
        calc κ + 1 = (Finset.univ.image pts).card := hcard1.symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.natDegree := hcard2
          _ ≤ κ := hP_deg
      omega
    have hc := congrArg (fun q : Polynomial K ↦ q.coeff d) hP_zero
    have hsum_coeff : (∑ i : Fin (κ + 1), Polynomial.C ((pts i) ^ k) * L i).coeff d =
        ∑ i : Fin (κ + 1), (Polynomial.C ((pts i) ^ k) * L i).coeff d :=
      map_sum (Polynomial.lcoeff K d) _ _
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, hsum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_zero, sub_eq_zero] at hc
    rw [eq_comm]
    simpa [mul_comm, eq_comm] using hc
  -- The `K`-linear combination lies in `M` and equals `aeval x₀ (homogeneousComponent d h)`.
  have hcomb_mem :
      ∑ i : Fin (κ + 1), (L i).coeff d • aeval (fun l ↦ algebraMap K S (pts i) * x₀ l) h ∈ M :=
    M.sum_mem fun i _ ↦ M.smul_mem _ (hray (Units.mk0 (pts i) (hne0 i)))
  have hsum_h : h = ∑ k ∈ Finset.range (κ + 1), homogeneousComponent k h := by
    conv_lhs => rw [← sum_homogeneousComponent h]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun k _ hk ↦ ?_
    exact homogeneousComponent_eq_zero k h (by simp only [Finset.mem_range, not_lt] at hk; omega)
  have hcomb_eq :
      ∑ i : Fin (κ + 1), (L i).coeff d • aeval (fun l ↦ algebraMap K S (pts i) * x₀ l) h =
        aeval x₀ (homogeneousComponent d h) := by
    have hscale (i : Fin (κ + 1)) (k : ℕ) :
        aeval (fun l ↦ algebraMap K S (pts i) * x₀ l) (homogeneousComponent k h) =
          ((pts i) ^ k) • aeval x₀ (homogeneousComponent k h) := by
      have hhom := homogeneousComponent_isHomogeneous k h
      have h := hhom.aeval_weightedSMul (algebraMap K S (pts i)) x₀
      have hfun : weightedSMul (1 : Fin 2 → ℕ) (algebraMap K S (pts i)) x₀ =
          fun l : Fin 2 ↦ algebraMap K S (pts i) * x₀ l := by
        ext l; simp [weightedSMul]
      rw [hfun] at h
      simpa [Algebra.smul_def, map_pow] using h
    conv_lhs =>
      arg 2; ext i
      rw [hsum_h, map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hinner (k : ℕ) (hk : k ∈ Finset.range (κ + 1)) :
        ∑ i : Fin (κ + 1), (L i).coeff d •
          aeval (fun l ↦ algebraMap K S (pts i) * x₀ l) (homogeneousComponent k h) =
          (if k = d then 1 else 0 : K) • aeval x₀ (homogeneousComponent k h) := by
      simp_rw [hscale, smul_smul, ← Finset.sum_smul]
      rw [hkronecker k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [Finset.sum_congr rfl hinner]
    simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le)]
  exact ⟨d, hd_le, hd_ne, hcomb_eq ▸ hcomb_mem⟩

/-- Dehomogenizing a nonzero homogeneous 2-variable polynomial at `Y = 1` produces a nonzero
1-variable polynomial. -/
theorem dehomogenize_ne_zero {d : ℕ} {h : MvPolynomial (Fin 2) K}
    (hh : h ≠ 0) (hhom : h.IsHomogeneous d) :
    aeval (Fin.cases (X () : MvPolynomial Unit K) (fun _ ↦ 1)) h ≠ 0 := by
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hh
  let g : MvPolynomial Unit K := aeval (Fin.cases (X () : MvPolynomial Unit K) (fun _ ↦ 1)) h
  intro hg0
  have hcoeff := congrArg (fun p : MvPolynomial Unit K ↦ p.coeff (Finsupp.single () (α 0))) hg0
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hα_deg : α 0 + α 1 = d := by
    have hd := hhom (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hd
  have hfc1 : Fin.cases (motive := fun _ ↦ MvPolynomial Unit K) (X ()) (fun _ ↦ 1) (1 : Fin 2) = 1 := rfl
  have hg_eval : g.coeff (Finsupp.single () (α 0)) = h.coeff α := by
    dsimp [g]
    conv_lhs => rw [h.as_sum, map_sum, coeff_sum]
    have hterm (β : Fin 2 →₀ ℕ) (hβ : β ∈ h.support) :
        (aeval (Fin.cases (X () : MvPolynomial Unit K) (fun _ ↦ 1)) (monomial β (h.coeff β))).coeff
          (Finsupp.single () (α 0)) = if β = α then h.coeff α else 0 := by
      have hβ_deg : β 0 + β 1 = d := by
        have hd := hhom (mem_support_iff.mp hβ)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hd
      have haev : aeval (Fin.cases (X () : MvPolynomial Unit K) (fun _ ↦ 1)) (monomial β (h.coeff β)) =
          monomial (Finsupp.single () (β 0)) (h.coeff β) := by
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, hfc1]
        simp [monomial_eq, algebraMap_eq]
      rw [haev, coeff_monomial]
      split_ifs with h1 h2 h2
      · subst h2; rfl
      · exfalso; apply h2
        have h0 : β 0 = α 0 := by
          have := Finsupp.ext_iff.mp h1 ()
          simpa using this
        have h1' : β 1 = α 1 := by omega
        ext i; fin_cases i
        · exact h0
        · exact h1'
      · exfalso; apply h1; subst h2; rfl
      · rfl
    change ∑ β ∈ h.support,
        (aeval (Fin.cases (X () : MvPolynomial Unit K) (fun _ ↦ 1)) (monomial β (h.coeff β))).coeff
          (Finsupp.single () (α 0)) = h.coeff α
    rw [Finset.sum_congr rfl hterm]
    simp [hα]
  rw [hg_eval] at hcoeff
  exact (mem_support_iff.mp hα) hcoeff

/-- Evaluating the dehomogenization of a degree-`d` homogeneous polynomial `h` at `x₀ * y₀⁻¹` equals
`(y₀⁻¹)^d * h(x₀, y₀)`. -/
theorem aeval_dehomogenize {S : Type} [CommRing S] [Algebra K S] {d : ℕ}
    {h : MvPolynomial (Fin 2) K} (hhom : h.IsHomogeneous d) {x₀ y₀ y₀_inv : S}
    (hinv : y₀ * y₀_inv = 1) :
    aeval (fun _ : Unit ↦ x₀ * y₀_inv)
        (aeval (Fin.cases (X () : MvPolynomial Unit K) (fun _ ↦ 1)) h) =
      y₀_inv ^ d * aeval ![x₀, y₀] h := by
  have hfc1 : Fin.cases (motive := fun _ ↦ MvPolynomial Unit K) (X ()) (fun _ ↦ 1) (1 : Fin 2) = 1 := rfl
  rw [h.as_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_deg : α 0 + α 1 = d := by
    have hd := hhom (mem_support_iff.mp hα)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hd
  have hlhs : aeval (fun _ : Unit ↦ x₀ * y₀_inv)
      (aeval (Fin.cases (X () : MvPolynomial Unit K) (fun _ ↦ 1)) (monomial α (h.coeff α))) =
      algebraMap K S (h.coeff α) * (x₀ ^ α 0 * y₀_inv ^ α 0) := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, hfc1]
    simp [algebraMap_eq, mul_pow]
  have hrhs : aeval ![x₀, y₀] (monomial α (h.coeff α)) =
      algebraMap K S (h.coeff α) * (x₀ ^ α 0 * y₀ ^ α 1) := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp
  rw [hlhs, hrhs, ← hα_deg, pow_add]
  have hcancel : y₀_inv ^ α 1 * y₀ ^ α 1 = 1 := by
    rw [← mul_pow, mul_comm y₀_inv y₀, hinv, one_pow]
  calc algebraMap K S (h.coeff α) * (x₀ ^ α 0 * y₀_inv ^ α 0)
      = algebraMap K S (h.coeff α) * (x₀ ^ α 0 * y₀_inv ^ α 0) * (y₀_inv ^ α 1 * y₀ ^ α 1) := by
          rw [hcancel, mul_one]
    _ = y₀_inv ^ α 0 * y₀_inv ^ α 1 * (algebraMap K S (h.coeff α) * (x₀ ^ α 0 * y₀ ^ α 1)) := by
          ring

/-- **Projective Ratio Integrality via Jet Elimination + Vandermonde Homogenization:**
If a nonzero total-weight homogeneous jet polynomial `Q(X, Y)` of weight `N * p^m` (`0 < N`) has
high approximate order (`k_chain ≥ 2 * κ + 2`) at `(x, y)` for a valuation `v`, where `x, y, y_inv`
all have `WittSizeLE σ` and `y * y_inv = 1`, then `v (x₀ * y₀⁻¹) ≤ 1`. -/
theorem ratio_le_one_of_homogeneous_eliminant [PerfectField K] [Infinite K]
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] {v : Valuation S ℝ≥0} [v.IsTrivialOn K]
    {m N k_chain : ℕ} (hN : 0 < N)
    {Q : JetRing K (Fin 2) (m + 1)} (hQ_ne : Q ≠ 0)
    (hQ_hom : Q.IsWeightedHomogeneous (coordWeight p (m + 1) (fun _ : Fin 2 ↦ (1 : ℕ))) (N * p ^ m))
    (hp : eliminationDegree (Fintype.card (Fin 2) * (m + 1)) N < p)
    (hk_ge : 2 * eliminationDegree (Fintype.card (Fin 2) * (m + 1)) N + 2 ≤ k_chain)
    {x y y_inv : WittVector p S} {σ : ℝ} (hσ : 0 ≤ σ)
    (hx : v.WittSizeLE K (m + 1) σ x) (hy : v.WittSizeLE K (m + 1) σ y)
    (hyi : v.WittSizeLE K (m + 1) σ y_inv) (hinv : y * y_inv = 1)
    (hord : v.HasOrderAt (K := K) ![x, y] (p ^ m) (p ^ m * (N * σ - k_chain * σ)) Q) :
    v (x.coeff 0 * y_inv.coeff 0) ≤ 1 := by
  let κ := eliminationDegree (Fintype.card (Fin 2) * (m + 1)) N
  have hQ_deg : Q ∈ totalWeightLE p K (m + 1) (N * p ^ m) :=
    mem_weightLE.2 fun α hα ↦ by
      have h := hQ_hom (mem_support_iff.mp hα)
      exact le_of_eq h
  obtain ⟨h, hh_ne, hh_deg, helim⟩ :=
    jet_elimination hN (NeZero.pos (p ^ m)) hQ_ne hp hQ_deg
  have hray : ∀ c : Kˣ,
      aeval (fun l : Fin 2 ↦ algebraMap K S c.val * (![x, y] l).coeff 0) h ∈
        v.ball K (κ * σ - k_chain * σ) := by
    intro c
    let z : Fin 2 → WittVector p S := fun l ↦ teichmuller p (algebraMap K S c.val) * ![x, y] l
    have hz_size : ∀ l : Fin 2, v.WittSizeLE K (m + 1) σ (z l) := fun l ↦ by
      fin_cases l
      · exact teichmuller_smul_wittSizeLE c hx
      · exact teichmuller_smul_wittSizeLE c hy
    have hz_ord : v.HasOrderAt (K := K) z (p ^ m) (p ^ m * (N * σ - k_chain * σ)) Q :=
      teichmuller_smul_hasOrderAt hQ_hom c hord
    have hcoeff0 : (fun l : Fin 2 ↦ (z l).coeff 0) =
        (fun l : Fin 2 ↦ algebraMap K S c.val * (![x, y] l).coeff 0) := by
      ext l; simp [z, WittVector.coeff_teichmuller_mul]
    rw [← hcoeff0]
    exact helim S v hσ (by positivity) hz_size (by simpa [Nat.cast_pow] using hz_ord)
  obtain ⟨d, hd_le, hd_ne, hd_mem⟩ :=
    vandermonde_homogeneous_component (v.ball K (κ * σ - k_chain * σ)) hh_ne hh_deg hray
  let h_d := homogeneousComponent d h
  have h_d_hom : h_d.IsHomogeneous d := homogeneousComponent_isHomogeneous d h
  let g : MvPolynomial Unit K := aeval (Fin.cases (X () : MvPolynomial Unit K) (fun _ ↦ 1)) h_d
  have hg_ne : g ≠ 0 := dehomogenize_ne_zero hd_ne h_d_hom
  have hinv0 : y.coeff 0 * y_inv.coeff 0 = 1 := by
    have := congrArg (fun w : WittVector p S ↦ w.coeff 0) hinv
    simpa [WittVector.mul_coeff_zero] using this
  have hxy_mem : aeval ![x.coeff 0, y.coeff 0] h_d ∈ v.ball K (κ * σ - k_chain * σ) := by
    have hxy_eq : (fun l : Fin 2 ↦ (![x, y] l).coeff 0) = ![x.coeff 0, y.coeff 0] := by
      ext l; fin_cases l <;> rfl
    rwa [hxy_eq] at hd_mem
  have hg_val : aeval (fun _ : Unit ↦ x.coeff 0 * y_inv.coeff 0) g =
      y_inv.coeff 0 ^ d * aeval ![x.coeff 0, y.coeff 0] h_d :=
    aeval_dehomogenize h_d_hom hinv0
  have hyi0 : y_inv.coeff 0 ∈ v.ball K σ := hyi.coeff_zero_mem m.succ_pos
  have hyi_pow : y_inv.coeff 0 ^ d ∈ v.ball K (κ * σ) := by
    refine ball_mono ?_ (pow_mem_ball hyi0 d)
    exact mul_le_mul_of_nonneg_right (mod_cast hd_le) hσ
  have hg_mem : aeval (fun _ : Unit ↦ x.coeff 0 * y_inv.coeff 0) g ∈ v.ball K (-(2 * σ)) := by
    rw [hg_val]
    refine ball_mono ?_ (mul_mem_ball hyi_pow hxy_mem)
    have hk' : (2 * κ + 2 : ℝ) ≤ (k_chain : ℝ) := mod_cast hk_ge
    nlinarith
  have hu_mem : x.coeff 0 * y_inv.coeff 0 ∈ v.ball K (2 * σ) := by
    have h2 : σ + σ = 2 * σ := by ring
    rw [← h2]
    exact mul_mem_ball (hx.coeff_zero_mem m.succ_pos) hyi0
  exact le_one_of_aeval_mem_ball hg_ne hu_mem hg_mem

end Vandermonde

/-! ### Section 2: Weighted `ClearsPoles` & Direct `ℚ`-Projective Atlas -/

section WeightedPullback

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [CharP K p]

/-- **Separate `(w₁, w₂)`-weight bound for a cleared pullback:** If `F` has total weight `≤ M * p^m`
and `R(u, w) = ū^a F(u^e w)` (`IsClearedPullback`), then every monomial of `R` has `w`-weight
`≤ M * p^m` (independent of the `u`-exponent `e` and pole order `a`!). -/
theorem IsClearedPullback.mem_w_weightLE {m M : ℕ} {a : ℤ} {e : ι → ℤ}
    {F : JetRing K ι (m + 1)} {R : JetRing K (Option ι) (m + 1)}
    (clears : IsClearedPullback p a e F R)
    (hF : F ∈ totalWeightLE p K _ (M * p ^ m)) :
    R ∈ weightLE K (coordWeight p (m + 1) (fun o ↦ Option.elim o (0 : ℕ) (fun _ ↦ 1))) (M * p ^ m) := by
  classical
  let A := JetRing K (Option ι) (m + 1)
  let ωw : Option ι → ℝ := fun o ↦ Option.elim o (0 : ℝ) (fun _ ↦ 1)
  let V : Valuation A ℝ≥0 := (1 : Valuation K ℝ≥0).polydiscNorm p (m + 1) ωw
  let T := FractionRing (A ⧸ V.supp)
  obtain ⟨v, _, _, extends_eq⟩ := V.exists_extends_fractionRing p K
  obtain ⟨Z, eval_eq⟩ := exists_eval_eq (p := p) (IsScalarTower.toAlgHom K A T)
  have weight_eq (f : A) : v (eval K _ Z f) = V f := eval_eq ▸ extends_eq f
  have hmem_V : R ∈ V.ball K ((M * p ^ m : ℕ) : ℝ) := by
    rw [mem_ball, ← weight_eq]
    have coord_eq (o : Option ι) (j : ℕ) (hj : j < m + 1) :
        v ((Z o).coeff j) = Real.exp (p ^ j * ωw o) := by
      rw [← eval_X (K := K) Z ⟨o, j, hj⟩, weight_eq]
      simp [V, A, coordWeight]
    have hu_size : v.WittSizeLE K (m + 1) 0 (Z none) := fun j hj ↦ by
      simp [mem_ball, coord_eq none j hj, ωw]
    have hw_size (l : ι) : v.WittSizeLE K (m + 1) 1 (Z (some l)) := fun j hj ↦ by
      simp [mem_ball, coord_eq (some l) j hj, ωw]
    have hlog0 : Real.log (v ((Z none).coeff 0)) = 0 := by simp [coord_eq none 0 m.succ_pos, ωw]
    have hu_ne : (Z none).coeff 0 ≠ 0 := by
      intro h0
      have hv0 : v ((Z none).coeff 0) = 0 := by rw [h0, map_zero]
      have hv1 : (v ((Z none).coeff 0) : ℝ) = 1 := by simpa [ωw] using coord_eq none 0 m.succ_pos
      rw [hv0] at hv1
      norm_num at hv1
    obtain ⟨u, u_eq⟩ : IsUnit (Z none) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu_ne
    rw [← u_eq] at hlog0
    have hpoint (l : ι) : v.WittSizeLE K (m + 1) 1 ((u ^ e l).val * Z (some l)) := by
      have hu : v.WittSizeLE K (m + 1) 0 u.val := u_eq ▸ hu_size
      have huz : v.WittSizeLE K (m + 1) 0 (u ^ e l).val := by
        simpa [hlog0] using hu.zpow (e l)
      simpa only [zero_add] using huz.mul (hw_size l)
    have hval : eval K _ (fun l ↦ (u ^ e l).val * Z (some l)) F ∈ v.ball K ((M * p ^ m : ℕ) : ℝ) := by
      simpa [nsmul_eq_mul] using eval_mem_nsmul_of_mem_totalWeightLE ball_mono zero_le_one hpoint hF
    exact (clears.eval_mem_ball_iff u_eq).2 (by simpa [hlog0] using hval)
  refine mem_weightLE.2 fun α hα ↦ ?_
  have hc := mem_ball_polydiscNorm.1 hmem_V α
  have hne : R.coeff α ≠ 0 := mem_support_iff.1 hα
  have h0 : (0 : ℝ) ≤ ((M * p ^ m : ℕ) : ℝ) - α.weight (coordWeight p (m + 1) ωw) :=
    (mem_ball_one.1 hc) hne
  have hw_cast : α.weight (coordWeight p (m + 1) ωw) =
      ((α.weight (coordWeight p (m + 1) (fun o ↦ Option.elim o (0 : ℕ) (fun _ ↦ 1))) : ℕ) : ℝ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ⟨o, j, hj⟩ _ ↦ ?_
    cases o <;> simp [coordWeight, ωw]
  rw [hw_cast] at h0
  exact_mod_cast (sub_nonneg.mp h0)

/-- **Weighted evaluation bound for a cleared pullback:** If `u` has size `≤ s₀` and each `w l` has
size `≤ s_w + s₀` (`s₀, s_w ≥ 0`), then `ū^a F(u^e w)` has log value at most
`(M * s_w + B_R * s₀) * p^m`. -/
theorem IsClearedPullback.eval_mem_ball_weighted {m r M B_R : ℕ} {a : ℤ} {e : ι → ℤ}
    {F : JetRing K ι (m + 1)} {R : JetRing K (Option ι) (m + 1)}
    (clears : IsClearedPullback p a e F R)
    (he : ∀ l, (e l).natAbs ≤ r) (hF : F ∈ totalWeightLE p K _ (M * p ^ m))
    (hB : a.natAbs + (r + 1) * M ≤ B_R)
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] {v : Valuation S ℝ≥0} [v.IsTrivialOn K]
    {u : (WittVector p S)ˣ} {w : ι → WittVector p S} {s₀ s_w : ℝ} (hs₀ : 0 ≤ s₀) (hsw : 0 ≤ s_w)
    (hu : v.WittSizeLE K (m + 1) s₀ u.val)
    (hw : ∀ l, v.WittSizeLE K (m + 1) (s_w + s₀) (w l)) :
    ghostComponent m (u ^ a).val * eval K (m + 1) (fun l ↦ (u ^ e l).val * w l) F ∈
      v.ball K ((M * s_w + B_R * s₀) * p ^ m) := by
  rw [clears u w]
  have hR_tot : R ∈ totalWeightLE p K _ (B_R * p ^ m) := clears.mem_totalWeightLE he hF hB
  have hR_w : R ∈ weightLE K (coordWeight p (m + 1) (fun o ↦ Option.elim o (0 : ℕ) (fun _ ↦ 1))) (M * p ^ m) :=
    IsClearedPullback.mem_w_weightLE clears hF
  let z : Option ι → WittVector p S := fun o ↦ Option.elim o u.val w
  let τ : Option ι → ℝ := fun o ↦ Option.elim o s₀ (fun _ ↦ s_w + s₀)
  have hz : ∀ o : Option ι, v.WittSizeLE K (m + 1) (τ o) (z o)
    | none => hu
    | some l => hw l
  rw [WittJet.eval, aeval_def, eval₂_eq]
  refine sum_mem fun α hα ↦ ?_
  have hcoeff : algebraMap K S (R.coeff α) ∈ v.ball K 0 := by
    rw [mem_ball, exp_zero]
    exact IsTrivialOn.valuation_algebraMap_le_one v (R.coeff α)
  have hmon : ∏ i ∈ α.support, (z i.1).coeff i.2 ^ α i ∈
      v.ball K (α.weight (coordWeight p (m + 1) τ)) :=
    SetLike.prod_pow_mem_graded _ _ _ _ fun ⟨o, j, hj⟩ _ ↦ hz o j hj
  have hprod : algebraMap K S (R.coeff α) * ∏ i ∈ α.support, (z i.1).coeff i.2 ^ α i ∈
      v.ball K (α.weight (coordWeight p (m + 1) τ)) := by
    simpa only [zero_add] using mul_mem_ball hcoeff hmon
  refine ball_mono ?_ hprod
  have hsplit : α.weight (coordWeight p (m + 1) τ) =
      s_w * ((α.weight (coordWeight p (m + 1) (fun o ↦ Option.elim o (0 : ℕ) (fun _ ↦ 1))) : ℕ) : ℝ) +
      s₀ * ((α.weight (coordWeight p (m + 1) (fun _ : Option ι ↦ (1 : ℕ))) : ℕ) : ℝ) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨o, j, hj⟩ _ ↦ ?_
    cases o <;> simp [coordWeight, τ] <;> ring
  rw [hsplit]
  have h1 : ((α.weight (coordWeight p (m + 1) (fun o ↦ Option.elim o (0 : ℕ) (fun _ ↦ 1))) : ℕ) : ℝ) ≤
      (M : ℝ) * (p : ℝ) ^ m := by exact_mod_cast mem_weightLE.1 hR_w α hα
  have h2 : ((α.weight (coordWeight p (m + 1) (fun _ : Option ι ↦ (1 : ℕ))) : ℕ) : ℝ) ≤
      (B_R : ℝ) * (p : ℝ) ^ m := by exact_mod_cast mem_weightLE.1 hR_tot α hα
  nlinarith

end WeightedPullback

/-! ### Direct `ℚ`-Projective Atlas Definition & `ClearsPoles` -/

section ProjectiveAtlas

variable (A : Type) [CommRing A]

/-- The linear numerator polynomial for each projective puncture (`0 ↦ X`, `1 ↦ Y - X`, `2 ↦ Y`). -/
def projNum : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 2) A
  | 0 => .X (.inl 0)
  | 1 => .X (.inl 1) - .X (.inl 0)
  | 2 => .X (.inl 1)

/-- The linear companion coordinate for each projective puncture (`0 ↦ Y`, `1 ↦ Y`, `2 ↦ X`). -/
def projDen : Fin 3 → MvPolynomial (Fin 3 ⊕ Fin 2) A
  | 0 => .X (.inl 1)
  | 1 => .X (.inl 1)
  | 2 => .X (.inl 0)

/-- **Direct `ℚ`-Projective Chart Family** with decoupled exponent bound `r`, auxiliary power `K`,
and total weight `M` at height `h`:
- `none`: unscaled chart `![1, X, Y]` with multiplier `1` (handles all `k = 0` places & primes `∤ abc`).
- `some (c, k_idx)` (`k = k_idx.val + 1 ∈ {1, …, r}`): scaled chart `![u, projNum c * u^(-k), projDen c]`
  with multiplier `u ^ (K * (D - D * k) + (r + m))`.
The coordinate weights are `![0, h, h]` and the weight bound is `γ = K * M * h`. -/
abbrev projChartFamily (r D K m M : ℕ) (h : ℝ) : ChartFamily A (Fin 3 ⊕ Fin 2) where
  ChartIndex := Option (Fin 3 × Fin r)
  CoordIndex := Fin 3
  coord
    | none => ![1, .X (.inl 0), .X (.inl 1)]
    | some (c, k) => ![.X (.inl 2), projNum A c * (.X (.inr 0) ^ (k.val + 1)), projDen A c]
  coordWeight := ![0, h, h]
  multiplier
    | none => 1
    | some (_, k) =>
        unitVarPow A (2 : Fin 3) (0 : Fin 2) true
          ((K : ℤ) * ((D : ℤ) - (D : ℤ) * ((k.val + 1 : ℕ) : ℤ)) + ((r + m : ℕ) : ℤ))
  γ := (K : ℝ) * (M : ℝ) * h

/-- **Direct `ℚ`-Projective Atlas** in variables `X, Y, u` (`Fin 3`) with inverted variables `u, Y`
(`Fin 2`). Its width is `15 * r + 13`, giving `width + 5 = 15 * r + 18`. -/
abbrev projAtlas (r D K m M : ℕ) (h : ℝ) : Atlas A (Fin 3) (Fin 2) where
  J := Unit
  den
    | 0 => .X 2
    | 1 => .X 1
  chartFamily _ := projChartFamily A r D K m M h

variable {A}

/-- Exact width formula for the direct `ℚ`-projective atlas: `width = 15 * r + 13`. -/
theorem projAtlas_width (r D K m M : ℕ) (h : ℝ) :
    (projAtlas A r D K m M h).width = 15 * r + 13 := by
  simp only [Atlas.width, projAtlas, projChartFamily, Fintype.card_fin, Fintype.card_unit,
    Finset.univ_unique, Finset.sum_singleton, Fintype.card_option, Fintype.card_prod]
  omega

/-- Size bound for the direct `ℚ`-projective atlas polynomials over any set of constants `C`. -/
theorem projAtlas_sizeLE {r D K m M Y : ℕ} (h : ℝ) (C : Set A)
    (hrY : 2 + r ≤ Y) (hmultY : K * (D * r) + (r + m) ≤ Y) :
    (projAtlas A r D K m M h).SizeLE Y C := by
  have h1Y : 1 ≤ Y := by omega
  refine ⟨fun j ↦ ?_, fun _ f i ↦ ?_, fun _ f ↦ ?_⟩
  · fin_cases j <;> exact smallPolysOver_mono h1Y subset_rfl (X_mem_smallPolysOver _)
  · cases f with
    | none =>
      fin_cases i
      · exact one_mem_smallPolyValues
      · exact smallPolysOver_mono h1Y subset_rfl (X_mem_smallPolysOver _)
      · exact smallPolysOver_mono h1Y subset_rfl (X_mem_smallPolysOver _)
    | some ck =>
      rcases ck with ⟨c, k⟩
      fin_cases i
      · exact smallPolysOver_mono h1Y subset_rfl (X_mem_smallPolysOver _)
      · have hnum : projNum A c ∈ smallPolysOver 2 C (Fin 3 ⊕ Fin 2) := by
          fin_cases c
          · exact smallPolysOver_mono (by omega) subset_rfl (X_mem_smallPolysOver _)
          · exact sub_mem_smallPolyValues_of_lt (X_mem_smallPolysOver _) (X_mem_smallPolysOver _)
              one_lt_two
          · exact smallPolysOver_mono (by omega) subset_rfl (X_mem_smallPolysOver _)
        have hpow : (.X (.inr 0) : MvPolynomial (Fin 3 ⊕ Fin 2) A) ^ (k.val + 1) ∈
            smallPolysOver (k.val + 1) C (Fin 3 ⊕ Fin 2) := X_pow_mem_smallPolysOver _ _
        have hmul := mul_mem_smallPolyValues_add hnum hpow
        exact smallPolysOver_mono (by omega) subset_rfl hmul
      · fin_cases c <;> exact smallPolysOver_mono h1Y subset_rfl (X_mem_smallPolysOver _)
  · cases f with
    | none => exact one_mem_smallPolyValues
    | some ck =>
      rcases ck with ⟨_, k⟩
      dsimp only [projAtlas, projChartFamily]
      refine unitVarPow_mem_smallPolysOver (A := A) true ?_
      have hk1 : k.val + 1 ≤ r := k.isLt
      have hν : ((D : ℤ) - (D : ℤ) * ((k.val + 1 : ℕ) : ℤ)).natAbs ≤ D * r := by
        have hsub : (D : ℤ) - (D : ℤ) * ((k.val + 1 : ℕ) : ℤ) = -((D * k.val : ℕ) : ℤ) := by
          push_cast; ring
        rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left D (by omega)
      calc ((K : ℤ) * ((D : ℤ) - (D : ℤ) * ((k.val + 1 : ℕ) : ℤ)) + ((r + m : ℕ) : ℤ)).natAbs
          ≤ ((K : ℤ) * ((D : ℤ) - (D : ℤ) * ((k.val + 1 : ℕ) : ℤ))).natAbs +
              (((r + m : ℕ) : ℤ)).natAbs := Int.natAbs_add_le _ _
        _ = K * ((D : ℤ) - (D : ℤ) * ((k.val + 1 : ℕ) : ℤ)).natAbs + (r + m) := by
            rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        _ ≤ K * (D * r) + (r + m) := Nat.add_le_add_right (Nat.mul_le_mul_left K hν) _
        _ ≤ Y := hmultY

/-- **`ClearsPoles` for the Direct `ℚ`-Projective Chart Family:**
For any nonzero total-weight homogeneous `P : JetRing 𝔽̄_[p] (Fin 2) (m + 1)` of weight `M * p^m`
satisfying the 3-puncture projective pole bounds (`DiscreteGumbelProjective`), every Taylor
coefficient of `Q = P^K` of weight `≤ p^m` is cleared by `projChartFamily` in degree `Y^2`. -/
theorem projChartFamily_clearsPoles {p m r D K M Y : ℕ} [Fact p.Prime] (hrp : r < p)
    {h : ℝ} (hh : 0 ≤ h)
    {P : JetRing 𝔽̄_[p] (Fin 2) (m + 1)}
    (hP_tot : ∀ α ∈ P.support, multidegree p α 0 + multidegree p α 1 = M * p ^ m)
    (hP_pole : ∀ c : Fin 3, ∀ k : ℕ, k < p →
      HasPoleOrderLE p (if k = 0 then 0 else (D : ℤ) - (D : ℤ) * (k : ℤ))
        ![(k : ℤ), 0] (DiscreteGumbelProjective.projTransform p 𝔽̄_[p] c P))
    (hdegY : K * (D * r + (r + 1) * M) + (r + m) ≤ Y ^ 2)
    {S : Type} [CommRing S] [Algebra 𝔽̄_[p] S] [CharP S p]
    {σ : A →+* WittVector p 𝔽̄_[p]} {z : Fin 3 ⊕ Fin 2 → WittVector p S}
    (isPoint : (projAtlas A r D K m M h).IsPoint (baseChange S σ) z)
    (v : Valuation S ℝ≥0) [v.IsTrivialOn 𝔽̄_[p]]
    {I : WittIndex (Fin 2) (m + 1) →₀ ℕ} (hI : monomialWeight p I ≤ p ^ m) :
    (projChartFamily A r D K m M h).ClearsPoles (m + 1) (Y ^ 2) σ z v
      ((WittJet.translate (m + 1) ![z (.inl 0), z (.inl 1)] (P ^ K)).coeff I) := by
  let Xv := z (.inl 0)
  let Yv := z (.inl 1)
  let u : (WittVector p S)ˣ :=
    Units.mkOfMulEqOne (z (.inl 2)) (z (.inr 0)) (by simpa [projAtlas] using isPoint 0)
  have hu_val : u.val = z (.inl 2) := rfl
  have hui_val : u⁻¹.val = z (.inr 0) := rfl
  have hP_tot_mem : P ∈ totalWeightLE p 𝔽̄_[p] (m + 1) (M * p ^ m) :=
    mem_weightLE.2 fun α hα ↦ by
      have htot : α.weight (coordWeight p (m + 1) (fun _ : Fin 2 ↦ (1 : ℕ))) =
          multidegree p α 0 + multidegree p α 1 := by
        rw [← weight_multidegree, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp [Fin.sum_univ_two]
      change α.weight (coordWeight p (m + 1) (fun _ : Fin 2 ↦ (1 : ℕ))) ≤ M * p ^ m
      rw [htot, hP_tot α hα]
  intro f α hα s₀ hs₀ hle
  cases f with
  | none =>
    -- Unscaled chart `![1, X, Y]`, `multiplier = 1`, `η = 0`.
    have hX : v.WittSizeLE 𝔽̄_[p] (m + 1) (α * h + s₀) Xv := by
      simpa [projChartFamily] using hle 1
    have hY : v.WittSizeLE 𝔽̄_[p] (m + 1) (α * h + s₀) Yv := by
      simpa [projChartFamily] using hle 2
    have hdisc : P ∈ (v.wittDiscNorm ![Xv, Yv] 0).ball 𝔽̄_[p] ((M * (α * h + s₀)) * p ^ m) := by
      rw [mem_ball_wittDiscNorm_iff_translate, translate_eq_eval]
      let φ := WittVector.map (p := p) (C : S →+* JetRing S (Fin 2) (m + 1))
      let V := v.polydiscNorm p (m + 1) (fun _ : Fin 2 ↦ (0 : ℝ))
      let Z := genericWittPoint (ι := Fin 2) p S (m + 1)
      have hZ_size (l : Fin 2) : V.WittSizeLE 𝔽̄_[p] (m + 1) (α * h + s₀) (φ (![Xv, Yv] l) + Z l) := by
        have h1 : V.WittSizeLE 𝔽̄_[p] (m + 1) (α * h + s₀) (φ (![Xv, Yv] l)) := by
          fin_cases l
          · exact hX.map polydiscNorm_C
          · exact hY.map polydiscNorm_C
        have h2 : V.WittSizeLE 𝔽̄_[p] (m + 1) (α * h + s₀) (Z l) :=
          (wittSizeLE_genericWittPoint l).mono (by positivity)
        exact h1.add h2
      have hval := eval_mem_nsmul_of_mem_totalWeightLE (K := 𝔽̄_[p]) ball_mono
        (by positivity) hZ_size hP_tot_mem
      refine ball_mono (le_of_eq ?_) hval
      push_cast [nsmul_eq_mul]; ring
    have hcauchy : (WittJet.translate (m + 1) ![Xv, Yv] (P ^ K)).coeff I ∈
        v.ball 𝔽̄_[p] (K * ((M * (α * h + s₀)) * p ^ m)) := by
      simpa using mem_ball_wittDiscNorm.1 (pow_mem_ball hdisc K) I
    have hmult : ghostComponent m (eval₂ (baseChange S σ) z
        ((projChartFamily A r D K m M h).multiplier none)) = 1 := by
      simp
    rw [Nat.add_sub_cancel, hmult, one_mul]
    refine ball_mono ?_ hcauchy
    have hKM : (K * M : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
      have h1 : M ≤ D * r + (r + 1) * M := by nlinarith
      have h2 : K * M ≤ K * (D * r + (r + 1) * M) := Nat.mul_le_mul_left K h1
      exact_mod_cast (show K * M ≤ Y ^ 2 by omega)
    dsimp [projChartFamily]
    have hpm : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
    have h1 : (K : ℝ) * ((M : ℝ) * (α * h + s₀) * (p : ℝ) ^ m) =
        (α * ((K : ℝ) * (M : ℝ) * h) + ((K : ℝ) * (M : ℝ)) * s₀) * (p : ℝ) ^ m := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right hKM hs₀)) hpm
  | some ck =>
    rcases ck with ⟨c, k_idx⟩
    let k : ℕ := k_idx.val + 1
    have hk_le : k ≤ r := k_idx.isLt
    have hkp : k < p := hk_le.trans_lt hrp
    have hk_pos : 0 < k := Nat.succ_pos _
    let ν : ℤ := (D : ℤ) - (D : ℤ) * (k : ℤ)
    have hν_abs : ν.natAbs ≤ D * r := by
      have hsub : ν = -((D * k_idx.val : ℕ) : ℤ) := by dsimp [ν, k]; ring
      rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left D (by omega)
    let w₁ : WittVector p S := (match c with | 0 => Xv | 1 => Yv - Xv | 2 => Yv) * (u ^ (- (k : ℤ))).val
    let w₂ : WittVector p S := match c with | 0 => Yv | 1 => Yv | 2 => Xv
    have hu_size : v.WittSizeLE 𝔽̄_[p] (m + 1) s₀ u.val := by
      simpa [projChartFamily, hu_val] using hle 0
    have hw₁_size : v.WittSizeLE 𝔽̄_[p] (m + 1) (α * h + s₀) w₁ := by
      have h1 := hle 1
      have hpow_eq : (u ^ (-(k : ℤ))).val = (z (.inr 0)) ^ (k_idx.val + 1) := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hui_val]
      dsimp [w₁]
      rw [hpow_eq]
      fin_cases c <;>
        simpa [projChartFamily, projNum, Xv, Yv] using h1
    have hw₂_size : v.WittSizeLE 𝔽̄_[p] (m + 1) (α * h + s₀) w₂ := by
      have h2 := hle 2
      fin_cases c <;> simpa [projChartFamily, projDen, w₂, Xv, Yv] using h2
    -- Disc radius `η = (r + m) * (s₀ - L)` where `L = log |u₀| ≤ s₀`.
    let L : ℝ := Real.log (v (u.val.coeff 0))
    have hL_le : L ≤ s₀ := hu_size.log_le hs₀
    let η : ℝ := ((r + m : ℕ) : ℝ) * (s₀ - L)
    have hη_nn : 0 ≤ η := mul_nonneg (by positivity) (sub_nonneg.mpr hL_le)
    have hinv_size : v.WittSizeLE 𝔽̄_[p] (m + 1) η (u ^ (-(k : ℤ))).val := by
      refine (hu_size.zpow (-(k : ℤ))).mono ?_
      have hk_r : (k : ℝ) ≤ (r : ℝ) := mod_cast hk_le
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
      dsimp [η, L]
      push_cast
      nlinarith
    -- Pullback cleared identity for `projTransform p 𝔽̄_[p] c P`:
    have hpole_c : HasPoleOrderLE p ν ![(k : ℤ), 0]
        (DiscreteGumbelProjective.projTransform p 𝔽̄_[p] c P) := by
      have h0 := hP_pole c k hkp
      simpa [ν, hk_pos.ne'] using h0
    obtain ⟨R_c, hclears⟩ := hpole_c
    have hPc_tot : DiscreteGumbelProjective.projTransform p 𝔽̄_[p] c P ∈
        totalWeightLE p 𝔽̄_[p] (m + 1) (M * p ^ m) := by
      let ω₁ : Fin 2 → ℕ := fun _ ↦ 1
      have hmap_le : ∀ i : Fin 2,
          DiscreteGumbelProjective.projMap p 𝔽̄_[p] c i ∈ weightLE (WittVector p 𝔽̄_[p]) ω₁ 1 := by
        intro i; fin_cases c <;> fin_cases i <;> dsimp [DiscreteGumbelProjective.projMap]
        · exact X_mem_weightLE (w := ω₁) 0
        · exact X_mem_weightLE (w := ω₁) 1
        · exact sub_mem (X_mem_weightLE (w := ω₁) 1) (X_mem_weightLE (w := ω₁) 0)
        · exact X_mem_weightLE (w := ω₁) 1
        · exact X_mem_weightLE (w := ω₁) 1
        · exact X_mem_weightLE (w := ω₁) 0
      exact pullback_mem_weightLE hmap_le hP_tot_mem
    -- Bound `P` on the polydisc of radius `exp (-η)` about `(Xv, Yv)`:
    let B_R : ℕ := D * r + (r + 1) * M
    have hdisc : P ∈ (v.wittDiscNorm ![Xv, Yv] (-η)).ball 𝔽̄_[p]
        ((M * (α * h) + B_R * s₀ - ν * L) * p ^ m) := by
      rw [mem_ball_wittDiscNorm_iff_translate, translate_eq_eval]
      let φ := WittVector.map (p := p) (C : S →+* JetRing S (Fin 2) (m + 1))
      let V := v.polydiscNorm p (m + 1) (fun _ : Fin 2 ↦ -η)
      let Z := genericWittPoint (ι := Fin 2) p S (m + 1)
      let u' := u.map φ.toMonoidHom
      have hZ_size (l : Fin 2) : V.WittSizeLE 𝔽̄_[p] (m + 1) (-η) (Z l) :=
        wittSizeLE_genericWittPoint l
      have hu'_size : V.WittSizeLE 𝔽̄_[p] (m + 1) s₀ u'.val := hu_size.map polydiscNorm_C
      have hmove_size (W : WittVector p (JetRing S (Fin 2) (m + 1)))
          (hW : V.WittSizeLE 𝔽̄_[p] (m + 1) (-η) W) :
          V.WittSizeLE 𝔽̄_[p] (m + 1) (α * h + s₀) (φ (u ^ (-(k : ℤ))).val * W) := by
        have h1 : V.WittSizeLE 𝔽̄_[p] (m + 1) (η + -η) (φ (u ^ (-(k : ℤ))).val * W) :=
          (hinv_size.map polydiscNorm_C).mul hW
        have hle' : η + -η ≤ α * h + s₀ := by linarith [mul_nonneg hα hh, hs₀]
        exact h1.mono hle'
      let w₁' : WittVector p (JetRing S (Fin 2) (m + 1)) :=
        φ w₁ + φ (u ^ (-(k : ℤ))).val * (match c with | 0 => Z 0 | 1 => Z 1 - Z 0 | 2 => Z 1)
      let w₂' : WittVector p (JetRing S (Fin 2) (m + 1)) :=
        φ w₂ + (match c with | 0 => Z 1 | 1 => Z 1 | 2 => Z 0)
      have hw'_size (l : Fin 2) : V.WittSizeLE 𝔽̄_[p] (m + 1) (α * h + s₀) (![w₁', w₂'] l) := by
        fin_cases l
        · refine (hw₁_size.map polydiscNorm_C).add (hmove_size _ ?_)
          fin_cases c
          · exact hZ_size 0
          · exact (hZ_size 1).sub (hZ_size 0)
          · exact hZ_size 1
        · refine (hw₂_size.map polydiscNorm_C).add ?_
          fin_cases c
          · exact (hZ_size 1).mono (by linarith [mul_nonneg hα hh])
          · exact (hZ_size 1).mono (by linarith [mul_nonneg hα hh])
          · exact (hZ_size 0).mono (by linarith [mul_nonneg hα hh])
      have hpoint_eq :
          eval 𝔽̄_[p] (m + 1) (fun l ↦ (u' ^ (![(k : ℤ), 0] l)).val * ![w₁', w₂'] l)
              (DiscreteGumbelProjective.projTransform p 𝔽̄_[p] c P) =
            eval 𝔽̄_[p] (m + 1) (fun l ↦ φ (![Xv, Yv] l) + Z l) P := by
        rw [DiscreteGumbelProjective.projTransform, eval_pullback]
        congr 2
        have hu'_inv : u'.val * φ u⁻¹.val = 1 := by
          change φ u.val * φ u⁻¹.val = 1
          rw [← map_mul, Units.mul_inv, map_one]
        have hc' : u'.val * u'.val ^ k_idx.val * (φ u⁻¹.val * φ u⁻¹.val ^ k_idx.val) = 1 := by
          calc u'.val * u'.val ^ k_idx.val * (φ u⁻¹.val * φ u⁻¹.val ^ k_idx.val)
              = (u'.val * φ u⁻¹.val) * (u'.val * φ u⁻¹.val) ^ k_idx.val := by rw [mul_pow]; ring
            _ = 1 := by rw [hu'_inv, one_pow, mul_one]
        funext l
        fin_cases c <;> fin_cases l <;>
          simp [DiscreteGumbelProjective.projMap, valueAt, w₁', w₂', w₁, w₂]
        · linear_combination (φ Xv + Z 0) * hc'
        · linear_combination -(φ Yv - φ Xv + (Z 1 - Z 0)) * hc'
        · linear_combination (φ Yv + Z 1) * hc'
      have he_le : ∀ l : Fin 2, (![(k : ℤ), 0] l).natAbs ≤ r := by
        intro l; fin_cases l <;> simp [hk_le]
      have hB_le : ν.natAbs + (r + 1) * M ≤ B_R := by dsimp [B_R]; omega
      have hval := IsClearedPullback.eval_mem_ball_weighted hclears he_le hPc_tot hB_le hs₀
        (mul_nonneg hα hh) hu'_size hw'_size
      rw [hpoint_eq] at hval
      have hsame : V (u'.val.coeff 0) = v (u.val.coeff 0) := by simp [V, u', φ]
      have hval' := ghostComponent_zpow_mul_mem_ball_iff.1 hval
      rw [hsame] at hval'
      refine ball_mono (le_of_eq ?_) hval'
      dsimp [L]; ring
    -- Cauchy estimate for `Q = P^K`:
    have hcauchy : (WittJet.translate (m + 1) ![Xv, Yv] (P ^ K)).coeff I ∈
        v.ball 𝔽̄_[p] (K * ((M * (α * h) + B_R * s₀ - ν * L) * p ^ m) + p ^ m * η) := by
      refine ball_mono ?_ (mem_ball_wittDiscNorm.1 (pow_mem_ball hdisc K) I)
      have hI' : (monomialWeight p I : ℝ) ≤ (p : ℝ) ^ m := mod_cast hI
      rw [mul_neg, sub_neg_eq_add]
      nlinarith
    -- Multiplier value:
    have hmult_eq : eval₂ (baseChange S σ) z
        ((projChartFamily A r D K m M h).multiplier (some (c, k_idx))) =
        (u ^ ((K : ℤ) * ν + ((r + m : ℕ) : ℤ))).val :=
      eval₂_unitVarPow _ _ (baseChange S σ) u hu_val.symm hui_val.symm
    rw [Nat.add_sub_cancel, hmult_eq]
    refine ghostComponent_zpow_mul_mem_ball_iff.2 (ball_mono ?_ hcauchy)
    dsimp [projChartFamily, L, η]
    have hdeg_cast : ((K * B_R + (r + m) : ℕ) : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := mod_cast hdegY
    have hpm_nn : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
    have hcancel :
        (K : ℝ) * ((M * (α * h) + B_R * s₀ - ν * Real.log (v (u.val.coeff 0))) * (p : ℝ) ^ m) +
          (p : ℝ) ^ m * (((r + m : ℕ) : ℝ) * (s₀ - Real.log (v (u.val.coeff 0)))) =
        (α * ((K : ℝ) * (M : ℝ) * h) + ((K * B_R + (r + m) : ℕ) : ℝ) * s₀) * (p : ℝ) ^ m -
          (((K : ℤ) * ν + ((r : ℤ) + (m : ℤ)) : ℤ) : ℝ) * Real.log (v (u.val.coeff 0)) * (p : ℝ) ^ m := by
      push_cast; ring
    rw [hcancel]
    have hmain : (α * ((K : ℝ) * (M : ℝ) * h) + ((K * B_R + (r + m) : ℕ) : ℝ) * s₀) * (p : ℝ) ^ m ≤
        (α * ((K : ℝ) * (M : ℝ) * h) + ((Y ^ 2 : ℕ) : ℝ) * s₀) * (p : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdeg_cast hs₀)) hpm_nn
    linarith

/-- **No pole for `X * Y⁻¹` on `T 1` in any vanishing chain of `projAtlas`** at a large prime `p`. -/
theorem projAtlas_ratio_le_one {l m r D K M Y : ℕ} (hl : 6 ≤ l) (hm : m = 2 ^ l)
    (hD : D = 3200 * l + 6900) (hM : M = 2 * D + 11799) (hK : 0 < K)
    {h : ℝ} (hh : 0 ≤ h)
    (hdegY : K * (D * r + (r + 1) * M) + (r + m) ≤ Y ^ 2)
    (hκY : 2 * eliminationDegree (Fintype.card (Fin 2) * (m + 1)) (K * M) + 2 ≤ Y ^ 2)
    (hrY : r ≤ Y ^ 2)
    (𝒯 : (projAtlas A r D K m M h).VanishingChain (m + 1) 2 (Y ^ 2))
    (hp : Y ^ 2 < 𝒯.p) {V} (hV : V ∈ 𝒯.T 1) :
    V.v ((𝒯.value (.X (.inl 0) * .X (.inr 1))).coeff 0) ≤ 1 := by
  let p := 𝒯.p
  have hrp : r < p := hrY.trans_lt hp
  obtain ⟨P, hP_ne, hP_tot, hP_pole⟩ :=
    DiscreteGumbelProjective.exists_projective_auxiliary_sub_7_375 (p := p) (K := 𝔽̄_[p])
      hl hm hD hM
  let Q : JetRing 𝔽̄_[p] (Fin 2) (m + 1) := P ^ K
  have hQ_ne : Q ≠ 0 := pow_ne_zero K hP_ne
  have hP_hom : P.IsWeightedHomogeneous (coordWeight p (m + 1) (fun _ : Fin 2 ↦ (1 : ℕ)))
      (M * p ^ m) := by
    intro α hα
    have htot : α.weight (coordWeight p (m + 1) (fun _ : Fin 2 ↦ (1 : ℕ))) =
        multidegree p α 0 + multidegree p α 1 := by
      rw [← weight_multidegree, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp [Fin.sum_univ_two]
    rw [htot, hP_tot α (mem_support_iff.mpr hα)]
  have hQ_hom : Q.IsWeightedHomogeneous (coordWeight p (m + 1) (fun _ : Fin 2 ↦ (1 : ℕ)))
      ((K * M) * p ^ m) := by
    simpa [Q, mul_assoc] using hP_hom.pow K
  have hQ_deg : Q ∈ totalWeightLE p 𝔽̄_[p] (m + 1) ((K * M) * p ^ m) :=
    mem_weightLE.2 fun α hα ↦ le_of_eq (hQ_hom (mem_support_iff.mp hα))
  have hKM_pos : 0 < K * M := Nat.mul_pos hK (by omega)
  have hKM_le : K * M ≤ Y ^ 2 := by
    have h1 : M ≤ D * r + (r + 1) * M := by nlinarith
    have h2 : K * M ≤ K * (D * r + (r + 1) * M) := Nat.mul_le_mul_left K h1
    omega
  have hκ_lt_p : eliminationDegree (Fintype.card (Fin 2) * (m + 1)) (K * M) < p := by omega
  let Xv := 𝒯.x (.inl 0)
  let Yv := 𝒯.x (.inl 1)
  let Yvi := 𝒯.x (.inr 1)
  have hinv : Yv * Yvi = 1 := by simpa [projAtlas] using 𝒯.isPoint 1
  let coeff (I) := (WittJet.translate (m + 1) ![Xv, Yv] Q).coeff I
  have hcoeff_deg (I) : coeff I ∈ valuesDegreeLE (m + 1) (Y ^ 2) 𝒯.x := by
    unfold coeff
    rw [coeff_translate]
    refine valuesDegreeLE_mono hKM_le ?_
    have hsub : ![Xv, Yv] = 𝒯.x ∘ (fun i : Fin 2 ↦ Sum.inl i.castSucc) := by
      ext i; fin_cases i <;> rfl
    rw [hsub]
    exact valuesWeightLE_comp_le (fun i : Fin 2 ↦ Sum.inl i.castSucc)
      (Submodule.mem_map_of_mem (hasseDeriv_mem_totalWeightLE hQ_deg le_self_add))
  have hdecay (I) (low : monomialWeight p I ≤ p ^ m) : coeff I ∈ V.decayGE (Y ^ 2) :=
    (𝒯.cleared () 0 _ (hcoeff_deg I) fun W _ ↦
      projChartFamily_clearsPoles hrp hh hP_tot hP_pole hdegY 𝒯.isPoint W.v low).1 V hV
  let σ : ℝ := V.bound
  have hord : V.v.HasOrderAt (K := 𝔽̄_[p]) ![Xv, Yv] (p ^ m)
      (p ^ m * ((K * M : ℕ) * σ - (Y ^ 2 : ℕ) * σ)) Q := by
    intro I low
    have hle : -((Y ^ 2 : ℕ) * σ) * (p ^ m : ℕ) ≤ (p ^ m : ℕ) * ((K * M : ℕ) * σ - (Y ^ 2 : ℕ) * σ) := by
      nlinarith [show (0 : ℝ) ≤ (p ^ m : ℕ) * ((K * M : ℕ) * σ) by positivity]
    have hdec := hdecay I low.out.le
    exact ball_mono (by simpa [σ, BoundedValuation.decayGE] using hle) hdec
  have hratio : V.v (Xv.coeff 0 * Yvi.coeff 0) ≤ 1 :=
    ratio_le_one_of_homogeneous_eliminant hKM_pos hQ_ne hQ_hom hκ_lt_p hκY
      V.bound.coe_nonneg (V.le (.inl 0)) (V.le (.inl 1)) (V.le (.inr 1)) hinv hord
  simpa [VanishingChain.value, Xv, Yvi, WittVector.mul_coeff_zero] using hratio

end ProjectiveAtlas

/-! ### Section 3: Direct `ℚ`-Projective Arithmetic & Sub-7.375 Rational `abc` -/

section RationalAbc

/-- Local order function `l_v` for coprime positive integers `a + b = c` (`a ≤ b < c`):
at finite places `v`, `l_v = -log |a b c|_v`; at infinity, `l_∞ = log c - log a`. -/
private def projLocalOrder (a b c : ℕ) (v : Place ℚ) : ℝ :=
  -Real.log (v.abs ((a * b * c : ℕ) : ℚ)) + v.arch * (Real.log b + 2 * Real.log c)

private theorem projLocalOrder_finite {a b c : ℕ} (w : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    projLocalOrder a b c (.finite w) = -Real.log ((Place.finite w).abs ((a * b * c : ℕ) : ℚ)) := by
  simp [projLocalOrder]

private theorem projLocalOrder_infinite {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (w : InfinitePlace ℚ) :
    projLocalOrder a b c (.infinite w) = Real.log c - Real.log a := by
  have habc : (Place.infinite w).abs ((a * b * c : ℕ) : ℚ) = (a : ℝ) * (b : ℝ) * (c : ℝ) := by
    simp [Place.abs_infinite, Nat.cast_mul]
  rw [projLocalOrder, habc, Place.arch_infinite, Nat.cast_one, one_mul,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

private theorem projLocalOrder_nonneg {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c)
    (v : Place ℚ) : 0 ≤ projLocalOrder a b c v := by
  cases v with
  | infinite w =>
    rw [projLocalOrder_infinite ha hb (by omega)]
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast (show a ≤ c by omega)))
  | finite w =>
    rw [projLocalOrder_finite]
    have hle1 : (Place.finite w).abs ((a * b * c : ℕ) : ℚ) ≤ 1 := by
      have hint : IsIntegral ℤ ((a * b * c : ℕ) : ℚ) := isIntegral_natCast _
      exact Place.abs_finite_le_one_of_isIntegral w hint
    have hpos : 0 < (Place.finite w).abs ((a * b * c : ℕ) : ℚ) :=
      (Place.finite w).abs.pos (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero ha.ne' hb.ne') (by omega)))
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)

private theorem projLocalOrder_mem_valueGroup {a b c : ℕ} (v : Place ℚ) :
    projLocalOrder a b c v ∈ v.valueGroup := by
  cases v with
  | infinite w =>
    simp [Place.valueGroup]
  | finite w =>
    rw [projLocalOrder_finite]
    exact neg_mem ((Place.finite w).log_abs_mem _)

private theorem projLocalOrder_hasFiniteSupport {a b c : ℕ} :
    Function.HasFiniteSupport (projLocalOrder a b c) := by
  unfold projLocalOrder
  fun_prop

private theorem placeAverage_projLocalOrder {a b c : ℕ} :
    placeAverage (projLocalOrder a b c) = Real.log b + 2 * Real.log c := by
  unfold projLocalOrder
  have hneg : placeAverage (fun v : Place ℚ ↦ -Real.log (v.abs ((a * b * c : ℕ) : ℚ))) = 0 := by
    rw [placeAverage_neg, placeAverage_log_abs, neg_zero]
  rw [placeAverage_add, hneg, zero_add, placeAverage_arch_mul]

/-- Local chart selection at a single place `v : Place ℚ` for the direct `ℚ`-projective atlas. -/
private theorem projAtlas_local_chart {r D K m M a b c : ℕ}
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c)
    (u : ℚˣ)
    (hu_round : ∀ v : Place ℚ, projLocalOrder a b c v / (r : ℝ) ≠ 0 →
      -Real.log (v.abs u) - projLocalOrder a b c v / (r : ℝ) ∈ Set.Ioc 0 (v.valueGroupStep + v.arch))
    (v : Place ℚ) :
    let h : ℝ := Real.log c
    let xq : ℚ := (a : ℤ) / (c : ℤ)
    let S_rad : Set (Place ℚ) := {w : Place ℚ | w.abs xq ≠ 1 ∨ w.abs (xq - 1) ≠ 1}
    let step : Place ℚ → ℝ := S_rad.indicator Place.valueGroupStep
    let cu : ℚˣ := Units.mk0 (c : ℚ) (Nat.cast_ne_zero.mpr (by omega))
    let pt : Fin 3 ⊕ Fin 2 → ℚ := Sum.elim ![(a : ℚ), (c : ℚ), u.val] ![u⁻¹.val, cu⁻¹.val]
    let ρ := projChartFamily (𝓞 ℚ) r D K m M h
    ∃ f : ρ.ChartIndex,
      (∀ i : Fin 3, (OrderWithModulus.top ℚ).IsNear (ρ.coordWeight i) (aeval pt (ρ.coord f i)) v) ∧
      aeval pt (ρ.multiplier f) ≠ 0 ∧
      (let s_v := match f with | none => (0 : ℝ) | some _ => -Real.log (v.abs u.val)
       let ν_v : ℤ := match f with | none => 0 | some (_, k) => (D : ℤ) - (D : ℤ) * ((k.val + 1 : ℕ) : ℤ)
       (ν_v : ℝ) * s_v ≤ (D : ℝ) * step v - (D : ℝ) * projLocalOrder a b c v +
         2 * (D : ℝ) * (projLocalOrder a b c v / (r : ℝ) + v.arch) ∧
       Real.log (v.abs (aeval pt (ρ.multiplier f))) = -((K : ℝ) * ((ν_v : ℝ) * s_v) + ((r + m : ℕ) : ℝ) * s_v) ∧
       s_v ≤ log⁺ (v.abs u⁻¹.val)) := by
  intro h xq S_rad step cu pt ρ
  have hc : 0 < c := by omega
  have hcop_ac : a.Coprime c := add_eq ▸ Nat.coprime_self_add_right.2 coprime
  have hcop_bc : b.Coprime c := by
    rw [← add_eq, add_comm]
    exact Nat.coprime_self_add_right.2 coprime.symm
  let ℓ : Place ℚ → ℝ := projLocalOrder a b c
  let q : Place ℚ → ℝ := fun w ↦ ℓ w / (r : ℝ)
  have hnone_valid : ∀ i : Fin 3,
      (OrderWithModulus.top ℚ).IsNear (ρ.coordWeight i) (aeval pt (ρ.coord none i)) v := by
    intro i
    apply OrderWithModulus.isNear_top
    cases v with
    | finite w =>
      fin_cases i <;> simp [ρ, pt]
      · exact Place.abs_finite_le_one_of_isIntegral w (isIntegral_natCast a)
      · exact Place.abs_finite_le_one_of_isIntegral w (isIntegral_natCast c)
    | infinite w =>
      fin_cases i <;> simp [ρ, pt, Place.abs_infinite, h,
        Real.exp_log (show (0 : ℝ) < c by positivity)]
      exact_mod_cast (show a ≤ c by omega)
  by_cases hℓ0 : ℓ v = 0
  · refine ⟨none, hnone_valid, by simp [ρ], ?_⟩
    have hstep0 : 0 ≤ step v := Set.indicator_apply_nonneg fun _ ↦ v.valueGroupStep_nonneg
    have hq0 : q v = 0 := by simp [q, hℓ0]
    refine ⟨?_, by simp [ρ], posLog_nonneg⟩
    have hℓ_eq : projLocalOrder a b c v = 0 := hℓ0
    simp only [Int.cast_zero, hℓ_eq, zero_div, mul_zero, sub_zero, zero_add]
    have harch : (0 : ℝ) ≤ (v.arch : ℝ) := Nat.cast_nonneg _
    positivity
  · have hℓ_pos : 0 < ℓ v := (projLocalOrder_nonneg ha hb add_eq v).lt_of_ne' hℓ0
    have hq_pos : 0 < q v := div_pos hℓ_pos (by positivity)
    have hround := hu_round v hq_pos.ne'
    set s : ℝ := -Real.log (v.abs u.val)
    have hq_lt_s : q v < s := sub_pos.mp hround.1
    have hs_pos : 0 < s := hq_pos.trans hq_lt_s
    have hs_le : s ≤ q v + v.valueGroupStep + v.arch := by linarith [hround.2]
    have hℓ_le_rs : |ℓ v| ≤ (r : ℝ) * s := by
      rw [abs_of_pos hℓ_pos]
      have hrq : ℓ v = (r : ℝ) * q v := by dsimp [q]; field_simp [(show (r : ℝ) ≠ 0 by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hq_lt_s.le (show (0 : ℝ) ≤ (r : ℝ) by positivity)
      linarith
    obtain ⟨k_int, hk_rem_lo, hk_rem_hi⟩ :=
      v.exists_sub_mul_mem_Icc (projLocalOrder_mem_valueGroup v) (by simp [s]) hs_pos hℓ_le_rs
    have hk_nn : 0 ≤ k_int.val := by
      by_contra hneg; push Not at hneg
      have hk_le_neg1 : (k_int.val : ℝ) ≤ -1 := by exact_mod_cast (show k_int.val ≤ -1 by omega)
      have hks_le : (k_int.val : ℝ) * s ≤ -s := by
        have := mul_le_mul_of_nonneg_right hk_le_neg1 hs_pos.le; linarith
      have hrem : ℓ v - (k_int.val : ℝ) * s ≤ s - v.valueGroupStep := hk_rem_hi
      linarith [v.valueGroupStep_nonneg]
    have hk_nat_le : k_int.val.toNat ≤ r := by have := k_int.2.2; omega
    have hk_cast : (k_int.val.toNat : ℝ) = (k_int.val : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hk_nn
    by_cases hk0 : k_int.val.toNat = 0
    · have hℓ_le_rem : ℓ v ≤ s - v.valueGroupStep := by
        have hk_zero : (k_int.val : ℝ) = 0 := by rw [← hk_cast, hk0]; simp
        have hrem : ℓ v - (k_int.val : ℝ) * s ≤ s - v.valueGroupStep := hk_rem_hi
        rw [hk_zero, zero_mul, sub_zero] at hrem
        exact hrem
      refine ⟨none, hnone_valid, by simp [ρ], ?_⟩
      refine ⟨?_, by simp [ρ], posLog_nonneg⟩
      have hstep_ge : 0 ≤ step v := Set.indicator_apply_nonneg fun _ ↦ v.valueGroupStep_nonneg
      have harch : (0 : ℝ) ≤ (v.arch : ℝ) := Nat.cast_nonneg _
      have hD_nn : (0 : ℝ) ≤ (D : ℝ) := by positivity
      have h1 : ℓ v ≤ 2 * (q v + (v.arch : ℝ)) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hD_nn
      have h3 := mul_nonneg hD_nn hstep_ge
      simp only [Int.cast_zero, zero_mul]
      linarith
    · let k_idx : Fin r := ⟨k_int.val.toNat - 1, by omega⟩
      have hk_eq : k_idx.val + 1 = k_int.val.toNat := by dsimp [k_idx]; omega
      have hpunc : ∃ c_idx : Fin 3,
          (∀ i : Fin 3, (OrderWithModulus.top ℚ).IsNear (ρ.coordWeight i)
            (aeval pt (ρ.coord (some (c_idx, k_idx)) i)) v) ∧
          step v = v.valueGroupStep := by
        cases v with
        | infinite w =>
          refine ⟨0, fun i ↦ ?_, by simp [step]⟩
          apply OrderWithModulus.isNear_top
          fin_cases i
          · show (Place.infinite w).abs (aeval pt (.X (.inl 2))) ≤
              Real.exp ((Place.infinite w).arch * 0)
            simp only [pt, aeval_X, Sum.elim_inl, Matrix.cons_val_two, Matrix.tail_cons,
              Matrix.head_cons, mul_zero, Real.exp_zero]
            rw [← Real.exp_log ((Place.infinite w).abs.pos u.ne_zero)]
            exact Real.exp_le_one_iff.mpr (by linarith)
          · show (Place.infinite w).abs (aeval pt (.X (.inl 0) * .X (.inr 0) ^ (k_idx.val + 1))) ≤
              Real.exp ((Place.infinite w).arch * h)
            simp only [pt, map_mul, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr,
              Matrix.cons_val_zero, Place.arch_infinite, Nat.cast_one, one_mul, h,
              Real.exp_log (show (0 : ℝ) < c by positivity)]
            have ha_abs : (Place.infinite w).abs (a : ℚ) = (a : ℝ) := by simp [Place.abs_infinite]
            have hui_abs : (Place.infinite w).abs (u⁻¹.val) = Real.exp s := by
              rw [Units.val_inv_eq_inv_val, map_inv₀,
                ← Real.exp_log ((Place.infinite w).abs.pos u.ne_zero), ← Real.exp_neg]
            rw [ha_abs, hui_abs, ← Real.exp_nat_mul, hk_eq, hk_cast]
            have hℓ_eq := projLocalOrder_infinite ha hb hc w
            calc (a : ℝ) * Real.exp ((k_int.val : ℝ) * s)
                ≤ (a : ℝ) * Real.exp (Real.log c - Real.log a) := by
                  gcongr; linarith [hℓ_eq, hk_rem_lo]
              _ = (c : ℝ) := by
                  rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
                  field_simp [(show (a : ℝ) ≠ 0 by positivity)]
          · show (Place.infinite w).abs (aeval pt (.X (.inl 1))) ≤
              Real.exp ((Place.infinite w).arch * h)
            simp [pt, Place.abs_infinite, h, Real.exp_log (show (0 : ℝ) < c by positivity)]
        | finite w =>
          have hab_lt_or : (Place.finite w).abs (a : ℚ) < 1 ∨
              (Place.finite w).abs (b : ℚ) < 1 ∨ (Place.finite w).abs (c : ℚ) < 1 := by
            by_contra! hall
            have ha1 : (Place.finite w).abs (a : ℚ) = 1 :=
              le_antisymm (Place.abs_finite_le_one_of_isIntegral w (isIntegral_natCast a)) hall.1
            have hb1 : (Place.finite w).abs (b : ℚ) = 1 :=
              le_antisymm (Place.abs_finite_le_one_of_isIntegral w (isIntegral_natCast b)) hall.2.1
            have hc1 : (Place.finite w).abs (c : ℚ) = 1 :=
              le_antisymm (Place.abs_finite_le_one_of_isIntegral w (isIntegral_natCast c)) hall.2.2
            apply hℓ0
            simp [ℓ, projLocalOrder_finite, Nat.cast_mul, map_mul, ha1, hb1, hc1]
          have hcop_ndvd : ∀ {u₁ v₁ : ℕ}, u₁.Coprime v₁ → w.p ∣ u₁ → ¬ w.p ∣ v₁ :=
            fun hcop hu₁ hv₁ ↦ w.prime_p.not_isUnit (isUnit_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hu₁ hv₁))
          have hstep_eq : step (.finite w) = (Place.finite w).valueGroupStep := by
            refine Set.indicator_of_mem ?_ _
            simp only [S_rad, Set.mem_ofPred_eq]
            have hsub1 : xq - 1 = -((b : ℚ) / (c : ℚ)) := by
              simp [xq, ← add_eq, field]
            rcases hab_lt_or with ha_lt | hb_lt | hc_lt
            · have hc1 : (Place.finite w).abs (c : ℚ) = 1 := by
                have hdvd_a : w.p ∣ a := by
                  by_contra hndvd
                  have h1 : (Place.finite w).abs (a : ℚ) = 1 := by
                    rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]; exact hndvd
                  linarith
                rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]
                exact hcop_ndvd hcop_ac hdvd_a
              left; simp [xq, map_div₀, hc1, ha_lt.ne]
            · have hc1 : (Place.finite w).abs (c : ℚ) = 1 := by
                have hdvd_b : w.p ∣ b := by
                  by_contra hndvd
                  have h1 : (Place.finite w).abs (b : ℚ) = 1 := by
                    rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]; exact hndvd
                  linarith
                rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]
                exact hcop_ndvd hcop_bc hdvd_b
              right; rw [hsub1, map_neg_eq_map, map_div₀, hc1, div_one]; exact hb_lt.ne
            · have ha1 : (Place.finite w).abs (a : ℚ) = 1 := by
                have hdvd_c : w.p ∣ c := by
                  by_contra hndvd
                  have h1 : (Place.finite w).abs (c : ℚ) = 1 := by
                    rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]; exact hndvd
                  linarith
                rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]
                exact hcop_ndvd hcop_ac.symm hdvd_c
              left; simp only [xq, Int.cast_natCast, map_div₀, ha1, one_div]
              exact (one_lt_inv₀ ((Place.finite w).abs.pos (by positivity)) |>.mpr hc_lt).ne'
          have hu_le1 : (Place.finite w).abs u.val ≤ 1 := by
            rw [← Real.exp_log ((Place.finite w).abs.pos u.ne_zero)]
            exact Real.exp_le_one_iff.mpr (by linarith)
          have hinv_abs : (Place.finite w).abs (u⁻¹.val) ^ (k_idx.val + 1) = Real.exp ((k_int.val : ℝ) * s) := by
            rw [Units.val_inv_eq_inv_val, map_inv₀,
              ← Real.exp_log ((Place.finite w).abs.pos u.ne_zero), ← Real.exp_neg,
              ← Real.exp_nat_mul, hk_eq, hk_cast]
          have hbound_of_eq (z_nat : ℕ) (hz_pos : 0 < z_nat)
              (hℓ_z : ℓ (.finite w) = -Real.log ((Place.finite w).abs (z_nat : ℚ))) :
              (Place.finite w).abs ((z_nat : ℚ) * u⁻¹.val ^ (k_idx.val + 1)) ≤ 1 := by
            rw [map_mul, map_pow, hinv_abs,
              ← Real.exp_log ((Place.finite w).abs.pos (by positivity)), ← Real.exp_add]
            exact Real.exp_le_one_iff.mpr (by linarith)
          rcases hab_lt_or with ha_lt | hb_lt | hc_lt
          · have hdvd_a : w.p ∣ a := by
              by_contra hndvd
              have h1 : (Place.finite w).abs (a : ℚ) = 1 := by
                rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]; exact hndvd
              linarith
            have hb1 : (Place.finite w).abs (b : ℚ) = 1 := by
              rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]
              exact hcop_ndvd coprime hdvd_a
            have hc1 : (Place.finite w).abs (c : ℚ) = 1 := by
              rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]
              exact hcop_ndvd hcop_ac hdvd_a
            have hℓ_a : ℓ (.finite w) = -Real.log ((Place.finite w).abs (a : ℚ)) := by
              simp [ℓ, projLocalOrder_finite, Nat.cast_mul, map_mul, hb1, hc1]
            refine ⟨0, fun i ↦ OrderWithModulus.isNear_top ?_, hstep_eq⟩
            fin_cases i
            · simpa [ρ, pt] using hu_le1
            · simpa [ρ, projNum, pt] using hbound_of_eq a ha hℓ_a
            · simpa [ρ, projDen, pt] using
                Place.abs_finite_le_one_of_isIntegral w (isIntegral_natCast c)
          · have hdvd_b : w.p ∣ b := by
              by_contra hndvd
              have h1 : (Place.finite w).abs (b : ℚ) = 1 := by
                rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]; exact hndvd
              linarith
            have ha1 : (Place.finite w).abs (a : ℚ) = 1 := by
              rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]
              exact hcop_ndvd coprime.symm hdvd_b
            have hc1 : (Place.finite w).abs (c : ℚ) = 1 := by
              rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]
              exact hcop_ndvd hcop_bc hdvd_b
            have hℓ_b : ℓ (.finite w) = -Real.log ((Place.finite w).abs (b : ℚ)) := by
              simp [ℓ, projLocalOrder_finite, Nat.cast_mul, map_mul, ha1, hc1]
            refine ⟨1, fun i ↦ OrderWithModulus.isNear_top ?_, hstep_eq⟩
            fin_cases i
            · simpa [ρ, pt] using hu_le1
            · have hsub : (c : ℚ) - (a : ℚ) = (b : ℚ) := by rw [← add_eq, Nat.cast_add]; ring
              simpa [ρ, projNum, pt, hsub] using hbound_of_eq b hb hℓ_b
            · simpa [ρ, projDen, pt] using
                Place.abs_finite_le_one_of_isIntegral w (isIntegral_natCast c)
          · have hdvd_c : w.p ∣ c := by
              by_contra hndvd
              have h1 : (Place.finite w).abs (c : ℚ) = 1 := by
                rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]; exact hndvd
              linarith
            have ha1 : (Place.finite w).abs (a : ℚ) = 1 := by
              rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]
              exact hcop_ndvd hcop_ac.symm hdvd_c
            have hb1 : (Place.finite w).abs (b : ℚ) = 1 := by
              rw [Place.abs_finite_eq_one_iff, w.valuation_natCast_eq_one_iff]
              exact hcop_ndvd hcop_bc.symm hdvd_c
            have hℓ_c : ℓ (.finite w) = -Real.log ((Place.finite w).abs (c : ℚ)) := by
              simp [ℓ, projLocalOrder_finite, Nat.cast_mul, map_mul, ha1, hb1]
            refine ⟨2, fun i ↦ OrderWithModulus.isNear_top ?_, hstep_eq⟩
            fin_cases i
            · simpa [ρ, pt] using hu_le1
            · simpa [ρ, projNum, pt] using hbound_of_eq c hc hℓ_c
            · simpa [ρ, projDen, pt] using
                Place.abs_finite_le_one_of_isIntegral w (isIntegral_natCast a)
      obtain ⟨c_idx, hnear, hstep_eq⟩ := hpunc
      let e_mult : ℤ := (K : ℤ) * ((D : ℤ) - (D : ℤ) * ((k_idx.val + 1 : ℕ) : ℤ)) + ((r + m : ℕ) : ℤ)
      have hmult_val : aeval pt (ρ.multiplier (some (c_idx, k_idx))) = (u ^ e_mult).val := by
        simpa [ρ, e_mult, aeval_def] using
          eval₂_unitVarPow (i := (2 : Fin 3)) (j := (0 : Fin 2)) (b := true) (e := e_mult)
            (algebraMap (𝓞 ℚ) ℚ) (x := pt) u rfl rfl
      refine ⟨some (c_idx, k_idx), hnear, hmult_val.trans_ne (Units.ne_zero _), ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · have hks : ℓ v - (s - v.valueGroupStep) ≤ (k_int.val : ℝ) * s := by
          have hrem : ℓ v - (k_int.val : ℝ) * s ≤ s - v.valueGroupStep := hk_rem_hi
          linarith
        have h1 : (((D : ℤ) - (D : ℤ) * ((k_idx.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * s =
            (D : ℝ) * s - (D : ℝ) * ((k_int.val : ℝ) * s) := by
          push_cast [hk_eq, hk_cast]; ring
        rw [h1, hstep_eq]
        have hinner : s - (k_int.val : ℝ) * s ≤ v.valueGroupStep - ℓ v + 2 * (q v + (v.arch : ℝ)) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hinner (show (0 : ℝ) ≤ (D : ℝ) by positivity)
        linarith
      · rw [hmult_val, Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow]
        dsimp [e_mult, s]
        push_cast; ring
      · have : s = Real.log (v.abs u⁻¹.val) := by
          rw [Units.val_inv_eq_inv_val, map_inv₀, Real.log_inv]
        rw [this]; exact le_max_right _ _

private theorem projective_abc_of_params_core {n l m r D K M Y E : ℕ}
    (hl : 6 ≤ l) (hm : m = 2 ^ l) (hD : D = 3200 * l + 6900) (hM : M = 2 * D + 11799)
    (hr2 : 2 ≤ r) (hK : 0 < K)
    (hslope : (n + 2) * 11799 < D ∧ 8 * D * (n + 2) ≤ r * (D - (n + 2) * 11799))
    (hK_ge : (20 * (r + m) + 1) * r ≤ K * D)
    (hY_depth : 256 * (m + 1) ≤ Y)
    (hY_width : 15 * r + 18 ≤ Y)
    (hY_mult : K * (D * r) + (r + m) ≤ Y)
    (hY_clear : K * (D * r + (r + 1) * M) + (r + m) ≤ Y ^ 2)
    (hY_elim : 2 * eliminationDegree (Fintype.card (Fin 2) * (m + 1)) (K * M) + 2 ≤ Y ^ 2)
    (hE_bound : (Y : ℝ) ^ (2 ^ 35 * (25 * (15 * r + 18) * (m + 1))) ≤ 2 ^ 2 ^ E)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c)
    (hab : a ≤ b) :
    Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ E := by
  have hc : 0 < c := by omega
  have hD_pos : 0 < D := by omega
  have hm64 : 64 ≤ m := by
    rw [hm]; exact (show 64 = 2 ^ 6 by rfl) ▸ Nat.pow_le_pow_right two_pos hl
  have hY_ge_16640 : 16640 ≤ Y := by omega
  set h : ℝ := Real.log c
  have hh_pos : 0 < h := Real.log_pos (by exact_mod_cast (show 1 < c by omega))
  -- Assume by contradiction that `log c > (1 + 1/(n+1)) log rad(abc) + 2^2^E`.
  by_contra! hbig
  have hrad_nn : 0 ≤ Real.log (radical (a * b * c) : ℕ) :=
    Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (radical_ne_zero (a := a * b * c)))
  have h2E_le_h : (2 : ℝ) ^ 2 ^ E ≤ h := by
    have : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) := by positivity
    linarith
  have hY_pow_le_h : (Y : ℝ) ^ (2 ^ 35 * (25 * (15 * r + 18) * (m + 1))) ≤ h :=
    hE_bound.trans h2E_le_h
  have hY_le_h : (Y : ℝ) ≤ h := by
    have hexp_pos : 1 ≤ 2 ^ 35 * (25 * (15 * r + 18) * (m + 1)) :=
      Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega))
    calc (Y : ℝ) = (Y : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Y : ℝ) ^ (2 ^ 35 * (25 * (15 * r + 18) * (m + 1))) :=
          pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Y by omega)) hexp_pos
      _ ≤ h := hY_pow_le_h
  have h16_le_h : 16 ≤ h := le_trans (by exact_mod_cast (show 16 ≤ Y by omega)) hY_le_h
  have h80_le_h : 80 ≤ h := le_trans (by exact_mod_cast (show 80 ≤ Y by omega)) hY_le_h
  have h3r_le_h : 3 * (r : ℝ) ≤ h :=
    le_trans (by exact_mod_cast (show 3 * r ≤ Y by omega)) hY_le_h
  -- Construct `u : ℚˣ` of prescribed order `q_v = projLocalOrder a b c v / r`.
  let ℓ : Place ℚ → ℝ := projLocalOrder a b c
  let q : Place ℚ → ℝ := fun v ↦ ℓ v / (r : ℝ)
  have hq_mem (v : Place ℚ) : q v ∈ Set.Icc 0 (ℓ v) := by
    have hℓ0 := projLocalOrder_nonneg ha hb add_eq v
    refine ⟨div_nonneg hℓ0 (by positivity), ?_⟩
    exact div_le_self hℓ0 (by exact_mod_cast (show 1 ≤ r by omega))
  obtain ⟨u, hu_ht, hu_round⟩ : ∃ u : ℚˣ,
      absLogHeight₁ u.val ≤ 6 * placeAverage ℓ + 10 * logDegreeRootDiscr ℚ ∧
      ∀ v, q v ≠ 0 → -Real.log (v.abs u) - q v ∈ Set.Ioc 0 (v.valueGroupStep + v.arch) :=
    exists_forall_neg_log_abs_sub_mem_Ioc projLocalOrder_hasFiniteSupport
      projLocalOrder_mem_valueGroup hq_mem
  have hlogb_le_h : Real.log b ≤ h := Real.log_le_log (by positivity) (by exact_mod_cast (show b ≤ c by omega))
  have hlogb_ge : h - Real.log 2 ≤ Real.log b := by
    have h2b : (c : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast (show c ≤ 2 * b by omega)
    have hlog := Real.log_le_log (by positivity) h2b
    rw [Real.log_mul two_ne_zero (by positivity)] at hlog
    linarith
  have hℓ_avg : placeAverage ℓ = Real.log b + 2 * h := placeAverage_projLocalOrder
  have hlogDRD : logDegreeRootDiscr ℚ = 8 := by
    simp [logDegreeRootDiscr, log_rootDiscr_rat]
  have hu_ht_le : absLogHeight₁ u.val ≤ 20 * h := by
    rw [hℓ_avg, hlogDRD] at hu_ht
    linarith
  -- Auxiliary rational `x = a / c` to reuse stock `logRadical x ≤ log rad(abc)`.
  have hcop_ac : a.Coprime c := add_eq ▸ Nat.coprime_self_add_right.2 coprime
  have hcop_bc : b.Coprime c := by
    rw [← add_eq, add_comm]
    exact Nat.coprime_self_add_right.2 coprime.symm
  let xq : ℚ := (a : ℤ) / (c : ℤ)
  have hden_eq : (xq.den : ℤ) = c := Rat.den_div_eq_of_coprime (mod_cast hc) hcop_ac
  have hxq0 : xq ≠ 0 := by positivity
  have hxq1 : xq ≠ 1 := ((div_lt_one (mod_cast hc)).2 (mod_cast (show a < c by omega))).ne
  have hxq_ht : absLogHeight₁ xq = h := by
    have h1 : absLogHeight₁ xq = Real.log (max (xq.num.natAbs : ℝ) (xq.den : ℝ)) := by
      simpa using absLogHeight₁_ratCast (K := ℚ) xq
    have hnum_le : xq.num.natAbs ≤ xq.den := by
      have hle : |xq| ≤ 1 := by
        rw [abs_of_pos (by positivity)]
        exact (div_le_one (mod_cast hc)).2 (mod_cast (show a ≤ c by omega))
      have hden_pos : (0 : ℚ) < xq.den := by positivity
      have hrat := xq.num_div_den
      have hdiv : |(xq.num : ℚ)| / (xq.den : ℚ) ≤ 1 := by
        rw [← abs_of_pos hden_pos, ← abs_div, hrat]; exact hle
      have h2 : |(xq.num : ℚ)| ≤ (xq.den : ℚ) := (div_le_one hden_pos).mp hdiv
      have h3 : (xq.num.natAbs : ℚ) ≤ (xq.den : ℚ) := by
        rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h2
      exact_mod_cast h3
    rw [h1, max_eq_right (show (xq.num.natAbs : ℝ) ≤ (xq.den : ℝ) by exact_mod_cast hnum_le),
      Int.ofNat_inj.1 hden_eq]
  have hrad_le : logRadical xq ≤ Real.log (radical (a * b * c) : ℕ) := by
    refine truncatedCount_le_log_of_p_dvd radical_ne_zero fun w meets ↦
      (dvd_radical_iff_of_irreducible w.prime_p (by positivity)).2 ?_
    by_contra not_dvd
    simp only [w.prime_p.dvd_mul, not_or, ← w.valuation_natCast_eq_one_iff] at not_dvd
    have sub_one_eq : xq - 1 = -b / c := by simp [xq, ← add_eq, field]
    rw [Set.mem_ofPred_eq, sub_one_eq] at meets
    simp [xq, not_dvd] at meets
  -- Step function for primes dividing `a b c` (= places where `xq` or `xq - 1` is non-unit).
  let S_rad : Set (Place ℚ) := {v : Place ℚ | v.abs xq ≠ 1 ∨ v.abs (xq - 1) ≠ 1}
  let step : Place ℚ → ℝ := S_rad.indicator Place.valueGroupStep
  have hstep_fin : Function.HasFiniteSupport step := by
    have few {y : ℚ} (hy : y ≠ 0) : {v : Place ℚ | v.abs y ≠ 1}.Finite :=
      (Place.hasFiniteSupport_log_abs y).subset fun v ↦
        Real.log_ne_zero_of_pos_of_ne_one (v.abs.pos hy)
    exact ((few hxq0).union (few (sub_ne_zero.2 hxq1))).subset Set.support_indicator_subset
  have hstep_avg : placeAverage step = logRadical xq := by
    simp [step, S_rad, placeAverage_indicator_valueGroupStep, logRadical, Place.abs_finite_eq_one_iff]
  -- Point of `projAtlas`: `(a, c, u)` with inverses `(u⁻¹, c⁻¹)`.
  let cu : ℚˣ := Units.mk0 (c : ℚ) (by positivity)
  let pt : Fin 3 ⊕ Fin 2 → ℚ :=
    Sum.elim ![(a : ℚ), (c : ℚ), u.val] ![u⁻¹.val, cu⁻¹.val]
  let 𝒜 := projAtlas (𝓞 ℚ) r D K m M h
  let ρ := projChartFamily (𝓞 ℚ) r D K m M h
  -- Local chart selection at every place `v : Place ℚ`:
  have hex_chart := fun v : Place ℚ ↦
    projAtlas_local_chart (r := r) (D := D) (K := K) (m := m) (M := M)
      (by omega : 0 < r) ha hb coprime add_eq u hu_round v
  choose chart hnear hne hlocal using hex_chart
  -- Assemble the `placeAverage` surplus inequality:
  let s_fun : Place ℚ → ℝ := fun v ↦
    match chart v with | none => 0 | some _ => -Real.log (v.abs u.val)
  let ν_fun : Place ℚ → ℤ := fun v ↦
    match chart v with | none => 0 | some (_, k) => (D : ℤ) - (D : ℤ) * ((k.val + 1 : ℕ) : ℤ)
  have hs_fin : Function.HasFiniteSupport s_fun :=
    (Place.hasFiniteSupport_log_abs u.val).subset fun v hv ↦ by
      cases hcv : chart v <;> simp [s_fun, hcv] at hv ⊢
      exact hv
  have hνs_fin : Function.HasFiniteSupport (fun v ↦ (ν_fun v : ℝ) * s_fun v) :=
    hs_fin.subset fun v hv ↦ by
      intro hs0; exact hv (by simp [hs0])
  have hℓ_fin : Function.HasFiniteSupport ℓ := projLocalOrder_hasFiniteSupport
  have harch_fin : Function.HasFiniteSupport (fun v : Place ℚ ↦ (v.arch : ℝ)) := by fun_prop
  have hq_fin : Function.HasFiniteSupport q :=
    hℓ_fin.subset fun v hv ↦ by intro h0; exact hv (by simp [q, h0])
  have hs_avg : placeAverage s_fun ≤ 20 * h := by
    have h1 : placeAverage s_fun ≤ placeAverage (fun v ↦ log⁺ (v.abs u⁻¹.val)) :=
      placeAverage_mono fun v ↦ by
        have hloc := (hlocal v).2.2
        cases hcv : chart v <;> simpa [s_fun, hcv] using hloc
    rw [← absLogHeight₁_eq_placeAverage, Units.val_inv_eq_inv_val, absLogHeight₁_inv] at h1
    exact h1.trans hu_ht_le
  have hνs_avg : placeAverage (fun v ↦ (ν_fun v : ℝ) * s_fun v) ≤
      (D : ℝ) * logRadical xq - (D : ℝ) * (Real.log b + 2 * h) +
        2 * (D : ℝ) * ((Real.log b + 2 * h) / (r : ℝ) + 1) := by
    have hfin1 : Function.HasFiniteSupport (fun v : Place ℚ ↦ (D : ℝ) * step v) :=
      hstep_fin.subset fun v hv ↦ by intro h0; exact hv (by simp [h0])
    have hfin2 : Function.HasFiniteSupport (fun v : Place ℚ ↦ (D : ℝ) * ℓ v) :=
      hℓ_fin.subset fun v hv ↦ by intro h0; exact hv (by simp [h0])
    have hfin3 : Function.HasFiniteSupport (fun v : Place ℚ ↦ (D : ℝ) * step v - (D : ℝ) * ℓ v) :=
      hfin1.sub hfin2
    have hfin4 : Function.HasFiniteSupport (fun v : Place ℚ ↦ q v + (v.arch : ℝ)) := hq_fin.add harch_fin
    have hfin5 : Function.HasFiniteSupport (fun v : Place ℚ ↦ 2 * (D : ℝ) * (q v + (v.arch : ℝ))) :=
      hfin4.subset fun v hv ↦ by intro h0; exact hv (by simp [h0])
    have hfin6 : Function.HasFiniteSupport
        (fun v : Place ℚ ↦ (D : ℝ) * step v - (D : ℝ) * ℓ v + 2 * (D : ℝ) * (q v + (v.arch : ℝ))) :=
      hfin3.add hfin5
    calc placeAverage (fun v ↦ (ν_fun v : ℝ) * s_fun v)
        ≤ placeAverage (fun v ↦ (D : ℝ) * step v - (D : ℝ) * ℓ v + 2 * (D : ℝ) * (q v + (v.arch : ℝ))) :=
          placeAverage_mono (hf := hνs_fin) (hg := hfin6) fun v ↦ by
            have hloc := (hlocal v).1
            cases hcv : chart v <;> simpa [ν_fun, s_fun, step, S_rad, xq, ℓ, q, hcv] using hloc
      _ = (D : ℝ) * placeAverage step - (D : ℝ) * placeAverage ℓ +
            2 * (D : ℝ) * (placeAverage q + placeAverage (fun v : Place ℚ ↦ (v.arch : ℝ))) := by
          rw [placeAverage_add (hf := hfin3) (hg := hfin5),
            placeAverage_sub (hf := hfin1) (hg := hfin2),
            placeAverage_const_mul, placeAverage_const_mul, placeAverage_const_mul,
            placeAverage_add (hf := hq_fin) (hg := harch_fin)]
      _ = (D : ℝ) * logRadical xq - (D : ℝ) * (Real.log b + 2 * h) +
            2 * (D : ℝ) * ((Real.log b + 2 * h) / (r : ℝ) + 1) := by
          have hq_avg : placeAverage q = (Real.log b + 2 * h) / (r : ℝ) := by
            have : q = fun v ↦ (r : ℝ)⁻¹ * ℓ v := by ext v; dsimp [q]; ring
            rw [this, placeAverage_const_mul, hℓ_avg]; ring
          have harch_avg : placeAverage (fun v : Place ℚ ↦ (v.arch : ℝ)) = 1 := by simp
          rw [hstep_avg, hℓ_avg, hq_avg, harch_avg]
  have hper_P : placeAverage (fun v ↦ (ν_fun v : ℝ) * s_fun v) + (M : ℝ) * h ≤ -((D : ℝ) * h / (r : ℝ)) := by
    have hrad_lt : Real.log (radical (a * b * c) : ℕ) < ((n : ℝ) + 1) / ((n : ℝ) + 2) * h := by
      have h1 : (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) < h := by
        have : (0 : ℝ) < 2 ^ 2 ^ E := by positivity
        linarith
      have hfrac : 1 + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by
        field_simp [(show (n : ℝ) + 1 ≠ 0 by positivity)]; ring
      rw [hfrac] at h1
      have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hpos1] at h1
      rw [div_mul_eq_mul_div, lt_div_iff₀ hpos2]
      linarith
    have hD_slope : (D : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) ≤
        (D : ℝ) - 11799 - 8 * (D : ℝ) / (r : ℝ) := by
      have h1 : (8 * D * (n + 2) : ℝ) ≤ (r : ℝ) * ((D : ℝ) - ((n : ℝ) + 2) * 11799) := by
        have hsub : ((D - (n + 2) * 11799 : ℕ) : ℝ) = (D : ℝ) - ((n : ℝ) + 2) * 11799 := by
          rw [Nat.cast_sub hslope.1.le]; push_cast; ring
        rw [← hsub]; exact_mod_cast hslope.2
      have hrp : (0 : ℝ) < (r : ℝ) := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [le_sub_iff_add_le, sub_eq_add_neg]
      have hdiv : 8 * (D : ℝ) / (r : ℝ) ≤ ((D : ℝ) - ((n : ℝ) + 2) * 11799) / ((n : ℝ) + 2) := by
        rw [div_le_div_iff₀ hrp hn2]; linarith
      have hid : ((D : ℝ) - ((n : ℝ) + 2) * 11799) / ((n : ℝ) + 2) =
          (D : ℝ) - (D : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) - 11799 := by
        field_simp [hn2.ne']; ring
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h3D : 3 * (D : ℝ) ≤ (D : ℝ) * h / (r : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h3r_le_h (show (0 : ℝ) ≤ (D : ℝ) by positivity)
      linarith
    have h6D : 2 * (D : ℝ) * ((Real.log b + 2 * h) / (r : ℝ) + 1) ≤ 6 * ((D : ℝ) * h / (r : ℝ)) + 2 * (D : ℝ) := by
      have : (Real.log b + 2 * h) / (r : ℝ) ≤ 3 * h / (r : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2D : 0 ≤ 2 * (D : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left (add_le_add_right this 1) h2D
      linarith [show 2 * (D : ℝ) * (3 * h / (r : ℝ) + 1) = 6 * ((D : ℝ) * h / (r : ℝ)) + 2 * (D : ℝ) by ring]
    have hM_cast : (M : ℝ) = 2 * (D : ℝ) + 11799 := by rw [hM]; push_cast; ring
    have hrad_D : (D : ℝ) * logRadical xq ≤ (D : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2) * h) :=
      mul_le_mul_of_nonneg_left (hrad_le.trans hrad_lt.le) (by positivity)
    have hstep1 : (D : ℝ) * (((n : ℝ) + 1) / ((n : ℝ) + 2) * h) ≤
        (D : ℝ) * h - 11799 * h - 8 * ((D : ℝ) * h / (r : ℝ)) := by
      have h0 := mul_le_mul_of_nonneg_right hD_slope hh_pos.le
      rw [← mul_assoc]
      linarith [show ((D : ℝ) - 11799 - 8 * (D : ℝ) / (r : ℝ)) * h =
        (D : ℝ) * h - 11799 * h - 8 * ((D : ℝ) * h / (r : ℝ)) by ring]
    have hD_logb : (D : ℝ) * h - (D : ℝ) ≤ (D : ℝ) * Real.log b := by
      have h0 := mul_le_mul_of_nonneg_left (show h - 1 ≤ Real.log b by linarith)
        (show (0 : ℝ) ≤ (D : ℝ) by positivity)
      linarith [show (D : ℝ) * (h - 1) = (D : ℝ) * h - (D : ℝ) by ring]
    have hD_b2h : (D : ℝ) * (Real.log b + 2 * h) = (D : ℝ) * Real.log b + 2 * ((D : ℝ) * h) := by ring
    have hM_h : (M : ℝ) * h = 2 * ((D : ℝ) * h) + 11799 * h := by rw [hM_cast]; ring
    rw [hD_b2h] at hνs_avg
    rw [hM_h]
    linarith [hνs_avg, hD_logb, h3D, h6D, hrad_D, hstep1]
  -- Surplus check: `γ + h ≤ placeAverage (log |multiplier|)`!
  have hsurplus : ρ.γ + h ≤ placeAverage (fun v ↦ Real.log (v.abs (aeval pt (ρ.multiplier (chart v))))) := by
    have hfn : (fun v ↦ Real.log (v.abs (aeval pt (ρ.multiplier (chart v))))) =
        fun v ↦ -((K : ℝ) * ((ν_fun v : ℝ) * s_fun v) + ((r + m : ℕ) : ℝ) * s_fun v) := by
      ext v
      have hloc := (hlocal v).2.1
      cases hcv : chart v with
      | none => simp [ρ, pt, ν_fun, s_fun, hcv]
      | some ck => simpa [ρ, pt, cu, ν_fun, s_fun, hcv] using hloc
    rw [hfn, placeAverage_neg, placeAverage_add, placeAverage_const_mul, placeAverage_const_mul]
    have hKD : (20 * ((r + m : ℕ) : ℝ) + 1) * (r : ℝ) ≤ (K : ℝ) * (D : ℝ) := by
      exact_mod_cast hK_ge
    have hK_div : 20 * ((r + m : ℕ) : ℝ) + 1 ≤ (K : ℝ) * ((D : ℝ) / (r : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
    have hK_h : (20 * ((r + m : ℕ) : ℝ) + 1) * h ≤ (K : ℝ) * ((D : ℝ) * h / (r : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hK_div hh_pos.le
      linarith [show (K : ℝ) * ((D : ℝ) / (r : ℝ)) * h = (K : ℝ) * ((D : ℝ) * h / (r : ℝ)) by ring]
    have hK_perP := mul_le_mul_of_nonneg_left hper_P (show (0 : ℝ) ≤ (K : ℝ) by positivity)
    have hrm_s := mul_le_mul_of_nonneg_left hs_avg (show (0 : ℝ) ≤ ((r + m : ℕ) : ℝ) by positivity)
    dsimp [ρ, projChartFamily]
    linarith
  -- Verify `HasLargeMultipliers` for `H = Y^2 * h` (`H / Y^2 = h`):
  let H : ℝ := (Y : ℝ) ^ 2 * h
  have hY2_pos : (0 : ℝ) < (Y : ℝ) ^ 2 := by positivity
  have hH_div : H / (Y : ℝ) ^ 2 = h := mul_div_cancel_left₀ h hY2_pos.ne'
  have hH_ge_h : h ≤ H := by
    have h1 : (1 : ℝ) ≤ (Y : ℝ) ^ 2 := by
      have : 1 ≤ Y ^ 2 := Nat.one_le_pow 2 Y (by omega)
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right h1 hh_pos.le
    linarith
  have hKM_le_Y2 : (K : ℝ) * (M : ℝ) ≤ (Y : ℝ) ^ 2 := by
    have h1 : M ≤ D * r + (r + 1) * M := by
      have : 1 * M ≤ (r + 1) * M := Nat.mul_le_mul_right M (by omega)
      omega
    have h2 : K * M ≤ K * (D * r + (r + 1) * M) := Nat.mul_le_mul_left K h1
    exact_mod_cast (show K * M ≤ Y ^ 2 by omega)
  have hlarge : 𝒜.HasLargeMultipliers (OrderWithModulus.top ℚ) H (H / (Y : ℝ) ^ 2) pt := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · simp [𝒜, pt]
      · have hc_ne : ((c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
        simp [𝒜, pt, cu, mul_inv_cancel₀ hc_ne]
    · intro i
      fin_cases i
      · have ha_ht : absLogHeight₁ (a : ℚ) ≤ h := by
          rw [absLogHeight₁_natCast]; exact Real.log_le_log (by positivity) (by exact_mod_cast (show a ≤ c by omega))
        exact ha_ht.trans hH_ge_h
      · have hc_ht : absLogHeight₁ (c : ℚ) = h := absLogHeight₁_natCast c
        exact hc_ht.le.trans hH_ge_h
      · have h20 : (20 : ℝ) ≤ (Y : ℝ) ^ 2 := by
          have : 20 ≤ Y * Y := Nat.mul_le_mul (show 20 ≤ Y by omega) (show 1 ≤ Y by omega)
          exact_mod_cast (show 20 ≤ Y ^ 2 by rw [sq]; exact this)
        have h20h := mul_le_mul_of_nonneg_right h20 hh_pos.le
        exact hu_ht_le.trans (by dsimp [H]; linarith)
    · intro _ i; fin_cases i <;> simp [𝒜, abs_of_pos hh_pos, hH_ge_h]
      exact (le_trans zero_le_one (by linarith)).trans hH_ge_h
    · intro _
      dsimp [𝒜, projAtlas, projChartFamily]
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hKM_le_Y2 hh_pos.le
    · intro _
      exact ⟨chart, hnear, hne, by rwa [hH_div]⟩
  -- Verify `InVanishingRange`:
  have hrange : InVanishingRange (OrderWithModulus.top ℚ) (15 * r + 18) 2 (m + 1) Y 0 H := by
    have hdeg_le : (Y : ℝ) ^ (2 ^ 35 * ((2 + 3) ^ 2 * (15 * r + 18) * (m + 1))) *
        (1 + Real.log (finrank ℚ ℚ)) ^ (2 ^ 21 * (m + 1)) ≤ H := by
      simp only [Module.finrank_self, Nat.cast_one, Real.log_one, add_zero, one_pow, mul_one]
      exact hY_pow_le_h.trans hH_ge_h
    refine ⟨m.succ_pos, hY_depth, ⟨by omega, hY_width⟩, le_rfl, hdeg_le, ?_, ?_⟩
    · refine ⟨1, le_rfl, smallInterpolantsAbove_rat, ?_⟩
      rw [zero_add, mul_one]
      have h13_le_35 : 2 ^ 13 * ((2 + 3) ^ 2 * (15 * r + 18) * (m + 1)) ≤
          2 ^ 35 * (25 * (15 * r + 18) * (m + 1)) := by
        have : (2 + 3) ^ 2 = 25 := by norm_num
        rw [this]
        exact Nat.mul_le_mul_right _ (by norm_num)
      exact (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ Y by omega)) h13_le_35).trans
        (hY_pow_le_h.trans hH_ge_h)
    · rw [minkowskiThreshold_top, hlogDRD, hH_div]; linarith
  -- Apply stock `Atlas.affineAbsLogHeight_lt` with `μ 0 = X * Y⁻¹`:
  let μ : Fin 1 → MvPolynomial (Fin 3 ⊕ Fin 2) (𝓞 ℚ) := fun _ ↦ .X (.inl 0) * .X (.inr 1)
  have hμ_mem (i : Fin 1) : μ i ∈ smallPolysOver Y ((OrderWithModulus.top ℚ).logHouseBall 0) _ :=
    smallPolysOver_mono (by omega) subset_rfl
      (mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) (X_mem_smallPolysOver _))
  have hroom : 𝒜.width + 2 * Fintype.card (Fin 1) + 3 ≤ 15 * r + 18 := by
    rw [projAtlas_width]; simp
  have hsize : 𝒜.SizeLE Y ((OrderWithModulus.top ℚ).logHouseBall 0) :=
    projAtlas_sizeLE h _ (by omega) hY_mult
  have hintegral : ∀ 𝒯 : 𝒜.VanishingChain (m + 1) 2 (Y ^ 2), Y ^ 2 < 𝒯.p →
      ∀ V ∈ 𝒯.T 1, ∀ i : Fin 1, V.v ((𝒯.value (μ i)).coeff 0) ≤ 1 := by
    intro 𝒯 hp V hV _
    have hr_Y2 : r ≤ Y ^ 2 := by
      have : r ≤ Y := by omega
      have h1 : Y ≤ Y * Y := Nat.le_mul_of_pos_right Y (by omega)
      rw [sq]; omega
    exact projAtlas_ratio_le_one hl hm hD hM hK hh_pos.le hY_clear hY_elim hr_Y2 𝒯 hp hV
  have hlt := Atlas.affineAbsLogHeight_lt hrange hsize hroom hlarge hμ_mem hintegral
  rw [hH_div] at hlt
  have hμ_ht : affineAbsLogHeight (fun i : Fin 1 ↦ aeval pt (μ i)) = h := by
    have heq : (fun i : Fin 1 ↦ aeval pt (μ i)) = fun _ ↦ xq := by
      ext _; simp [μ, pt, xq, cu, div_eq_mul_inv]
    rw [heq, ← absLogHeight₁_eq_affineAbsLogHeight, hxq_ht]
  linarith

/-- **Master Parametric Direct `ℚ`-Projective `abc` Theorem:**
For coprime positive integers `a + b = c` and any valid tuple `(n, l, r, K, Y, E)` satisfying
the explicit integer inequalities below,
`Real.log c ≤ (1 + 1 / (n + 1)) * Real.log rad(a b c) + 2 ^ 2 ^ E`. -/
theorem projective_abc_of_params {n l r K Y E : ℕ}
    (hl : 6 ≤ l) (hr2 : 2 ≤ r) (hK : 0 < K)
    (hslope : (n + 2) * 11799 < 3200 * l + 6900 ∧
      8 * (3200 * l + 6900) * (n + 2) ≤ r * ((3200 * l + 6900) - (n + 2) * 11799))
    (hK_ge : (20 * (r + 2 ^ l) + 1) * r ≤ K * (3200 * l + 6900))
    (hY_depth : 256 * (2 ^ l + 1) ≤ Y)
    (hY_width : 15 * r + 18 ≤ Y)
    (hY_mult : K * ((3200 * l + 6900) * r) + (r + 2 ^ l) ≤ Y)
    (hY_clear : K * ((3200 * l + 6900) * r + (r + 1) * (2 * (3200 * l + 6900) + 11799)) +
      (r + 2 ^ l) ≤ Y ^ 2)
    (hY_elim : 2 * eliminationDegree (Fintype.card (Fin 2) * (2 ^ l + 1))
      (K * (2 * (3200 * l + 6900) + 11799)) + 2 ≤ Y ^ 2)
    (hE_bound : (Y : ℝ) ^ (2 ^ 35 * (25 * (15 * r + 18) * (2 ^ l + 1))) ≤ 2 ^ 2 ^ E)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ E := by
  by_cases hab : a ≤ b
  · exact projective_abc_of_params_core hl rfl rfl rfl hr2 hK hslope hK_ge hY_depth hY_width
      hY_mult hY_clear hY_elim hE_bound ha hb coprime add_eq hab
  · have hswap := projective_abc_of_params_core hl rfl rfl rfl hr2 hK hslope hK_ge hY_depth hY_width
      hY_mult hY_clear hY_elim hE_bound hb ha coprime.symm (add_comm b a ▸ add_eq) (Nat.le_of_not_ge hab)
    simpa [mul_comm b a] using hswap

private theorem projective_abc_of_Bexp_aux {m r D M K base Y : ℕ}
    (hm64 : 64 ≤ m) (hD_pos : 0 < D) (hr2 : 2 ≤ r) (hM_ge : 2 * D < M)
    (hK_def : K = ((20 * (r + m) + 1) * r + D - 1) / D)
    (hbase_def : base = 2 * (m + 1) * K * M + 2)
    (hY_def : Y = 2 * base ^ (m + 2)) :
    0 < K ∧
    (20 * (r + m) + 1) * r ≤ K * D ∧
    256 * (m + 1) ≤ Y ∧
    15 * r + 18 ≤ Y ∧
    K * (D * r) + (r + m) ≤ Y ∧
    K * (D * r + (r + 1) * M) + (r + m) ≤ Y ^ 2 ∧
    2 * eliminationDegree (Fintype.card (Fin 2) * (m + 1)) (K * M) + 2 ≤ Y ^ 2 := by
  have hK_ge : (20 * (r + m) + 1) * r ≤ K * D := by
    let num : ℕ := (20 * (r + m) + 1) * r
    have hdiv : D * ((num + D - 1) / D) + (num + D - 1) % D = num + D - 1 :=
      Nat.div_add_mod (num + D - 1) D
    have hmod : (num + D - 1) % D < D := Nat.mod_lt (num + D - 1) hD_pos
    have hK_eq : K * D = D * ((num + D - 1) / D) := by rw [hK_def, mul_comm]
    change num ≤ K * D
    omega
  have hK_pos : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, zero_mul] at hK_ge
    have hpos : 0 < (20 * (r + m) + 1) * r := Nat.mul_pos (by omega) (by omega)
    omega
  have hKM_ge : 2 * D < K * M :=
    lt_of_lt_of_le hM_ge (Nat.le_mul_of_pos_left M hK_pos)
  have hbase_ge_KM : 2 * (m + 1) * (K * M) + 2 = base := by rw [hbase_def]; ring
  have hbase_ge_10 : 10 ≤ base := by
    have h1 : 2 * 65 * 1 ≤ 2 * (m + 1) * (K * M) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hbase_ge_m : 2 * (m + 1) ≤ base := by
    have h1 : 2 * (m + 1) * 1 ≤ 2 * (m + 1) * (K * M) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hKM_le_base : K * M ≤ base := by
    have h1 : 1 * (K * M) ≤ 2 * (m + 1) * (K * M) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hKD_le_base : K * D ≤ base := by
    have h1 : K * D ≤ K * M := Nat.mul_le_mul_left K (by omega)
    omega
  have hY_elim : 2 * eliminationDegree (Fintype.card (Fin 2) * (m + 1)) (K * M) + 2 ≤ Y ^ 2 := by
    have heq : eliminationDegree (Fintype.card (Fin 2) * (m + 1)) (K * M) = base ^ (2 * m + 4) := by
      simp only [eliminationDegree, Fintype.card_fin]
      have h1 : 2 * (m + 1) * (K * M) + 2 = base := hbase_ge_KM
      have h2 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
      rw [h1, h2]
    have hY2 : Y ^ 2 = 4 * base ^ (2 * m + 4) := by
      rw [hY_def, mul_pow, ← pow_mul]; congr 1; ring
    rw [heq, hY2]
    have h1 : 1 ≤ base ^ (2 * m + 4) := Nat.one_le_pow _ _ (by omega)
    omega
  have hr_le_base : r ≤ base := by
    have h1 : 20 * r ≤ (20 * (r + m) + 1) * r := by
      have : 20 ≤ 20 * (r + m) + 1 := by omega
      exact Nat.mul_le_mul_right r this
    omega
  have hr_le_base2 : r ≤ base ^ 2 := by
    calc r ≤ base := hr_le_base
      _ = base ^ 1 := (pow_one _).symm
      _ ≤ base ^ 2 := Nat.pow_le_pow_right (by omega) (by omega)
  have hbase4_le_Y : base ^ 4 ≤ Y := by
    rw [hY_def]
    have h1 : base ^ 4 ≤ base ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hY_depth : 256 * (m + 1) ≤ Y := by
    have h1 : 256 * (m + 1) ≤ 128 * base := by omega
    have h130 : 130 ≤ base := by
      have : 2 * 65 * 1 ≤ 2 * (m + 1) * (K * M) :=
        Nat.mul_le_mul (show 2 * 65 ≤ 2 * (m + 1) by omega) (show 1 ≤ K * M by omega)
      omega
    have h128_le : 128 ≤ base * base :=
      le_trans (show 128 ≤ 130 * 1 by omega) (Nat.mul_le_mul h130 (show 1 ≤ base by omega))
    have h2 : 128 * base ≤ base * base * base := Nat.mul_le_mul_right base h128_le
    have h3 : base * base * base = base ^ 3 := by ring
    have h4 : base ^ 3 ≤ base ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hY_width : 15 * r + 18 ≤ Y := by
    have h1 : 15 * r + 18 ≤ 33 * base := by omega
    have h2 : 33 ≤ base ^ 2 := by
      have : 100 ≤ base * base :=
        Nat.mul_le_mul (show 10 ≤ base by omega) (show 10 ≤ base by omega)
      rw [sq]; omega
    have h3 : 33 * base ≤ base ^ 2 * base := Nat.mul_le_mul_right base h2
    have h4 : base ^ 2 * base = base ^ 3 := by ring
    have h5 : base ^ 3 ≤ base ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hY_mult : K * (D * r) + (r + m) ≤ Y := by
    have h1 : K * (D * r) = (K * D) * r := by ring
    have h2 : (K * D) * r ≤ base * base := Nat.mul_le_mul hKD_le_base hr_le_base
    have h3 : r + m ≤ 2 * base := by omega
    have h4 : base * base + 2 * base ≤ base ^ 4 := by
      have h10b : 2 * base ≤ base * base := Nat.mul_le_mul_right base (show 2 ≤ base by omega)
      have hb2_ge : 100 ≤ base * base :=
        Nat.mul_le_mul (show 10 ≤ base by omega) (show 10 ≤ base by omega)
      have h3b2 : 2 * (base * base) ≤ base * base * (base * base) :=
        Nat.mul_le_mul_right (base * base) (show 2 ≤ base * base by omega)
      have h4eq : base * base * (base * base) = base ^ 4 := by ring
      omega
    omega
  have hY_clear : K * (D * r + (r + 1) * M) + (r + m) ≤ Y ^ 2 := by
    have h1 : K * (D * r + (r + 1) * M) + (r + m) = (K * (D * r) + (r + m)) + (K * M) * (r + 1) := by ring
    have h2 : (K * M) * (r + 1) ≤ base * (2 * base) := Nat.mul_le_mul hKM_le_base (by omega)
    have h3 : base * (2 * base) ≤ base ^ 4 := by
      have h2b : 2 * base ≤ base ^ 3 := by
        have : 2 * base ≤ 10 * base := by omega
        have hb2 : 10 ≤ base * base := by
          have := Nat.mul_le_mul (show 10 ≤ base by omega) (show 10 ≤ base by omega); omega
        have := Nat.mul_le_mul_right base hb2
        have heq : base * base * base = base ^ 3 := by ring
        omega
      calc base * (2 * base) ≤ base * base ^ 3 := Nat.mul_le_mul_left base h2b
        _ = base ^ 4 := by ring
    have h4 : 2 * Y ≤ Y ^ 2 := by
      have : 2 ≤ Y := by omega
      have := Nat.mul_le_mul_right Y this
      rw [sq]; exact this
    omega
  exact ⟨hK_pos, hK_ge, hY_depth, hY_width, hY_mult, hY_clear, hY_elim⟩

/-- **Pure-`ℕ` Certificate Wrapper:** Given `(l, r, B_exp, E)` with `2 * (m + 1) * K * M + 2 ≤ 2^B_exp`
and `2^35 * 25 * (15 * r + 18) * (m + 1) * (1 + (m + 2) * B_exp) ≤ 2^E`, all side conditions of
`projective_abc_of_params` hold automatically for `Y = 2 * (2 * (m + 1) * K * M + 2)^(m + 2)`. -/
theorem projective_abc_of_Bexp {n l r B_exp E : ℕ}
    (hl : 6 ≤ l) (hr2 : 2 ≤ r)
    (hslope : (n + 2) * 11799 < 3200 * l + 6900 ∧
      8 * (3200 * l + 6900) * (n + 2) ≤ r * ((3200 * l + 6900) - (n + 2) * 11799))
    (hB : 2 * (2 ^ l + 1) *
        (((20 * (r + 2 ^ l) + 1) * r + (3200 * l + 6900) - 1) / (3200 * l + 6900)) *
        (2 * (3200 * l + 6900) + 11799) + 2 ≤ 2 ^ B_exp)
    (hE : 2 ^ 35 * 25 * (15 * r + 18) * (2 ^ l + 1) * (1 + (2 ^ l + 2) * B_exp) ≤ 2 ^ E)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b) (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ E := by
  let m : ℕ := 2 ^ l
  let D : ℕ := 3200 * l + 6900
  let M : ℕ := 2 * D + 11799
  let K : ℕ := ((20 * (r + m) + 1) * r + D - 1) / D
  let base : ℕ := 2 * (m + 1) * K * M + 2
  let Y : ℕ := 2 * base ^ (m + 2)
  have hm64 : 64 ≤ m :=
    (show 64 = 2 ^ 6 by rfl) ▸ Nat.pow_le_pow_right two_pos hl
  obtain ⟨hK_pos, hK_ge, hY_depth, hY_width, hY_mult, hY_clear, hY_elim⟩ :=
    projective_abc_of_Bexp_aux hm64 (by omega : 0 < D) hr2 (by omega : 2 * D < M) rfl rfl rfl
  have hE_bound : (Y : ℝ) ^ (2 ^ 35 * (25 * (15 * r + 18) * (m + 1))) ≤ 2 ^ 2 ^ E := by
    have hY_le_2 : Y ≤ 2 ^ (1 + (m + 2) * B_exp) := by
      calc Y = 2 * base ^ (m + 2) := rfl
        _ ≤ 2 * (2 ^ B_exp) ^ (m + 2) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hB _)
        _ = 2 ^ (1 + (m + 2) * B_exp) := by
            rw [← pow_mul, mul_comm B_exp, pow_add, pow_one]
    have hpow_nat : Y ^ (2 ^ 35 * (25 * (15 * r + 18) * (m + 1))) ≤ 2 ^ (2 ^ E) := by
      calc Y ^ (2 ^ 35 * (25 * (15 * r + 18) * (m + 1)))
          ≤ (2 ^ (1 + (m + 2) * B_exp)) ^ (2 ^ 35 * (25 * (15 * r + 18) * (m + 1))) :=
            Nat.pow_le_pow_left hY_le_2 _
        _ = 2 ^ (2 ^ 35 * 25 * (15 * r + 18) * (m + 1) * (1 + (m + 2) * B_exp)) := by
            rw [← pow_mul]; congr 1; ring
        _ ≤ 2 ^ (2 ^ E) := Nat.pow_le_pow_right two_pos hE
    exact_mod_cast hpow_nat
  exact projective_abc_of_params hl hr2 hK_pos hslope hK_ge hY_depth hY_width hY_mult
    hY_clear hY_elim hE_bound ha hb coprime add_eq

/-! #### Headline Universal Sub-7.375 Rational `abc` Theorems -/

private theorem exact_slope_cert_core {n l D r m q B_exp E : ℕ}
    (hl_def : l = (11799 * (n + 2)) / 3200)
    (hD_def : D = 3200 * l + 6900)
    (hr_def : r = (D * (n + 2)) / 400 + 1)
    (hm_def : m = 2 ^ l)
    (hq_def : q = Nat.log 2 (n + 2) + 1)
    (hB_def : B_exp = 2 * l + 2 * q + 16)
    (hE_def : E = 11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74) :
    6 ≤ l ∧ 2 ≤ r ∧
    ((n + 2) * 11799 < D ∧ 8 * D * (n + 2) ≤ r * (D - (n + 2) * 11799)) ∧
    2 * (m + 1) * (((20 * (r + m) + 1) * r + D - 1) / D) * (2 * D + 11799) + 2 ≤ 2 ^ B_exp ∧
    2 ^ 35 * 25 * (15 * r + 18) * (m + 1) * (1 + (m + 2) * B_exp) ≤ 2 ^ E := by
  have hl7 : 7 ≤ l := by omega
  have hl6 : 6 ≤ l := by omega
  have hD_lo : 29300 ≤ D := by omega
  have hD_gap : 3701 ≤ D - (n + 2) * 11799 ∧ (n + 2) * 11799 < D := by omega
  have hr2 : 2 ≤ r := by
    have hmul : 400 ≤ D * (n + 2) :=
      Nat.mul_le_mul (show 400 ≤ D by omega) (show 1 ≤ n + 2 by omega)
    have hdiv : 1 ≤ (D * (n + 2)) / 400 := by omega
    omega
  have hslope : (n + 2) * 11799 < D ∧ 8 * D * (n + 2) ≤ r * (D - (n + 2) * 11799) := by
    refine ⟨hD_gap.2, ?_⟩
    have hr3200 : 8 * (D * (n + 2)) ≤ r * 3200 := by
      have hdiv := Nat.div_add_mod (D * (n + 2)) 400
      have hmod := Nat.mod_lt (D * (n + 2)) (by norm_num : 0 < 400)
      omega
    have hassoc : 8 * D * (n + 2) = 8 * (D * (n + 2)) := by ring
    rw [hassoc]
    exact hr3200.trans (Nat.mul_le_mul_left r (by omega))
  have hD_ub : D ≤ 15249 * (n + 2) := by omega
  have hr_ub_n : r ≤ 39 * (n + 2) ^ 2 := by
    have h1 : D * (n + 2) ≤ 15249 * (n + 2) ^ 2 := by
      rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_right (n + 2) hD_ub
    have h2 : 4 ≤ (n + 2) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (show 2 ≤ n + 2 by omega) (show 2 ≤ n + 2 by omega)
    have h3 : (D * (n + 2)) / 400 ≤ (15249 * (n + 2) ^ 2) / 400 := Nat.div_le_div_right h1
    omega
  have hm128 : 128 ≤ m :=
    hm_def ▸ (show 128 = 2 ^ 7 by rfl) ▸ Nat.pow_le_pow_right two_pos hl7
  have hr_le_2m : r ≤ 2 * m := by
    by_cases hn4 : n ≤ 3
    · have hcases : ∀ k : ℕ, k ≤ 3 →
          ((3200 * ((11799 * (k + 2)) / 3200) + 6900) * (k + 2)) / 400 + 1 ≤
            2 * 2 ^ ((11799 * (k + 2)) / 3200) := by
        intro k hk; interval_cases k <;> norm_num
      have h := hcases n hn4
      rw [← hl_def, ← hD_def, ← hr_def, ← hm_def] at h
      exact h
    · have hl_ge : 3 * (n + 2) + 3 ≤ l := by omega
      have hsq : ∀ k : ℕ, 6 ≤ k → 39 * k ^ 2 ≤ 2 * 2 ^ (3 * k + 3) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have h1 : (k + 1) ^ 2 ≤ 8 * k ^ 2 := by
            rw [sq, sq]
            have hk1 : k + 1 ≤ 2 * k := by omega
            have h4 : (k + 1) * (k + 1) ≤ (2 * k) * (2 * k) := Nat.mul_le_mul hk1 hk1
            have h8 : (2 * k) * (2 * k) = 4 * (k * k) := by ring
            have h8' : 8 * (k * k) = 4 * (k * k) + 4 * (k * k) := by ring
            omega
          have h1' : 39 * (k + 1) ^ 2 ≤ 8 * (39 * k ^ 2) := by
            have := Nat.mul_le_mul_left 39 h1; linarith
          have h2 : 2 * 2 ^ (3 * (k + 1) + 3) = 8 * (2 * 2 ^ (3 * k + 3)) := by
            rw [show 3 * (k + 1) + 3 = (3 * k + 3) + 3 by omega, pow_add]; ring
          omega
      have h1 := hsq (n + 2) (by omega)
      have h2 : 2 * 2 ^ (3 * (n + 2) + 3) ≤ 2 * m :=
        hm_def ▸ Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos hl_ge)
      omega
  have hq2 : 2 ≤ q := by
    have : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le one_lt_two (by omega)
    omega
  have hn2_lt : n + 2 < 2 ^ q := by
    rw [hq_def]; exact Nat.lt_pow_succ_log_self one_lt_two (n + 2)
  have hr_pow : r ≤ 2 ^ (2 * q + 6) := by
    calc r ≤ 39 * (n + 2) ^ 2 := hr_ub_n
      _ ≤ 64 * (2 ^ q) ^ 2 :=
          Nat.mul_le_mul (show 39 ≤ 64 by omega) (Nat.pow_le_pow_left hn2_lt.le 2)
      _ = 2 ^ (2 * q + 6) := by rw [← pow_mul, show 64 = 2 ^ 6 by rfl, ← pow_add]; congr 1; ring
  let K : ℕ := ((20 * (r + m) + 1) * r + D - 1) / D
  have hKD_ub : K * D ≤ (20 * (r + m) + 1) * r + D := by
    have hdiv := Nat.div_mul_le_self ((20 * (r + m) + 1) * r + D - 1) D
    dsimp [K]; omega
  have hM_le_3D : 2 * D + 11799 ≤ 3 * D := by omega
  have hD_le_mr : 3 * D ≤ 5 * m * r := by
    by_cases hn0 : n = 0
    · have h0 : 3 * (3200 * ((11799 * (0 + 2)) / 3200) + 6900) ≤
          5 * 2 ^ ((11799 * (0 + 2)) / 3200) *
            (((3200 * ((11799 * (0 + 2)) / 3200) + 6900) * (0 + 2)) / 400 + 1) := by norm_num
      rw [← hn0, ← hl_def, ← hD_def, ← hr_def, ← hm_def] at h0
      exact h0
    · have hl11 : 11 ≤ l := by omega
      have hm_ge : 2048 ≤ m :=
        hm_def ▸ (show 2048 = 2 ^ 11 by rfl) ▸ Nat.pow_le_pow_right two_pos hl11
      have hD_r : D ≤ 400 * r := by
        have h1 : D ≤ D * (n + 2) := Nat.le_mul_of_pos_right D (by omega)
        have hdiv := Nat.div_add_mod (D * (n + 2)) 400
        have hmod := Nat.mod_lt (D * (n + 2)) (by norm_num : 0 < 400)
        omega
      have h1 : 3 * D ≤ 1200 * r := by omega
      have h2 : 1200 ≤ 5 * m := by omega
      exact h1.trans (Nat.mul_le_mul_right r h2)
  have hKM_ub : K * (2 * D + 11799) ≤ 188 * m * r := by
    have hrm : 20 * (r + m) + 1 ≤ 61 * m := by omega
    have hKD1 : K * D ≤ 61 * m * r + D :=
      hKD_ub.trans (Nat.add_le_add_right (Nat.mul_le_mul_right r hrm) D)
    calc K * (2 * D + 11799) ≤ K * (3 * D) := Nat.mul_le_mul_left K hM_le_3D
      _ = 3 * (K * D) := by ring
      _ ≤ 3 * (61 * m * r + D) := Nat.mul_le_mul_left 3 hKD1
      _ = 183 * m * r + 3 * D := by ring
      _ ≤ 183 * m * r + 5 * m * r := Nat.add_le_add_left hD_le_mr _
      _ = 188 * m * r := by ring
  have hB : 2 * (m + 1) * K * (2 * D + 11799) + 2 ≤ 2 ^ B_exp := by
    have h1 : 2 * (m + 1) * K * (2 * D + 11799) + 2 ≤ 1024 * r * m ^ 2 := by
      have hmul : 2 * (m + 1) * K * (2 * D + 11799) = 2 * (m + 1) * (K * (2 * D + 11799)) := by ring
      rw [hmul]
      have h2 : 2 * (m + 1) ≤ 4 * m := by omega
      have h3 : 4 * m * (188 * m * r) = 752 * r * m ^ 2 := by ring
      have h4 : 2 * (m + 1) * (K * (2 * D + 11799)) ≤ 752 * r * m ^ 2 :=
        (Nat.mul_le_mul h2 hKM_ub).trans_eq h3
      have hpos_rm2 : 1 ≤ r * m ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
      have h5 : 2 ≤ 272 * (r * m ^ 2) := by omega
      have h6 : 752 * r * m ^ 2 + 272 * (r * m ^ 2) = 1024 * r * m ^ 2 := by ring
      omega
    calc 2 * (m + 1) * K * (2 * D + 11799) + 2
        ≤ 1024 * r * m ^ 2 := h1
      _ ≤ 2 ^ 10 * 2 ^ (2 * q + 6) * (2 ^ l) ^ 2 := by
          rw [hm_def]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1024 hr_pow)
      _ = 2 ^ B_exp := by
          rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hE : 2 ^ 35 * 25 * (15 * r + 18) * (m + 1) * (1 + (m + 2) * B_exp) ≤ 2 ^ E := by
    have hDr : 58600 ≤ D * (n + 2) :=
      Nat.mul_le_mul (show 29300 ≤ D by omega) (show 2 ≤ n + 2 by omega)
    have hr18 : 18 ≤ r := by
      have hdiv : 146 ≤ (D * (n + 2)) / 400 := by omega
      omega
    have h15r : 15 * r + 18 ≤ 2 ^ (2 * q + 10) := by
      calc 15 * r + 18 ≤ 16 * r := by omega
        _ ≤ 2 ^ 4 * 2 ^ (2 * q + 6) := Nat.mul_le_mul_left 16 hr_pow
        _ = 2 ^ (2 * q + 10) := by rw [← pow_add]; congr 1; omega
    have hB_ub : B_exp ≤ 2 ^ (q + 4) := by
      have h2l : 2 * l ≤ 8 * (n + 2) := by omega
      have h2q16 : 2 * q + 16 ≤ 8 * 2 ^ q := by
        have hq_le : q ≤ 2 ^ q := Nat.le_of_lt Nat.lt_two_pow_self
        have h4 : 4 ≤ 2 ^ q := (show 4 = 2 ^ 2 by rfl) ▸ Nat.pow_le_pow_right two_pos hq2
        omega
      calc B_exp = 2 * l + (2 * q + 16) := by omega
        _ ≤ 8 * 2 ^ q + 8 * 2 ^ q := by omega
        _ = 2 ^ (q + 4) := by rw [pow_add]; ring
    have hY_exp : 1 + (m + 2) * B_exp ≤ 2 ^ (l + q + 5) := by
      have hB1 : 1 ≤ B_exp := by omega
      have h1 : 1 + (m + 2) * B_exp ≤ (m + 3) * B_exp := by
        have : (m + 3) * B_exp = (m + 2) * B_exp + B_exp := by ring
        omega
      have h2 : (m + 3) * B_exp ≤ (2 * m) * B_exp := Nat.mul_le_mul_right B_exp (by omega)
      calc 1 + (m + 2) * B_exp ≤ 2 * m * B_exp := h1.trans h2
        _ ≤ 2 * 2 ^ l * 2 ^ (q + 4) := by
            rw [hm_def]; exact Nat.mul_le_mul_left (2 * 2 ^ l) hB_ub
        _ = 2 ^ (l + q + 5) := by rw [pow_add, pow_add]; ring
    have hm1 : m + 1 ≤ 2 ^ (l + 1) := by rw [hm_def, pow_succ]; omega
    have hexp_le : 2 * l + 3 * q + 56 ≤ E := by omega
    have h25 : 25 ≤ 2 ^ 5 := by norm_num
    have hstep : 2 ^ 35 * 25 * (15 * r + 18) * (m + 1) * (1 + (m + 2) * B_exp) ≤
        2 ^ 35 * 2 ^ 5 * 2 ^ (2 * q + 10) * 2 ^ (l + 1) * 2 ^ (l + q + 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h25) h15r) hm1) hY_exp
    calc 2 ^ 35 * 25 * (15 * r + 18) * (m + 1) * (1 + (m + 2) * B_exp)
        ≤ 2 ^ 35 * 2 ^ 5 * 2 ^ (2 * q + 10) * 2 ^ (l + 1) * 2 ^ (l + q + 5) := hstep
      _ = 2 ^ (2 * l + 3 * q + 56) := by
          simp only [← pow_add]; congr 1; ring
      _ ≤ 2 ^ E := Nat.pow_le_pow_right two_pos hexp_le
  exact ⟨hl6, hr2, hslope, hB, hE⟩

/-- **Headline Exact-Slope `11799 / 1600 = 7.374375` Rational `abc` Inequality (Logarithmic Form):**
For ALL `n : ℕ` and coprime positive integers `a + b = c`,
`log c ≤ (1 + 1 / (n + 1)) * log rad(a b c) + 2 ^ 2 ^ (11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74)`. -/
theorem abc_log_le_exact_slope_11799_1600 (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) +
      2 ^ 2 ^ (11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74) := by
  obtain ⟨hl6, hr2, hslope, hB, hE⟩ :=
    exact_slope_cert_core (n := n) rfl rfl rfl rfl rfl rfl rfl
  exact projective_abc_of_Bexp hl6 hr2 hslope hB hE ha hb coprime add_eq

/-- Exponential form of `abc_log_le_exact_slope_11799_1600`. -/
theorem abc_le_exp_exact_slope_11799_1600 (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    (c : ℝ) ≤ Real.exp (2 ^ 2 ^ (11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74)) *
      (radical (a * b * c) : ℕ) ^ (1 + 1 / ((n : ℝ) + 1)) := by
  have hc : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← Real.log_le_log_iff hc (by positivity),
    Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp,
    Real.log_rpow (by positivity), add_comm]
  exact abc_log_le_exact_slope_11799_1600 n ha hb coprime add_eq

/-- **Strictly Linear Sub-7.375 (`59 / 8 = 7.375`) Rational `abc` Inequality:**
For ALL `n : ℕ` and coprime positive integers `a + b = c`,
`log c ≤ (1 + 1 / (n + 1)) * log rad(a b c) + 2 ^ 2 ^ (59 * n / 8 + 108)`. -/
theorem abc_log_le_59_div_8 (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) +
      2 ^ 2 ^ (59 * n / 8 + 108) := by
  have hle : 11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74 ≤ 59 * n / 8 + 108 := by
    have hlin : 4800 * Nat.log 2 (n + 2) ≤ n + 54400 := by
      have hbig : ∀ s : ℕ, 20 ≤ s → 4800 * s + 2 ≤ 2 ^ s := by
        intro s hs
        induction s, hs using Nat.le_induction with
        | base => norm_num
        | succ s hs ih =>
          calc 4800 * (s + 1) + 2 ≤ 2 * (4800 * s + 2) := by omega
            _ ≤ 2 * 2 ^ s := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (s + 1) := (pow_succ' 2 s).symm
      have hpow : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
      generalize ht_eq : Nat.log 2 (n + 2) = t at hpow ⊢
      by_cases ht : t ≤ 19
      · clear hbig; interval_cases t <;> (norm_num at hpow; omega)
      · have h2 : 4800 * t + 2 ≤ n + 2 := (hbig t (by omega)).trans hpow
        omega
    have hdiv : (11799 * n + 1600 * (3 * Nat.log 2 (n + 2))) / 1600 ≤
        (11800 * n + 1600 * 34) / 1600 := Nat.div_le_div_right (by omega)
    rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 1600),
        Nat.add_mul_div_left _ _ (by norm_num : 0 < 1600)] at hdiv
    have h59 : 11800 * n / 1600 = 59 * n / 8 := by
      have h1 : 11800 * n = 200 * (59 * n) := by ring
      have h2 : 1600 = 200 * 8 := by norm_num
      rw [h1, h2, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 200)]
    omega
  refine (abc_log_le_exact_slope_11799_1600 n ha hb coprime add_eq).trans ?_
  gcongr; norm_num

/-- **Strictly Linear Sub-7.40 (`37 / 5 = 7.40`) Rational `abc` Inequality:**
For ALL `n : ℕ` and coprime positive integers `a + b = c`,
`log c ≤ (1 + 1 / (n + 1)) * log rad(a b c) + 2 ^ 2 ^ (37 * n / 5 + 92)`. -/
theorem abc_log_le_37_div_5 (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) +
      2 ^ 2 ^ (37 * n / 5 + 92) := by
  have hle : 11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74 ≤ 37 * n / 5 + 92 := by
    have hlin : 4800 * Nat.log 2 (n + 2) ≤ 41 * n + 28800 := by
      have hbig : ∀ s : ℕ, 14 ≤ s → 4800 * s + 82 ≤ 41 * 2 ^ s := by
        intro s hs
        induction s, hs using Nat.le_induction with
        | base => norm_num
        | succ s hs ih =>
          calc 4800 * (s + 1) + 82 ≤ 2 * (4800 * s + 82) := by omega
            _ ≤ 2 * (41 * 2 ^ s) := Nat.mul_le_mul_left 2 ih
            _ = 41 * 2 ^ (s + 1) := by rw [pow_succ']; ring
      have hpow : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
      generalize ht_eq : Nat.log 2 (n + 2) = t at hpow ⊢
      by_cases ht : t ≤ 13
      · clear hbig; interval_cases t <;> (norm_num at hpow; omega)
      · have h2 : 4800 * t + 82 ≤ 41 * (n + 2) :=
          (hbig t (by omega)).trans (Nat.mul_le_mul_left 41 hpow)
        omega
    have hdiv : (11799 * n + 1600 * (3 * Nat.log 2 (n + 2))) / 1600 ≤
        (11840 * n + 1600 * 18) / 1600 := Nat.div_le_div_right (by omega)
    rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 1600),
        Nat.add_mul_div_left _ _ (by norm_num : 0 < 1600)] at hdiv
    have h37 : 11840 * n / 1600 = 37 * n / 5 := by
      have h1 : 11840 * n = 320 * (37 * n) := by ring
      have h2 : 1600 = 320 * 5 := by norm_num
      rw [h1, h2, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 320)]
    omega
  refine (abc_log_le_exact_slope_11799_1600 n ha hb coprime add_eq).trans ?_
  gcongr; norm_num

/-- **Strictly Linear `15 / 2 = 7.50` Rational `abc` Inequality (Beats Upstream `12 n + 89` for
Every `n : ℕ`):**
`log c ≤ (1 + 1 / (n + 1)) * log rad(a b c) + 2 ^ 2 ^ (15 * n / 2 + 85)`. -/
theorem abc_log_le_15_div_2 (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) +
      2 ^ 2 ^ (15 * n / 2 + 85) := by
  have hle : 11799 * n / 1600 + 3 * Nat.log 2 (n + 2) + 74 ≤ 15 * n / 2 + 85 := by
    by_cases hn31 : n ≤ 31
    · interval_cases n <;> norm_num
    · have hlin : 4800 * Nat.log 2 (n + 2) ≤ 201 * n + 17600 := by
        have hbig : ∀ s : ℕ, 12 ≤ s → 4800 * s + 402 ≤ 201 * 2 ^ s := by
          intro s hs
          induction s, hs using Nat.le_induction with
          | base => norm_num
          | succ s hs ih =>
            calc 4800 * (s + 1) + 402 ≤ 2 * (4800 * s + 402) := by omega
              _ ≤ 2 * (201 * 2 ^ s) := Nat.mul_le_mul_left 2 ih
              _ = 201 * 2 ^ (s + 1) := by rw [pow_succ']; ring
        have hpow : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
        generalize ht_eq : Nat.log 2 (n + 2) = t at hpow ⊢
        by_cases ht : t ≤ 11
        · clear hbig; interval_cases t <;> (norm_num at hpow; omega)
        · have h2 : 4800 * t + 402 ≤ 201 * (n + 2) :=
            (hbig t (by omega)).trans (Nat.mul_le_mul_left 201 hpow)
          omega
      have hdiv : (11799 * n + 1600 * (3 * Nat.log 2 (n + 2))) / 1600 ≤
          (12000 * n + 1600 * 11) / 1600 := Nat.div_le_div_right (by omega)
      rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 1600),
          Nat.add_mul_div_left _ _ (by norm_num : 0 < 1600)] at hdiv
      have h15 : 12000 * n / 1600 = 15 * n / 2 := by
        have h1 : 12000 * n = 800 * (15 * n) := by ring
        have h2 : 1600 = 800 * 2 := by norm_num
        rw [h1, h2, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 800)]
      omega
  refine (abc_log_le_exact_slope_11799_1600 n ha hb coprime add_eq).trans ?_
  gcongr; norm_num

/-- Exponential form of `abc_log_le_59_div_8`. -/
theorem abc_le_exp_59_div_8 (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    (c : ℝ) ≤ Real.exp (2 ^ 2 ^ (59 * n / 8 + 108)) *
      (radical (a * b * c) : ℕ) ^ (1 + 1 / ((n : ℝ) + 1)) := by
  have hc : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← Real.log_le_log_iff hc (by positivity),
    Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp,
    Real.log_rpow (by positivity), add_comm]
  exact abc_log_le_59_div_8 n ha hb coprime add_eq

/-- Exponential form of `abc_log_le_15_div_2`. -/
theorem abc_le_exp_15_div_2 (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    (c : ℝ) ≤ Real.exp (2 ^ 2 ^ (15 * n / 2 + 85)) *
      (radical (a * b * c) : ℕ) ^ (1 + 1 / ((n : ℝ) + 1)) := by
  have hc : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← Real.log_le_log_iff hc (by positivity),
    Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp,
    Real.log_rpow (by positivity), add_comm]
  exact abc_log_le_15_div_2 n ha hb coprime add_eq

/-! #### Explicit Point-Evaluated Rational `abc` Cutoffs (`E(42) = 390`, `E(41) = 383`,
`E(15) = 187`, `E(11) = 157`, `E(3) = 94`, `E(1) = 77`, `E(0) = 68`) -/

/-- Exact point cutoff at `n = 0` (`ε = 1`): `E(0) = 68` (vs upstream `89`). -/
theorem abc_log_le_n0 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((0 : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ 68 :=
  projective_abc_of_Bexp (n := 0) (l := 6) (r := 167) (B_exp := 28) (E := 68)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num) ha hb coprime add_eq

/-- Exact point cutoff at `n = 1` (`ε = 1/2`): `E(1) = 77` (vs upstream `101`). -/
theorem abc_log_le_n1 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((1 : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ 77 :=
  projective_abc_of_Bexp (n := 1) (l := 10) (r := 267) (B_exp := 35) (E := 77)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num) ha hb coprime add_eq

/-- Exact point cutoff at `n = 3` (`ε = 1/4`, Erdős #364 / binomial block): `E(3) = 94`. -/
theorem abc_log_le_n3 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((3 : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ 94 :=
  projective_abc_of_Bexp (n := 3) (l := 17) (r := 1064) (B_exp := 51) (E := 94)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num) ha hb coprime add_eq

/-- Exact point cutoff at `n = 5` (`ε = 1/6`, Effective Pillai–Tijdeman / Catalan): `E(5) = 110`. -/
theorem abc_log_le_n5 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((5 : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ 110 :=
  projective_abc_of_Bexp (n := 5) (l := 24) (r := 4235) (B_exp := 67) (E := 110)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num) ha hb coprime add_eq

/-- Exact point cutoff at `n = 11` (`ε = 1/12`, Generalized Beal): `E(11) = 157` (vs upstream `221`). -/
theorem abc_log_le_n11 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((11 : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ 157 :=
  projective_abc_of_Bexp (n := 11) (l := 46) (r := 22478) (B_exp := 113) (E := 157)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num) ha hb coprime add_eq

/-- Exact point cutoff at `n = 15` (`ε = 1/16`, Elliptic duplication): `E(15) = 187`. -/
theorem abc_log_le_n15 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((15 : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ 187 :=
  projective_abc_of_Bexp (n := 15) (l := 61) (r := 18119) (B_exp := 143) (E := 187)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num) ha hb coprime add_eq

set_option exponentiation.threshold 512 in
/-- Exact point cutoff at `n = 41` (`ε = 1/42`, Generalized Fermat–Catalan / Pillai–Tijdeman):
`E(41) = 383` (down from `408` at the three-puncture wall and `581` upstream). -/
theorem abc_log_le_n41 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((41 : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ 383 :=
  projective_abc_of_Bexp (n := 41) (l := 157) (r := 90170) (B_exp := 337) (E := 383)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num) ha hb coprime add_eq

set_option exponentiation.threshold 512 in
/-- Exact point cutoff at `n = 42` (`ε = 1/43`, benchmark): **`E(42) = 390`**
(cutting `25` bits below the three-puncture wall's `415` and `203` bits below upstream's `593`). -/
theorem abc_log_le_n42 {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    Real.log c ≤ (1 + 1 / ((42 : ℝ) + 1)) * Real.log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ 390 :=
  projective_abc_of_Bexp (n := 42) (l := 161) (r := 62425) (B_exp := 345) (E := 390)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num) ha hb coprime add_eq

end RationalAbc

/-! ### Section 4: Obstruction & Negative Control Theorems -/

section NegativeControls

/-- **Conditional `O(m²)` threshold consequence (negative control):** this is a statement about the
hypotheses as given (`le_e`, `le_W`, `hk_elim`), which transcribe the scale chain of stock
`WittVanishing.hasVanishing_of_smallInterpolants`; it is *not* proved here that stock
`hasVanishing_of_smallInterpolants` or `HeightScales` forces those hypotheses, and the closing remark
about changing the core exponent coupling is informal prose, not a formal statement.
Even though `DigitHeight.HeightScales` alone only requires `log S.J ≥ 2^21 * n * log (1000 * n)`
(`Ω(n log n)`), combining the exact scale-chain hypotheses of stock
`WittVanishing.hasVanishing_of_smallInterpolants` (`k^(160 * (s + 3)^2 * a * n) ≤ e`,
`k^3 * e ≤ S.W`, `S.L^(2^21 * n) ≤ S.J`) with `eliminationDegree (r_v * n) N ≤ k` algebraically
forces **`log S.J ≥ 2^16 * (3 + 160 * (s + 3)^2 * a * n) * (r_v * n + 2) * log (r_v * n * N + 2)`**
(`Ω(n^2 log(n N))`, i.e., quadratic in the Witt depth `n = m + 1`). Informally (not formalized), reducing the
doubly exponential outer slope below `2` per bit of `l = log₂ m` requires changing the core
`OneDenominator` / `JetElimination` exponent coupling itself, not merely tuning the atlas. -/
theorem threshold_quadratic_m_wall {F : Type} [Field F] [NumberField F] {n a s k e r_v N : ℕ}
    (S : DigitHeight.HeightScales F n)
    (le_e : k ^ (160 * ((s + 3) ^ 2 * a * n)) ≤ e)
    (le_W : k ^ 3 * e ≤ S.W)
    (hk_elim : eliminationDegree (r_v * n) N ≤ k) :
    (2 ^ 21 * n : ℝ) * Real.log (1000 * n : ℕ) ≤ Real.log S.J ∧
    ((2 ^ 16 * (3 + 160 * ((s + 3) ^ 2 * a * n)) * (r_v * n + 2) : ℕ) : ℝ) *
        Real.log ((r_v * n * N + 2 : ℕ) : ℝ) ≤ Real.log S.J := by
  have h1 : (2 ^ 21 * n : ℝ) * Real.log (1000 * n : ℕ) ≤ Real.log S.J := by
    have hL : ((1000 * n : ℕ) : ℝ) ^ (2 ^ 21 * n) ≤ S.J :=
      (pow_le_pow_left₀ (by positivity) (mod_cast S.le_L) _).trans S.le_J
    have hnd : 0 < 1000 * n := Nat.mul_pos (by norm_num) S.depth_pos
    have hn_pos : (0 : ℝ) < (1000 * n : ℕ) := by exact_mod_cast hnd
    have hlog := Real.log_le_log (pow_pos hn_pos _) hL
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlog
    exact hlog
  have h2 : ((2 ^ 16 * (3 + 160 * ((s + 3) ^ 2 * a * n)) * (r_v * n + 2) : ℕ) : ℝ) *
      Real.log ((r_v * n * N + 2 : ℕ) : ℝ) ≤ Real.log S.J := by
    have hbase_pos : (0 : ℝ) < ((r_v * n * N + 2 : ℕ) : ℝ) := by positivity
    have hW_pow : (S.W : ℝ) ^ (2 ^ 16) ≤ S.J := by
      have hW_eq : (S.W : ℝ) ^ (2 ^ 16) = (S.L : ℝ) ^ (2 ^ 21 * n) := by
        simp only [DigitHeight.HeightScales.W, Nat.cast_pow, ← pow_mul]
        congr 1; ring
      rw [hW_eq]; exact S.le_J
    have hk_pow_W : (k : ℝ) ^ (3 + 160 * ((s + 3) ^ 2 * a * n)) ≤ S.W := by
      have hnat : k ^ (3 + 160 * ((s + 3) ^ 2 * a * n)) ≤ S.W := by
        rw [pow_add]
        exact (Nat.mul_le_mul_left (k ^ 3) le_e).trans le_W
      exact_mod_cast hnat
    have helim_le_k : ((r_v * n * N + 2 : ℕ) : ℝ) ^ (r_v * n + 2) ≤ (k : ℝ) := by
      exact_mod_cast hk_elim
    have hchain : ((r_v * n * N + 2 : ℕ) : ℝ) ^
        (2 ^ 16 * (3 + 160 * ((s + 3) ^ 2 * a * n)) * (r_v * n + 2)) ≤ S.J := by
      calc ((r_v * n * N + 2 : ℕ) : ℝ) ^
            (2 ^ 16 * (3 + 160 * ((s + 3) ^ 2 * a * n)) * (r_v * n + 2))
          = ((((r_v * n * N + 2 : ℕ) : ℝ) ^ (r_v * n + 2)) ^
              (3 + 160 * ((s + 3) ^ 2 * a * n))) ^ (2 ^ 16) := by
              rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ ((k : ℝ) ^ (3 + 160 * ((s + 3) ^ 2 * a * n))) ^ (2 ^ 16) :=
              pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) helim_le_k _) _
        _ ≤ (S.W : ℝ) ^ (2 ^ 16) := pow_le_pow_left₀ (by positivity) hk_pow_W _
        _ ≤ S.J := hW_pow
    have hlog := Real.log_le_log (pow_pos hbase_pos _) hchain
    rwa [Real.log_pow] at hlog
  exact ⟨h1, h2⟩

/-- **Exact Slope Hierarchy Certificate:** Verifies that our formally proven projective slope
`11799 / 1600 = 7.374375` and linear envelopes `59 / 8 = 7.375`, `37 / 5 = 7.40`, `15 / 2 = 7.50`
lie strictly below the 1-variable exact-Gumbel ceiling (`7.552559`), the 1-variable linear-tail
ceiling (`7.644214`), the prior record (`12233 / 1600 = 7.645625`), and stock upstream (`12`). -/
theorem sub_7_5_slope_hierarchy :
    (11799 / 1600 : ℚ) < 59 / 8 ∧
    (59 / 8 : ℚ) < 37 / 5 ∧
    (37 / 5 : ℚ) < 15 / 2 ∧
    (15 / 2 : ℚ) < 7552559 / 1000000 ∧
    (7552559 / 1000000 : ℚ) < 7644214 / 1000000 ∧
    (7644214 / 1000000 : ℚ) < 12233 / 1600 ∧
    (12233 / 1600 : ℚ) < 12 := by
  norm_num

end NegativeControls

end Sub74ProjectiveAbc
