import DoubleCoverGeneralType
import Theorems.UniformBombieriLang

/-!
# Disproof of Erdős Problem 212 (the Erdős–Ulam problem)

Erdős Problem 212 (Erdős–Ulam, 1945) asks whether there exists a dense subset `u ⊆ ℝ² ≃ ℂ` such
that every pair of distinct points in `u` has rational Euclidean distance.

Following Shaffaf (2018) and Tao (2014), we prove unconditionally that **no such dense subset
exists** (`Erdos212.not_erdos_212`), and in fact establish the stronger algebraic-geometry theorem
(`PostAbcErdos.erdos_ulam_subset_real_algebraic_curve`) that **every** rational-distance subset
`u ⊆ ℂ` is contained in the real zero locus of a nonzero real bivariate polynomial.

## Proof outline
1. If `u` is finite or collinear, it lies on an explicit nonzero real polynomial curve.
2. Otherwise `u` contains three non-collinear points `a, b, c` and five distinct points `q : Fin 5 → ℂ`.
   An orientation-preserving rigid motion `φ z = (z - a) · star (b - a) / dist b a` maps `a ↦ 0`,
   `b ↦ d ∈ ℚ_{>0}`, `c ↦ x_c + i y_c` with `x_c ∈ ℚ`, `y_c ≠ 0`, and `k := y_c² ∈ ℚ_{>0}`.
3. Elementary distance-squaring identities show that for every `z ∈ u`, the shifted point `φ z`,
   its conjugate `star (φ z)`, and the distance product `w(z) := ∏_{j=0}^4 dist(φ z, φ(q j))` all
   lie in the quadratic subfield `K = ℚ(i y_c) ⊆ ℂ` (`[K : ℚ] ≤ 2 ≤ 10`), and satisfy the degree-10
   double-cover surface equation
   `w² = ∏_{j=0}^4 (u - φ(q j)) · ∏_{j=0}^4 (v - star(φ(q j)))`.
4. By `PostAbcErdos.doubleCover_product_quintic_isCutOut_and_dominatesGeneralType` and
   `Theorems.bombieri_lang_uniform_explicit`, all `K`-points of this surface lie on a hypersurface
   `P(u, v, w) = 0` not containing the surface. Eliminating `w` via `mvPoly_div_mod_quad` and
   `prod_quintic_not_sq` yields a nonzero polynomial in `(u, v)`, which pulls back under the
   invertible affine change of variables `(x, y) ↦ (φ(x + i y), star(φ(x + i y)))` to a nonzero
   real bivariate polynomial vanishing on `u`.
5. Since a nonzero real polynomial cannot vanish on a dense subset of `ℂ`, Erdős Problem 212 is
   settled in the negative.

We also prove two sharp boundary controls showing that the two-dimensional density hypothesis is
essential:
- `PostAbcErdos.dense_real_axis_rational_distances`: `ℚ ⊂ ℂ` is dense in the real line and has all
  pairwise distances rational.
- `PostAbcErdos.infinite_unit_circle_rational_distances`: the squared rational unit-circle locus
  `{((1 - q²)/(1 + q²) + (2q/(1 + q²)) i)² | q ∈ ℚ}` is an infinite non-collinear subset of the
  unit circle `‖z‖ = 1` with all pairwise distances rational.
-/

open Complex IntermediateField Metric MvPolynomial

namespace PostAbcErdos

/-! ### Complex distance identities and polynomial real/imaginary projections -/

private lemma sq_dist_eq_re_im (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

private lemma mul_star_eq_dist_sq (z w : ℂ) :
    (z - w) * star (z - w) = ((dist z w : ℂ)) ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.dist_eq, ← Complex.ofReal_pow, Complex.sq_norm]

private lemma exists_nonzero_real_poly_of_complex_vanishing {u : Set ℂ}
    {T : MvPolynomial (Fin 2) ℂ} (hT : T ≠ 0)
    (hvan : ∀ z ∈ u, MvPolynomial.eval ![(z.re : ℂ), (z.im : ℂ)] T = 0) :
    ∃ R : MvPolynomial (Fin 2) ℝ, R ≠ 0 ∧
      ∀ z ∈ u, MvPolynomial.eval ![z.re, z.im] R = 0 := by
  classical
  let rePoly : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ T.support, MvPolynomial.monomial m (T.coeff m).re
  let imPoly : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ T.support, MvPolynomial.monomial m (T.coeff m).im
  have hcoeff_re (m₀ : Fin 2 →₀ ℕ) : rePoly.coeff m₀ = (T.coeff m₀).re := by
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with h
    · rfl
    · simp [not_not.mp h]
  have hcoeff_im (m₀ : Fin 2 →₀ ℕ) : imPoly.coeff m₀ = (T.coeff m₀).im := by
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
    split_ifs with h
    · rfl
    · simp [not_not.mp h]
  have heval_re (p : Fin 2 → ℝ) :
      MvPolynomial.eval p rePoly = (MvPolynomial.eval (fun i => (p i : ℂ)) T).re := by
    have hT_eq : T = ∑ m ∈ T.support, MvPolynomial.monomial m (T.coeff m) :=
      MvPolynomial.as_sum T
    conv_rhs => rw [hT_eq]
    simp only [rePoly, map_sum, MvPolynomial.eval_monomial]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod, Finsupp.prod]
    have hprod : (∏ i ∈ m.support, ((p i : ℂ) ^ m i)) =
        ((∏ i ∈ m.support, p i ^ m i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have heval_im (p : Fin 2 → ℝ) :
      MvPolynomial.eval p imPoly = (MvPolynomial.eval (fun i => (p i : ℂ)) T).im := by
    have hT_eq : T = ∑ m ∈ T.support, MvPolynomial.monomial m (T.coeff m) :=
      MvPolynomial.as_sum T
    conv_rhs => rw [hT_eq]
    simp only [imPoly, map_sum, MvPolynomial.eval_monomial]
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod, Finsupp.prod]
    have hprod : (∏ i ∈ m.support, ((p i : ℂ) ^ m i)) =
        ((∏ i ∈ m.support, p i ^ m i : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hvec (z : ℂ) : (fun i : Fin 2 => (![z.re, z.im] i : ℂ)) = ![(z.re : ℂ), (z.im : ℂ)] := by
    ext i; fin_cases i <;> rfl
  have hex : ∃ m₀ : Fin 2 →₀ ℕ, T.coeff m₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hT
    ext m₀
    exact hall m₀
  obtain ⟨m₀, hm₀⟩ := hex
  by_cases hre : (T.coeff m₀).re ≠ 0
  · refine ⟨rePoly, ?_, fun z hz => ?_⟩
    · intro h0
      have hc := hcoeff_re m₀
      rw [h0] at hc
      exact hre (by simpa using hc.symm)
    · rw [heval_re, hvec z, hvan z hz, Complex.zero_re]
  · have him : (T.coeff m₀).im ≠ 0 := by
      intro him0
      exact hm₀ (Complex.ext (not_not.mp hre) him0)
    refine ⟨imPoly, ?_, fun z hz => ?_⟩
    · intro h0
      have hc := hcoeff_im m₀
      rw [h0] at hc
      exact him (by simpa using hc.symm)
    · rw [heval_im, hvec z, hvan z hz, Complex.zero_im]

/-- Invertible affine change of coordinates `(u, v) = (μ (x + i y - a), star μ (x - i y - star a))`
on `ℂ[X₀, X₁]`, preserving nonzeroness. -/
private lemma pullback_affine_conj_nonzero {μ a : ℂ} (hμ : μ ≠ 0)
    {S : MvPolynomial (Fin 2) ℂ} (hS : S ≠ 0) :
    let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.aeval
        ![MvPolynomial.C μ * (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1 - MvPolynomial.C a),
          MvPolynomial.C (star μ) * (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1 - MvPolynomial.C (star a))]
    ψ S ≠ 0 ∧ ∀ z : ℂ,
      MvPolynomial.eval ![(z.re : ℂ), (z.im : ℂ)] (ψ S) =
        MvPolynomial.eval ![(z - a) * μ, star ((z - a) * μ)] S := by
  intro ψ
  have hsμ : star μ ≠ 0 := fun h => hμ (by simpa using congrArg star h)
  let ψInv : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval
      ![MvPolynomial.C (1 / 2 : ℂ) *
          (MvPolynomial.C μ⁻¹ * MvPolynomial.X 0 + MvPolynomial.C (star μ)⁻¹ * MvPolynomial.X 1 +
            MvPolynomial.C (a + star a)),
        MvPolynomial.C (-Complex.I / 2 : ℂ) *
          (MvPolynomial.C μ⁻¹ * MvPolynomial.X 0 - MvPolynomial.C (star μ)⁻¹ * MvPolynomial.X 1 +
            MvPolynomial.C (a - star a))]
  have hμ' : (MvPolynomial.C μ⁻¹ * MvPolynomial.C μ : MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hμ, map_one]
  have hsμ' : (MvPolynomial.C (star μ)⁻¹ * MvPolynomial.C (star μ) : MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hsμ, map_one]
  have hleft_inv : ψInv.comp ψ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change ψInv (ψ (MvPolynomial.X 0)) = MvPolynomial.X 0
      have hψ0 : ψ (MvPolynomial.X 0) = MvPolynomial.C μ *
          (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1 - MvPolynomial.C a) := by
        simp [ψ]
      have h0 : ψInv (MvPolynomial.X 0) = MvPolynomial.C (1 / 2 : ℂ) *
          (MvPolynomial.C μ⁻¹ * MvPolynomial.X 0 + MvPolynomial.C (star μ)⁻¹ * MvPolynomial.X 1 +
            MvPolynomial.C (a + star a)) := by simp [ψInv]
      have h1 : ψInv (MvPolynomial.X 1) = MvPolynomial.C (-Complex.I / 2 : ℂ) *
          (MvPolynomial.C μ⁻¹ * MvPolynomial.X 0 - MvPolynomial.C (star μ)⁻¹ * MvPolynomial.X 1 +
            MvPolynomial.C (a - star a)) := by simp [ψInv]
      rw [hψ0, map_mul, map_sub, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
        MvPolynomial.aeval_C]
      change MvPolynomial.C μ * (ψInv (MvPolynomial.X 0) +
        MvPolynomial.C Complex.I * ψInv (MvPolynomial.X 1) - MvPolynomial.C a) = MvPolynomial.X 0
      rw [h0, h1]
      have hIhalf : (MvPolynomial.C Complex.I * MvPolynomial.C (-Complex.I / 2 : ℂ) :
          MvPolynomial (Fin 2) ℂ) = MvPolynomial.C (1 / 2 : ℂ) := by
        rw [← map_mul]
        congr 1
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -(1 / 2 : ℂ) * hI
      have hhalf2 : (2 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C (1 / 2 : ℂ) = 1 := by
        rw [show (2 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C 2 from (map_ofNat _ 2).symm,
          ← map_mul]
        norm_num
      have hCadd : (MvPolynomial.C (a + star a) : MvPolynomial (Fin 2) ℂ) =
          MvPolynomial.C a + MvPolynomial.C (star a) := map_add _ _ _
      have hCsub : (MvPolynomial.C (a - star a) : MvPolynomial (Fin 2) ℂ) =
          MvPolynomial.C a - MvPolynomial.C (star a) := map_sub _ _ _
      rw [hCadd, hCsub, ← mul_assoc (MvPolynomial.C Complex.I), hIhalf]
      have hstep :
          MvPolynomial.C μ *
              (MvPolynomial.C (1 / 2 : ℂ) *
                (MvPolynomial.C μ⁻¹ * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) +
                  MvPolynomial.C (star μ)⁻¹ * MvPolynomial.X 1 +
                  (MvPolynomial.C a + MvPolynomial.C (star a))) +
               MvPolynomial.C (1 / 2 : ℂ) *
                (MvPolynomial.C μ⁻¹ * MvPolynomial.X 0 -
                  MvPolynomial.C (star μ)⁻¹ * MvPolynomial.X 1 +
                  (MvPolynomial.C a - MvPolynomial.C (star a))) - MvPolynomial.C a)
          = ((2 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C (1 / 2 : ℂ)) *
              (MvPolynomial.C μ⁻¹ * MvPolynomial.C μ) * MvPolynomial.X 0 +
            ((2 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C (1 / 2 : ℂ) - 1) *
              MvPolynomial.C μ * MvPolynomial.C a := by ring
      rw [hstep, hhalf2, hμ']
      ring
    · change ψInv (ψ (MvPolynomial.X 1)) = MvPolynomial.X 1
      have hψ1 : ψ (MvPolynomial.X 1) = MvPolynomial.C (star μ) *
          (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1 - MvPolynomial.C (star a)) := by
        simp [ψ]
      have h0 : ψInv (MvPolynomial.X 0) = MvPolynomial.C (1 / 2 : ℂ) *
          (MvPolynomial.C μ⁻¹ * MvPolynomial.X 0 + MvPolynomial.C (star μ)⁻¹ * MvPolynomial.X 1 +
            MvPolynomial.C (a + star a)) := by simp [ψInv]
      have h1 : ψInv (MvPolynomial.X 1) = MvPolynomial.C (-Complex.I / 2 : ℂ) *
          (MvPolynomial.C μ⁻¹ * MvPolynomial.X 0 - MvPolynomial.C (star μ)⁻¹ * MvPolynomial.X 1 +
            MvPolynomial.C (a - star a)) := by simp [ψInv]
      rw [hψ1, map_mul, map_sub, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
        MvPolynomial.aeval_C]
      change MvPolynomial.C (star μ) * (ψInv (MvPolynomial.X 0) -
        MvPolynomial.C Complex.I * ψInv (MvPolynomial.X 1) - MvPolynomial.C (star a)) =
          MvPolynomial.X 1
      rw [h0, h1]
      have hIhalf : (MvPolynomial.C Complex.I * MvPolynomial.C (-Complex.I / 2 : ℂ) :
          MvPolynomial (Fin 2) ℂ) = MvPolynomial.C (1 / 2 : ℂ) := by
        rw [← map_mul]
        congr 1
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -(1 / 2 : ℂ) * hI
      have hhalf2 : (2 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C (1 / 2 : ℂ) = 1 := by
        rw [show (2 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C 2 from (map_ofNat _ 2).symm,
          ← map_mul]
        norm_num
      have hCadd : (MvPolynomial.C (a + star a) : MvPolynomial (Fin 2) ℂ) =
          MvPolynomial.C a + MvPolynomial.C (star a) := map_add _ _ _
      have hCsub : (MvPolynomial.C (a - star a) : MvPolynomial (Fin 2) ℂ) =
          MvPolynomial.C a - MvPolynomial.C (star a) := map_sub _ _ _
      rw [hCadd, hCsub, ← mul_assoc (MvPolynomial.C Complex.I), hIhalf]
      have hstep :
          MvPolynomial.C (star μ) *
              (MvPolynomial.C (1 / 2 : ℂ) *
                (MvPolynomial.C μ⁻¹ * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) +
                  MvPolynomial.C (star μ)⁻¹ * MvPolynomial.X 1 +
                  (MvPolynomial.C a + MvPolynomial.C (star a))) -
               MvPolynomial.C (1 / 2 : ℂ) *
                (MvPolynomial.C μ⁻¹ * MvPolynomial.X 0 -
                  MvPolynomial.C (star μ)⁻¹ * MvPolynomial.X 1 +
                  (MvPolynomial.C a - MvPolynomial.C (star a))) - MvPolynomial.C (star a))
          = ((2 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C (1 / 2 : ℂ)) *
              (MvPolynomial.C (star μ)⁻¹ * MvPolynomial.C (star μ)) * MvPolynomial.X 1 +
            ((2 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.C (1 / 2 : ℂ) - 1) *
              MvPolynomial.C (star μ) * MvPolynomial.C (star a) := by ring
      rw [hstep, hhalf2, hsμ']
      ring
  refine ⟨fun h0 => hS ?_, fun z => ?_⟩
  · have h1 := AlgHom.congr_fun hleft_inv S
    simpa [AlgHom.comp_apply, h0] using h1.symm
  · have heval_comp :
        (MvPolynomial.eval ![(z.re : ℂ), (z.im : ℂ)]).comp ψ.toRingHom =
          MvPolynomial.eval ![(z - a) * μ, star ((z - a) * μ)] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ψ]
      · intro i
        fin_cases i
        · dsimp only
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.eval_X]
          show MvPolynomial.eval ![(z.re : ℂ), (z.im : ℂ)] (ψ (MvPolynomial.X 0)) = (z - a) * μ
          have hψ0 : ψ (MvPolynomial.X 0) = MvPolynomial.C μ *
              (MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1 - MvPolynomial.C a) := by
            simp [ψ]
          rw [hψ0]
          simp only [map_mul, map_sub, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
            simpa [mul_comm] using Complex.re_add_im z
          rw [hz, mul_comm]
        · dsimp only
          rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.eval_X]
          show MvPolynomial.eval ![(z.re : ℂ), (z.im : ℂ)] (ψ (MvPolynomial.X 1)) =
            star ((z - a) * μ)
          have hψ1 : ψ (MvPolynomial.X 1) = MvPolynomial.C (star μ) *
              (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1 - MvPolynomial.C (star a)) := by
            simp [ψ]
          rw [hψ1]
          simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsz : (z.re : ℂ) - Complex.I * (z.im : ℂ) = star z := by
            apply Complex.ext <;> simp
          rw [hsz, star_mul, star_sub, mul_comm]
    exact RingHom.congr_fun heval_comp S

/-! ### Non-collinear case via Uniform Bombieri–Lang on the degree-10 double cover -/

private lemma erdos_ulam_surface_elimination {u : Set ℂ} {K : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set ℂ)) ℂ}
    (hrank_le : Module.rank (IntermediateField.adjoin ℚ (∅ : Set ℂ)) K ≤ (10 : ℕ))
    {φ : ℂ → ℂ} (hφ_inj : Function.Injective φ)
    (hφ_dist : ∀ z₁ z₂ : ℂ, dist (φ z₁) (φ z₂) = dist z₁ z₂)
    {q : Fin 5 → ℂ} (hq_inj : Function.Injective q) (hq_mem : ∀ j : Fin 5, q j ∈ u)
    (hdist_rat : ∀ z₁ z₂ : ℂ, z₁ ∈ u → z₂ ∈ u → ∃ r : ℚ, (r : ℝ) = dist z₁ z₂)
    (hrat_mem_K : ∀ r : ℚ, (r : ℂ) ∈ K)
    (hφ_mem_K : ∀ z ∈ u, φ z ∈ K ∧ star (φ z) ∈ K) :
    ∃ S : MvPolynomial (Fin 2) ℂ, S ≠ 0 ∧
      ∀ z ∈ u, MvPolynomial.eval ![φ z, star (φ z)] S = 0 := by
  have hindep_empty : AlgebraicIndepOn ℚ (id : ℂ → ℂ) (∅ : Set ℂ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff]
    intro p hp
    have hconst : p = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
      ext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      rw [MvPolynomial.coeff_C, ite_eq_left rfl]
      rfl
    rw [hconst, MvPolynomial.aeval_C] at hp
    have h0 : MvPolynomial.constantCoeff p = 0 := (algebraMap ℚ ℂ).injective (by simpa using hp)
    rw [hconst, h0, map_zero]
  let u₀ : Fin 5 → ℂ := fun j => φ (q j)
  let v₀ : Fin 5 → ℂ := fun j => star (φ (q j))
  have hu₀ : Function.Injective u₀ := hφ_inj.comp hq_inj
  have hv₀ : Function.Injective v₀ := star_injective.comp hu₀
  let X : Set (Fin 3 → ℂ) :=
    {p | p 2 ^ 2 = (∏ j : Fin 5, (p 0 - u₀ j)) * (∏ j : Fin 5, (p 1 - v₀ j))}
  obtain ⟨hcut, hdom⟩ :=
    doubleCover_product_quintic_isCutOut_and_dominatesGeneralType (k := ℂ) hu₀ hv₀
  obtain ⟨P, -, ⟨p₀, hp₀X, hp₀_ne⟩, hP_van⟩ :=
    Theorems.bombieri_lang_uniform_explicit (d := 10) (N := 3) (by norm_num)
      hindep_empty K hrank_le hcut hdom
  let F₂ : MvPolynomial (Fin 2) ℂ :=
    (∏ j : Fin 5, (MvPolynomial.X 0 - MvPolynomial.C (u₀ j))) *
    (∏ j : Fin 5, (MvPolynomial.X 1 - MvPolynomial.C (v₀ j)))
  let ι₂ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3)
  let G : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2 ^ 2 - ι₂ F₂
  obtain ⟨Q, A, B, hP_decomp⟩ := mvPoly_div_mod_quad F₂ P
  have heval_ι₂ (M : MvPolynomial (Fin 2) ℂ) (p : Fin 3 → ℂ) :
      MvPolynomial.eval p (ι₂ M) = MvPolynomial.eval ![p 0, p 1] M := by
    rw [show ι₂ = MvPolynomial.rename Fin.castSucc from rfl, MvPolynomial.eval_rename]
    have hfun : p ∘ Fin.castSucc = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
    rw [hfun]
  have heval_G (p : Fin 3 → ℂ) (hpX : p ∈ X) : MvPolynomial.eval p G = 0 := by
    simp only [G, map_sub, map_pow, MvPolynomial.eval_X, heval_ι₂, F₂, map_mul, map_prod,
      MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_zero]
    exact hpX
  let S : MvPolynomial (Fin 2) ℂ := A ^ 2 - B ^ 2 * F₂
  have hS_ne : S ≠ 0 := by
    intro hS0
    have hAB : A ^ 2 = B ^ 2 * F₂ := sub_eq_zero.mp hS0
    by_cases hB : B = 0
    · subst hB
      have hA2 : A ^ 2 = 0 := by simpa [zero_pow two_ne_zero] using hAB
      have hA0 : A = 0 := eq_zero_of_pow_eq_zero hA2
      subst hA0
      have : MvPolynomial.eval p₀ P = 0 := by
        rw [hP_decomp]
        change MvPolynomial.eval p₀ (Q * G + ι₂ 0 + ι₂ 0 * MvPolynomial.X 2) = 0
        rw [map_add, map_add, map_mul, heval_G p₀ hp₀X, mul_zero, map_zero, zero_add,
          zero_mul, map_zero, add_zero]
      exact hp₀_ne this
    · let K₀ := FractionRing (MvPolynomial (Fin 2) ℂ)
      let r : K₀ := algebraMap (MvPolynomial (Fin 2) ℂ) K₀ A /
        algebraMap (MvPolynomial (Fin 2) ℂ) K₀ B
      have hBK : algebraMap (MvPolynomial (Fin 2) ℂ) K₀ B ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hB
      have hr_sq : r ^ 2 = algebraMap (MvPolynomial (Fin 2) ℂ) K₀ F₂ := by
        simp only [r, div_pow]
        rw [div_eq_iff (pow_ne_zero 2 hBK)]
        have hmap := congrArg (algebraMap (MvPolynomial (Fin 2) ℂ) K₀) hAB
        simpa only [map_pow, map_mul, mul_comm] using hmap
      exact prod_quintic_not_sq hu₀ r hr_sq
  refine ⟨S, hS_ne, fun z hz => ?_⟩
  let w : ℂ := ∏ j : Fin 5, ((dist (φ z) (u₀ j) : ℂ))
  have hw_sq : w ^ 2 = (∏ j : Fin 5, (φ z - u₀ j)) * (∏ j : Fin 5, (star (φ z) - v₀ j)) := by
    rw [show w = ∏ j : Fin 5, ((dist (φ z) (u₀ j) : ℂ)) from rfl,
      ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h1 : star (φ z) - v₀ j = star (φ z - u₀ j) := by simp [u₀, v₀, star_sub]
    rw [h1, mul_star_eq_dist_sq]
  have hpX : ![φ z, star (φ z), w] ∈ X := by simpa [X] using hw_sq
  have hw_mem_K : w ∈ K := by
    refine prod_mem fun j _ => ?_
    obtain ⟨rj, hrj⟩ := hdist_rat z (q j) hz (hq_mem j)
    have heq : (dist (φ z) (u₀ j) : ℂ) = (rj : ℂ) := by
      rw [show u₀ j = φ (q j) from rfl, hφ_dist z (q j), ← hrj]
      norm_cast
    rw [heq]
    exact hrat_mem_K rj
  have hK_all : ∀ i : Fin 3, (![φ z, star (φ z), w] i) ∈ K := by
    intro i
    fin_cases i
    · exact (hφ_mem_K z hz).1
    · exact (hφ_mem_K z hz).2
    · exact hw_mem_K
  have hP0 : MvPolynomial.eval ![φ z, star (φ z), w] P = 0 := hP_van _ hpX hK_all
  rw [hP_decomp] at hP0
  change MvPolynomial.eval ![φ z, star (φ z), w]
    (Q * G + ι₂ A + ι₂ B * MvPolynomial.X 2) = 0 at hP0
  rw [map_add, map_add, map_mul, map_mul, heval_G _ hpX, mul_zero, zero_add,
    heval_ι₂, heval_ι₂] at hP0
  have hAB_eval : MvPolynomial.eval ![φ z, star (φ z)] A +
      MvPolynomial.eval ![φ z, star (φ z)] B * w = 0 := by
    simpa using hP0
  have hF_eval : MvPolynomial.eval ![φ z, star (φ z)] F₂ = w ^ 2 := by
    simp only [F₂, map_mul, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hw_sq.symm
  simp only [S, map_sub, map_pow, map_mul, hF_eval]
  have hneg : MvPolynomial.eval ![φ z, star (φ z)] A =
      -(MvPolynomial.eval ![φ z, star (φ z)] B * w) := by linear_combination hAB_eval
  rw [hneg]
  ring

/-! ### Main structural theorem: algebraic-curve containment for all rational-distance sets -/

/-- **Algebraic-curve containment for rational-distance subsets of `ℂ` (Shaffaf / Tao).**
Every subset `u ⊆ ℂ` whose pairwise distances are all rational is contained in the real zero locus
of a nonzero bivariate real polynomial `R ∈ ℝ[X, Y]`. -/
theorem erdos_ulam_subset_real_algebraic_curve {u : Set ℂ}
    (hu : u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast) :
    ∃ R : MvPolynomial (Fin 2) ℝ, R ≠ 0 ∧
      ∀ z ∈ u, MvPolynomial.eval ![z.re, z.im] R = 0 := by
  classical
  -- Case 1: `u` is finite.
  by_cases hfin : u.Finite
  · let S : Finset ℂ := hfin.toFinset
    let R : MvPolynomial (Fin 2) ℝ := ∏ p ∈ S, (MvPolynomial.X 0 - MvPolynomial.C p.re)
    have hR_ne : R ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p _ h0 => ?_
      have hev := congrArg (MvPolynomial.eval ![p.re + 1, (0 : ℝ)]) h0
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero,
        map_zero] at hev
      linarith
    refine ⟨R, hR_ne, fun z hz => ?_⟩
    have hzS : z ∈ S := hfin.mem_toFinset.mpr hz
    simp only [R, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero]
    exact Finset.prod_eq_zero hzS (sub_self z.re)
  -- Since `u` is infinite, extract five distinct points `q : Fin 5 → ℂ` in `u`.
  have hinf : u.Infinite := hfin
  obtain ⟨t5, ht5_sub, ht5_card⟩ := hinf.exists_subset_card_eq 5
  let e5 : Fin 5 ≃ t5 := (Fintype.equivFinOfCardEq (by simp [ht5_card])).symm
  let q : Fin 5 → ℂ := fun i => (e5 i).1
  have hq_inj : Function.Injective q := fun i j hij => e5.injective (Subtype.ext hij)
  have hq_mem : ∀ i : Fin 5, q i ∈ u := fun i => ht5_sub (e5 i).2
  -- Case 2: All points of `u` are collinear with `q 0` and `q 1`.
  let a : ℂ := q 0
  let b : ℂ := q 1
  have ha : a ∈ u := hq_mem 0
  have hb : b ∈ u := hq_mem 1
  have hab : a ≠ b := fun h => by have := hq_inj h; omega
  by_cases hcoll : ∀ c ∈ u, ((c - a) * star (b - a)).im = 0
  · let R : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (b.re - a.re) * (MvPolynomial.X 1 - MvPolynomial.C a.im) -
      MvPolynomial.C (b.im - a.im) * (MvPolynomial.X 0 - MvPolynomial.C a.re)
    have hR_ne : R ≠ 0 := by
      intro h0
      have hev1 := congrArg (MvPolynomial.eval ![a.re, a.im + 1]) h0
      have hev0 := congrArg (MvPolynomial.eval ![a.re + 1, a.im]) h0
      simp only [R, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_zero] at hev1 hev0
      have hre0 : a.re = b.re := by linarith
      have him0 : a.im = b.im := by linarith
      exact hab (Complex.ext hre0 him0)
    refine ⟨R, hR_ne, fun z hz => ?_⟩
    have hcz := hcoll z hz
    simp only [R, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have him_eq : ((z - a) * star (b - a)).im =
        (b.re - a.re) * (z.im - a.im) - (b.im - a.im) * (z.re - a.re) := by
      simp only [Complex.star_def, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im]
      ring
    linarith
  -- Case 3: Non-collinear infinite rational-distance set.
  push Not at hcoll
  obtain ⟨c, hc, hnc⟩ := hcoll
  have hdist_rat (z₁ z₂ : ℂ) (h₁ : z₁ ∈ u) (h₂ : z₂ ∈ u) :
      ∃ r : ℚ, (r : ℝ) = dist z₁ z₂ := by
    by_cases h : z₁ = z₂
    · exact ⟨0, by simp [h]⟩
    · exact hu h₁ h₂ h
  have hd_pos : 0 < dist b a := dist_pos.mpr hab.symm
  have hd_ne : (dist b a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  let μ : ℂ := star (b - a) / (dist b a : ℂ)
  have hμ_norm : ‖μ‖ = 1 := by
    simp only [μ, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hd_pos.le,
      ← Complex.dist_eq]
    exact div_self hd_pos.ne'
  have hμ_ne : μ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hμ_norm; norm_num at hμ_norm
  let φ : ℂ → ℂ := fun z => (z - a) * μ
  have hφ_dist (z₁ z₂ : ℂ) : dist (φ z₁) (φ z₂) = dist z₁ z₂ := by
    rw [Complex.dist_eq, Complex.dist_eq]
    have hsub : φ z₁ - φ z₂ = (z₁ - z₂) * μ := by simp only [φ]; ring
    rw [hsub, norm_mul, hμ_norm, mul_one]
  have hφ_inj : Function.Injective φ := fun z₁ z₂ h => by
    have : dist z₁ z₂ = 0 := by rw [← hφ_dist, h, dist_self]
    exact dist_eq_zero.mp this
  obtain ⟨d_q, hd_q⟩ := hdist_rat b a hb ha
  have hd_q_ne : d_q ≠ 0 := fun h0 => hd_pos.ne' (by rw [← hd_q, h0]; simp)
  have hφ_a : φ a = 0 := by simp [φ]
  have hφ_b : φ b = (d_q : ℂ) := by
    have hmul : (b - a) * star (b - a) = ((dist b a : ℂ)) ^ 2 := mul_star_eq_dist_sq b a
    have h1 : φ b = (dist b a : ℂ) := by
      simp only [φ, μ]
      rw [← mul_div_assoc, hmul, sq, mul_div_cancel_right₀ _ hd_ne]
    rw [h1, ← hd_q]
    norm_cast
  let c' : ℂ := φ c
  have hc'_im_ne : c'.im ≠ 0 := by
    have h1 : c'.im = ((c - a) * star (b - a)).im / dist b a := by
      simp only [c', φ, μ, ← mul_div_assoc, Complex.div_ofReal_im]
    rw [h1]
    exact div_ne_zero hnc hd_pos.ne'
  obtain ⟨r₁, hr₁⟩ := hdist_rat c a hc ha
  obtain ⟨r₂, hr₂⟩ := hdist_rat c b hc hb
  have hc'_sq0 : c'.re ^ 2 + c'.im ^ 2 = (r₁ : ℝ) ^ 2 := by
    have h := sq_dist_eq_re_im c' (φ a)
    rw [hφ_dist c a, ← hr₁, hφ_a] at h
    simpa using h.symm
  have hc'_sq1 : (c'.re - (d_q : ℝ)) ^ 2 + c'.im ^ 2 = (r₂ : ℝ) ^ 2 := by
    have h := sq_dist_eq_re_im c' (φ b)
    rw [hφ_dist c b, ← hr₂, hφ_b] at h
    simpa [← Complex.ofReal_ratCast] using h.symm
  let x_c_q : ℚ := (d_q ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d_q)
  have hc'_re : c'.re = (x_c_q : ℝ) := by
    have h2d : (2 * (d_q : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Rat.cast_ne_zero.mpr hd_q_ne)
    have heq : 2 * (d_q : ℝ) * c'.re = (d_q : ℝ) ^ 2 + (r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2 := by
      linarith
    have hdiv : c'.re = ((d_q : ℝ) ^ 2 + (r₁ : ℝ) ^ 2 - (r₂ : ℝ) ^ 2) / (2 * (d_q : ℝ)) :=
      eq_div_of_mul_eq h2d (by linarith)
    rw [hdiv]
    simp [x_c_q]
  let k_q : ℚ := r₁ ^ 2 - x_c_q ^ 2
  have hc'_im_sq : c'.im ^ 2 = (k_q : ℝ) := by
    have h1 : c'.im ^ 2 = (r₁ : ℝ) ^ 2 - (x_c_q : ℝ) ^ 2 := by rw [← hc'_re]; linarith
    rw [h1]
    simp [k_q]
  have hk_q_ne : k_q ≠ 0 := by
    intro h0
    have : c'.im ^ 2 = 0 := by rw [hc'_im_sq, h0]; simp
    exact hc'_im_ne (eq_zero_of_pow_eq_zero this)
  let k0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (∅ : Set ℂ)
  let α : ℂ := Complex.I * (c'.im : ℂ)
  have hα_sq : α ^ 2 = -(k_q : ℂ) := by
    have h1 : α ^ 2 = (Complex.I ^ 2) * ((c'.im : ℂ) ^ 2) := by simp only [α]; ring
    rw [h1, Complex.I_sq, ← Complex.ofReal_pow, hc'_im_sq, Complex.ofReal_ratCast, neg_one_mul]
  let K : IntermediateField k0 ℂ := IntermediateField.adjoin k0 ({α} : Set ℂ)
  have hrat_mem_k0 (r : ℚ) : (r : ℂ) ∈ k0 := by
    have : (r : ℂ) = algebraMap ℚ ℂ r := rfl
    rw [this]
    exact k0.algebraMap_mem r
  have hrat_mem_K (r : ℚ) : (r : ℂ) ∈ K :=
    K.algebraMap_mem ⟨(r : ℂ), hrat_mem_k0 r⟩
  have hα_mem_K : α ∈ K := IntermediateField.subset_adjoin k0 {α} rfl
  have hφ_mem_K (z : ℂ) (hz : z ∈ u) : φ z ∈ K ∧ star (φ z) ∈ K := by
    obtain ⟨s₀, hs₀⟩ := hdist_rat z a hz ha
    obtain ⟨s₁, hs₁⟩ := hdist_rat z b hz hb
    obtain ⟨s₂, hs₂⟩ := hdist_rat z c hz hc
    let z' : ℂ := φ z
    have hz_sq0 : z'.re ^ 2 + z'.im ^ 2 = (s₀ : ℝ) ^ 2 := by
      have h := sq_dist_eq_re_im z' (φ a)
      rw [hφ_dist z a, ← hs₀, hφ_a] at h
      simpa using h.symm
    have hz_sq1 : (z'.re - (d_q : ℝ)) ^ 2 + z'.im ^ 2 = (s₁ : ℝ) ^ 2 := by
      have h := sq_dist_eq_re_im z' (φ b)
      rw [hφ_dist z b, ← hs₁, hφ_b] at h
      simpa [← Complex.ofReal_ratCast] using h.symm
    have hz_sq2 : (z'.re - c'.re) ^ 2 + (z'.im - c'.im) ^ 2 = (s₂ : ℝ) ^ 2 := by
      have h := sq_dist_eq_re_im z' c'
      rw [hφ_dist z c, ← hs₂] at h
      simpa using h.symm
    let x_q : ℚ := (d_q ^ 2 + s₀ ^ 2 - s₁ ^ 2) / (2 * d_q)
    have hz_re : z'.re = (x_q : ℝ) := by
      have h2d : (2 * (d_q : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Rat.cast_ne_zero.mpr hd_q_ne)
      have heq : 2 * (d_q : ℝ) * z'.re = (d_q : ℝ) ^ 2 + (s₀ : ℝ) ^ 2 - (s₁ : ℝ) ^ 2 := by
        linarith
      have hdiv : z'.re = ((d_q : ℝ) ^ 2 + (s₀ : ℝ) ^ 2 - (s₁ : ℝ) ^ 2) / (2 * (d_q : ℝ)) :=
        eq_div_of_mul_eq h2d (by linarith)
      rw [hdiv]
      simp [x_q]
    let t_q : ℚ := (s₀ ^ 2 + r₁ ^ 2 - s₂ ^ 2 - 2 * x_q * x_c_q) / (2 * k_q)
    have hz_im : z'.im = (t_q : ℝ) * c'.im := by
      have h2k : (2 * (k_q : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Rat.cast_ne_zero.mpr hk_q_ne)
      have heq : 2 * z'.im * c'.im =
          (s₀ : ℝ) ^ 2 + (r₁ : ℝ) ^ 2 - (s₂ : ℝ) ^ 2 - 2 * (x_q : ℝ) * (x_c_q : ℝ) := by
        rw [← hz_re, ← hc'_re]
        linarith
      have hmul : 2 * (k_q : ℝ) * z'.im =
          ((s₀ : ℝ) ^ 2 + (r₁ : ℝ) ^ 2 - (s₂ : ℝ) ^ 2 - 2 * (x_q : ℝ) * (x_c_q : ℝ)) * c'.im := by
        rw [← hc'_im_sq]
        linear_combination c'.im * heq
      have hdiv : z'.im =
          (((s₀ : ℝ) ^ 2 + (r₁ : ℝ) ^ 2 - (s₂ : ℝ) ^ 2 - 2 * (x_q : ℝ) * (x_c_q : ℝ)) /
            (2 * (k_q : ℝ))) * c'.im := by
        field_simp [h2k]
        linarith
      rw [hdiv]
      simp [t_q]
    have hz'_eq : z' = (x_q : ℂ) + (t_q : ℂ) * α := by
      have h1 : z' = (z'.re : ℂ) + (z'.im : ℂ) * Complex.I := (Complex.re_add_im z').symm
      rw [h1, hz_re, hz_im]
      simp only [α, Complex.ofReal_mul, Complex.ofReal_ratCast]
      ring
    have hsz'_eq : star z' = (x_q : ℂ) - (t_q : ℂ) * α := by
      rw [hz'_eq, star_add, star_mul, Complex.star_def, map_ratCast, map_ratCast]
      have hstar_α : starRingEnd ℂ α = -α := by simp [α]
      rw [hstar_α]
      ring
    change z' ∈ K ∧ star z' ∈ K
    rw [hsz'_eq, hz'_eq]
    exact ⟨add_mem (hrat_mem_K x_q) (mul_mem (hrat_mem_K t_q) hα_mem_K),
      sub_mem (hrat_mem_K x_q) (mul_mem (hrat_mem_K t_q) hα_mem_K)⟩
  have hα_int : IsIntegral k0 α := by
    let kc : k0 := ⟨(k_q : ℂ), hrat_mem_k0 k_q⟩
    refine ⟨Polynomial.X ^ 2 + Polynomial.C kc, ?_, ?_⟩
    · rw [show Polynomial.X ^ 2 + Polynomial.C kc = Polynomial.X ^ 2 - Polynomial.C (-kc) by
        rw [map_neg, sub_neg_eq_add]]
      exact Polynomial.monic_X_pow_sub_C _ two_ne_zero
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change α ^ 2 + (k_q : ℂ) = 0
      rw [hα_sq, neg_add_cancel]
  have : FiniteDimensional k0 K := IntermediateField.adjoin.finiteDimensional hα_int
  have hrank_le : Module.rank k0 K ≤ (10 : ℕ) := by
    have hfin_eq : Module.finrank k0 K = (minpoly k0 α).natDegree :=
      IntermediateField.adjoin.finrank hα_int
    let kc : k0 := ⟨(k_q : ℂ), hrat_mem_k0 k_q⟩
    let p_min : Polynomial k0 := Polynomial.X ^ 2 + Polynomial.C kc
    have hp_eval : Polynomial.aeval α p_min = 0 := by
      simp only [p_min, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change α ^ 2 + (k_q : ℂ) = 0
      rw [hα_sq, neg_add_cancel]
    have hp_ne : p_min ≠ 0 := by
      have hmon : p_min.Monic := by
        rw [show p_min = Polynomial.X ^ 2 - Polynomial.C (-kc) by
          simp [p_min, map_neg, sub_neg_eq_add]]
        exact Polynomial.monic_X_pow_sub_C _ two_ne_zero
      exact hmon.ne_zero
    have hp_deg : p_min.natDegree = 2 := by
      rw [show p_min = Polynomial.X ^ 2 - Polynomial.C (-kc) by
        simp [p_min, map_neg, sub_neg_eq_add]]
      exact Polynomial.natDegree_X_pow_sub_C (-kc)
    have hdeg_le : Module.finrank k0 K ≤ 10 := by
      rw [hfin_eq]
      have hdvd : minpoly k0 α ∣ p_min := minpoly.dvd k0 α hp_eval
      exact ((Polynomial.natDegree_le_of_dvd hdvd hp_ne).trans hp_deg.le).trans (by norm_num)
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hdeg_le
  obtain ⟨S, hS_ne, hS_van⟩ :=
    erdos_ulam_surface_elimination hrank_le hφ_inj hφ_dist hq_inj hq_mem hdist_rat
      hrat_mem_K hφ_mem_K
  obtain ⟨hT_ne, hT_eval⟩ := pullback_affine_conj_nonzero (a := a) hμ_ne hS_ne
  exact exists_nonzero_real_poly_of_complex_vanishing hT_ne fun z hz => by
    rw [hT_eval z]
    exact hS_van z hz

/-! ### Sharp boundary controls -/

/-- **Control 1 (1D dense line):** The rational points on the real axis form an infinite subset
dense in the real line `{z : ℂ | z.im = 0}` with all pairwise distances rational. -/
theorem dense_real_axis_rational_distances :
    let u : Set ℂ := Set.range (fun q : ℚ => (q : ℂ))
    u.Infinite ∧
    (∀ z : ℂ, z.im = 0 → z ∈ closure u) ∧
    u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by
  intro u
  refine ⟨Set.infinite_range_of_injective Rat.cast_injective, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (sub_lt_self z.re hε)
    refine ⟨(q : ℂ), ⟨q, rfl⟩, ?_⟩
    rw [Complex.dist_eq]
    have hsub : z - (q : ℂ) = ((z.re - (q : ℝ) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hz]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ _
    refine ⟨|q₁ - q₂|, ?_⟩
    rw [Complex.dist_eq]
    have hsub : (q₁ : ℂ) - (q₂ : ℂ) = (((q₁ - q₂ : ℚ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, Rat.cast_abs]

/-- **Control 2 (Infinite non-collinear rational-distance set on the unit circle):**
The squared rational unit-circle parameterization `q ↦ ((1 - q²)/(1 + q²) + (2q/(1 + q²)) i)²`
yields an infinite, non-collinear subset of the unit circle `‖z‖ = 1` with all pairwise distances
rational. -/
theorem infinite_unit_circle_rational_distances :
    let unitRat : ℚ → ℂ := fun q =>
      (((1 - q ^ 2) / (1 + q ^ 2) : ℚ) : ℂ) + (((2 * q) / (1 + q ^ 2) : ℚ) : ℂ) * Complex.I
    let u : Set ℂ := Set.range (fun q : ℚ => (unitRat q) ^ 2)
    u.Infinite ∧
    (∀ z ∈ u, ‖z‖ = 1) ∧
    (∃ a ∈ u, ∃ b ∈ u, ∃ c ∈ u, ((c - a) * star (b - a)).im ≠ 0) ∧
    u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by
  intro unitRat u
  have hre_im (q : ℚ) :
      (unitRat q).re = (((1 - q ^ 2) / (1 + q ^ 2) : ℚ) : ℝ) ∧
      (unitRat q).im = (((2 * q) / (1 + q ^ 2) : ℚ) : ℝ) := by
    let xr : ℝ := ((1 - q ^ 2) / (1 + q ^ 2) : ℚ)
    let yr : ℝ := ((2 * q) / (1 + q ^ 2) : ℚ)
    have hdef : unitRat q = (xr : ℂ) + (yr : ℂ) * Complex.I := by
      simp [unitRat, xr, yr]
    rw [hdef]
    constructor
    · rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  have hnorm_unit (q : ℚ) : ‖unitRat q‖ = 1 := by
    have hsq : ‖unitRat q‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, (hre_im q).1, (hre_im q).2]
      push_cast
      have hd : (1 + (q : ℝ) ^ 2) ≠ 0 := by positivity
      field_simp [hd]
      ring
    nlinarith [norm_nonneg (unitRat q)]
  have hmul_star_unit (q : ℚ) : unitRat q * star (unitRat q) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hnorm_unit q]
    norm_num
  have hre_sq (q : ℚ) :
      ((unitRat q) ^ 2).re = 1 - 8 * (q : ℝ) ^ 2 / (1 + (q : ℝ) ^ 2) ^ 2 := by
    rw [sq, Complex.mul_re, (hre_im q).1, (hre_im q).2]
    push_cast
    have hd : (1 + (q : ℝ) ^ 2) ≠ 0 := by positivity
    field_simp [hd]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun n : ℕ => (unitRat (1 / ((n : ℚ) + 2))) ^ 2) := by
      have hstrict : StrictMono (fun n : ℕ => ((unitRat (1 / ((n : ℚ) + 2))) ^ 2).re) := by
        intro m n hmn
        dsimp only
        rw [hre_sq, hre_sq]
        have hm1 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hlt : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast (by omega : m + 2 < n + 2)
        have hpos_m : (0 : ℝ) < (m : ℝ) + 2 := by linarith
        have hpos_n : (0 : ℝ) < (n : ℝ) + 2 := by linarith
        set a : ℝ := (m : ℝ) + 2
        set b : ℝ := (n : ℝ) + 2
        have h1 : (1 / b : ℝ) ^ 2 / (1 + (1 / b) ^ 2) ^ 2 <
            (1 / a : ℝ) ^ 2 / (1 + (1 / a) ^ 2) ^ 2 := by
          have ha_eq : (1 / a) ^ 2 / (1 + (1 / a) ^ 2) ^ 2 = a ^ 2 / (a ^ 2 + 1) ^ 2 := by
            field_simp [hpos_m.ne']
          have hb_eq : (1 / b) ^ 2 / (1 + (1 / b) ^ 2) ^ 2 = b ^ 2 / (b ^ 2 + 1) ^ 2 := by
            field_simp [hpos_n.ne']
          rw [ha_eq, hb_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
          have hba : 0 < b ^ 2 - a ^ 2 := by nlinarith
          have ha2 : 4 ≤ a ^ 2 := by nlinarith
          have hb2 : 4 ≤ b ^ 2 := by nlinarith
          have hab1 : 0 < a ^ 2 * b ^ 2 - 1 := by nlinarith
          nlinarith [mul_pos hba hab1]
        have hcast_m : (((1 / ((m : ℚ) + 2) : ℚ) : ℝ)) = 1 / a := by simp [a]
        have hcast_n : (((1 / ((n : ℚ) + 2) : ℚ) : ℝ)) = 1 / b := by simp [b]
        rw [hcast_m, hcast_n, mul_div_assoc, mul_div_assoc]
        linarith
      intro m n heq
      exact hstrict.injective (congrArg Complex.re heq)
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨n, rfl⟩
      exact ⟨1 / ((n : ℚ) + 2), rfl⟩)
  · rintro _ ⟨q, rfl⟩
    rw [norm_pow, hnorm_unit q, one_pow]
  · refine ⟨(unitRat 0) ^ 2, ⟨0, rfl⟩, (unitRat 1) ^ 2, ⟨1, rfl⟩,
      (unitRat (1 / 2)) ^ 2, ⟨1 / 2, rfl⟩, ?_⟩
    have h0 : (unitRat 0) ^ 2 = 1 := by simp [unitRat]
    have h1 : (unitRat 1) ^ 2 = -1 := by
      have : unitRat 1 = Complex.I := by simp [unitRat]; norm_num
      rw [this, Complex.I_sq]
    have h2 : (unitRat (1 / 2)) ^ 2 = (-7 / 25 : ℂ) + (24 / 25 : ℂ) * Complex.I := by
      have : unitRat (1 / 2) = (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I := by
        simp [unitRat]; norm_num
      rw [this]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [h0, h1, h2]
    norm_num [Complex.star_def]
  · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ _
    let a₁ : ℚ := (1 - q₁ ^ 2) / (1 + q₁ ^ 2)
    let b₁ : ℚ := (2 * q₁) / (1 + q₁ ^ 2)
    let a₂ : ℚ := (1 - q₂ ^ 2) / (1 + q₂ ^ 2)
    let b₂ : ℚ := (2 * q₂) / (1 + q₂ ^ 2)
    refine ⟨|2 * (b₁ * a₂ - a₁ * b₂)|, ?_⟩
    have hfactor : (unitRat q₁) ^ 2 - (unitRat q₂) ^ 2 =
        unitRat q₁ * unitRat q₂ *
          (unitRat q₁ * star (unitRat q₂) - star (unitRat q₁) * unitRat q₂) := by
      have h1 := hmul_star_unit q₁
      have h2 := hmul_star_unit q₂
      calc (unitRat q₁) ^ 2 - (unitRat q₂) ^ 2
          = (unitRat q₁) ^ 2 * (unitRat q₂ * star (unitRat q₂)) -
            (unitRat q₂) ^ 2 * (unitRat q₁ * star (unitRat q₁)) := by rw [h1, h2]; ring
        _ = unitRat q₁ * unitRat q₂ *
              (unitRat q₁ * star (unitRat q₂) - star (unitRat q₁) * unitRat q₂) := by ring
    have hdiff : unitRat q₁ * star (unitRat q₂) - star (unitRat q₁) * unitRat q₂ =
        (((2 * (b₁ * a₂ - a₁ * b₂) : ℚ) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [(hre_im q₁).1, (hre_im q₁).2, (hre_im q₂).1, (hre_im q₂).2]
      · simp only [Complex.star_def, Complex.sub_im, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          (hre_im q₁).1, (hre_im q₁).2, (hre_im q₂).1, (hre_im q₂).2, a₁, b₁, a₂, b₂]
        push_cast
        ring
    rw [Complex.dist_eq, hfactor, hdiff, norm_mul, norm_mul, norm_mul, hnorm_unit q₁,
      hnorm_unit q₂, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Rat.cast_abs]
    ring

end PostAbcErdos

/-! ### Exact verbatim settlement of Erdős Problem 212 -/

namespace Erdos212

/-- **Disproof of Erdős Problem 212 (the Erdős–Ulam problem).**
There does not exist a dense subset `u ⊆ ℂ` such that all pairwise distances in `u` are rational. -/
theorem not_erdos_212 :
    ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast := by
  rintro ⟨u, hdense, hrat⟩
  obtain ⟨R, hR_ne, hR_van⟩ := PostAbcErdos.erdos_ulam_subset_real_algebraic_curve hrat
  have hex : ∃ p : Fin 2 → ℝ, MvPolynomial.eval p R ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hR_ne (MvPolynomial.funext hall)
  obtain ⟨p, hp_ne⟩ := hex
  let f : ℂ → ℝ := fun z => MvPolynomial.eval ![z.re, z.im] R
  have hf_cont : Continuous f := by
    have hcomp : f = fun z => MvPolynomial.eval (fun i : Fin 2 => ![z.re, z.im] i) R := rfl
    rw [hcomp]
    refine MvPolynomial.continuous_eval R |>.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  have hclosed : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage hf_cont
  have hsub : u ⊆ f ⁻¹' {0} := fun z hz => hR_van z hz
  have huniv : (Set.univ : Set ℂ) ⊆ f ⁻¹' {0} := by
    rw [← hdense.closure_eq]
    exact hclosed.closure_subset_iff.mpr hsub
  let z₀ : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  have hz₀_vec : ![z₀.re, z₀.im] = p := by
    ext i
    fin_cases i <;> simp [z₀]
  have hf0 : f z₀ = 0 := huniv (Set.mem_univ z₀)
  exact hp_ne (by simpa [f, hz₀_vec] using hf0)

end Erdos212
