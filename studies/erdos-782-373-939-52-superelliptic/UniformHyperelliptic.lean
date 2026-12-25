import Lib.Curve.PlaneModel.Genus
import Lib.Pluricanonical.Curve
import New.GeneralType.UniformBounds.Points

/-!
# Uniform cardinality bounds for superelliptic and hyperelliptic curves

We derive an explicit uniform upper bound on the number of `K`-rational points of every
superelliptic curve `y ^ N = f(x)` over a number field `K` with `f` squarefree and
`(N - 1) * deg f > 2 * N`, firing `Uniform.exists_cover_dominatesNoGeneralType` directly against
the superelliptic genus lower bound `Curve.exists_superelliptic_two_le_genus` and
`Curve.hasBigPluricanonicalSystem_one`.

In particular, over `ℚ` every genus-2 hyperelliptic curve `y ^ 2 = f(x)` with `f` squarefree of
degree `5` has at most `ack 9 6` rational points, independently of the coefficients of `f`.
-/

open NumberField Module MvPolynomial Polynomial Polynomial.Bivariate
open IntermediateField Set Curve Uniform AffineVariety

namespace PostAbcErdos

/-- **Uniform superelliptic point bound.** For every number field `K`, every `N`, and every
squarefree polynomial `f ∈ K[X]` with `(N - 1) * deg f > 2 * N`, the affine curve `y ^ N = f(x)`
has at most `ack 9 (max (max N f.natDegree) (max 2 [K : ℚ]) + 1)` points in `K × K`. -/
theorem uniform_superelliptic_encard_le {K : Type} [Field K] [NumberField K]
    {f : K[X]} {N : ℕ} (squarefree : Squarefree f) (large : 2 * N < (N - 1) * f.natDegree) :
    {(x, y) : K × K | y ^ N = f.eval x}.encard ≤
      ack 9 (max (max N f.natDegree) (max 2 (finrank ℚ K)) + 1) := by
  let g := max (max N f.natDegree) (max 2 (finrank ℚ K))
  let k := AlgebraicClosure K
  let i := algebraMap K k
  have : Algebra.IsAlgebraic ℚ k := .trans ℚ K k
  let G : MvPolynomial (Fin 2) k := equivMvPolynomial k (.X ^ N - .C (f.map i))
  have N_ne : N ≠ 0 := by
    rintro rfl
    simp at large
  have coeff_eq (e : Fin 2 →₀ ℕ) : G.coeff e =
      if e 1 = N ∧ e 0 = 0 then 1 else if e 1 = 0 then -(f.map i).coeff (e 0) else 0 := by
    simp only [G, coeff_equivMvPolynomial, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C]
    by_cases h1 : e 1 = N <;> by_cases h2 : e 0 = 0 <;> by_cases h3 : e 1 = 0 <;>
      simp [h1, h2, h3, N_ne, N_ne.symm, Polynomial.coeff_one]
  have degree_le : G.totalDegree ≤ g :=
    MvPolynomial.totalDegree_le_iff_fin_two.2 fun e he ↦ by
      rw [MvPolynomial.mem_support_iff, coeff_eq] at he
      split_ifs at he
      · have hN : N ≤ g := le_trans (le_max_left _ _) (le_max_left _ _)
        omega
      · have hdeg : e 0 ≤ f.natDegree := by
          have := le_natDegree_of_ne_zero (neg_ne_zero.1 he)
          simpa [Polynomial.natDegree_map_eq_of_injective i.injective] using this
        have hf : f.natDegree ≤ g := le_trans (le_max_right _ _) (le_max_left _ _)
        omega
      · exact absurd rfl he
  let X : Set (Fin 2 → k) := {p | MvPolynomial.eval p G = 0}
  have cut : IsCutOutInDegree g X :=
    ⟨{G}, by simpa using degree_le, by ext p; simp [X]⟩
  let Ω : Set k := (IsScalarTower.toAlgHom ℚ K k).toLinearMap.range
  have rank_le : Module.rank ℚ (Submodule.span ℚ Ω) ≤ g := by
    rw [Submodule.span_eq]
    have hd : finrank ℚ K ≤ g := le_trans (le_max_right _ _) (le_max_right _ _)
    calc Module.rank ℚ (IsScalarTower.toAlgHom ℚ K k).toLinearMap.range
        ≤ Module.rank ℚ K := rank_range_le _
      _ = (finrank ℚ K : Cardinal) := (finrank_eq_rank ℚ K).symm
      _ ≤ (g : Cardinal) := by exact_mod_cast hd
  have card_le : 2 ≤ g := le_trans (le_max_left _ _) (le_max_right _ _)
  -- Obtain the plane model and genus lower bound `2 ≤ genus k E` over `k = AlgebraicClosure K`.
  obtain ⟨E, _, _, s, t, model, genus_ge⟩ :=
    exists_superelliptic_two_le_genus (f := f.map i)
      (PerfectField.separable_iff_squarefree.2 squarefree).map (N := N) (by simpa using large)
  have : IsFunctionField k E := model.isFunctionField
  have bigE : FunctionField.IsOfLogGeneralType k E := ⟨_, hasBigPluricanonicalSystem_one genus_ge⟩
  -- Apply the uniform cover theorem over `ℚ ⊆ AlgebraicClosure K`.
  obtain ⟨𝒵, few, cover, members⟩ :=
    exists_cover_dominatesNoGeneralType Rat.specializesToRat rank_le card_le cut le_rfl
  -- Every member `Z ∈ 𝒵` of the cover is a subsingleton (a single point).
  have subsingleton_mem (Z : Set (Fin 2 → k)) (hZ : Z ∈ 𝒵) : Z.Subsingleton := by
    obtain ⟨inside, -, zero⟩ := members Z hZ
    obtain ⟨L, _, _, w, rfl : Z = rationalPoints k w, -⟩ := id zero
    have generic : vanishingIdeal k (rationalPoints k w) = RingHom.ker (MvPolynomial.aeval w) :=
      vanishingIdeal_setOf_specializesOver k w
    have hG_van : MvPolynomial.aeval w G = 0 := by
      have hmem : G ∈ vanishingIdeal k (rationalPoints k w) := fun z hz ↦ inside hz
      rwa [generic, RingHom.mem_ker] at hmem
    have hw_eq : w = ![w 0, w 1] := by
      ext j
      fin_cases j <;> rfl
    by_cases h0 : IsAlgebraic k (w 0)
    · -- When `w 0` is algebraic over `k`, `w 1` is algebraic over `k(w 0)`, hence over `k`,
      -- so `k(w) = ⊥` since `k` is algebraically closed.
      have hpow : w 1 ^ N = (f.map i).aeval (w 0) := by
        have h1 := hG_van
        rw [hw_eq] at h1
        simpa [G, aeval_equivMvPolynomial, sub_eq_zero] using h1
      have h0_bot : w 0 ∈ (⊥ : IntermediateField k L) := by
        have : Algebra.IsAlgebraic k k⟮w 0⟯ :=
          IntermediateField.isAlgebraic_adjoin_simple h0.isIntegral
        have heq : k⟮w 0⟯ = ⊥ := eq_bot_of_isAlgClosed_of_isAlgebraic k⟮w 0⟯
        rw [← heq]
        exact IntermediateField.mem_adjoin_simple_self k (w 0)
      obtain ⟨c0, hc0⟩ := IntermediateField.mem_bot.1 h0_bot
      have h1 : IsAlgebraic k (w 1) := by
        refine ⟨Polynomial.X ^ N - Polynomial.C ((f.map i).eval c0),
          (Polynomial.monic_X_pow_sub_C _ N_ne).ne_zero, ?_⟩
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero, hpow,
          ← hc0]
        rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        simp
      have h1_bot : w 1 ∈ (⊥ : IntermediateField k L) := by
        have : Algebra.IsAlgebraic k k⟮w 1⟯ :=
          IntermediateField.isAlgebraic_adjoin_simple h1.isIntegral
        have heq : k⟮w 1⟯ = ⊥ := eq_bot_of_isAlgClosed_of_isAlgebraic k⟮w 1⟯
        rw [← heq]
        exact IntermediateField.mem_adjoin_simple_self k (w 1)
      have hbot : adjoin k (range w) = ⊥ := by
        rw [eq_bot_iff, adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · exact h0_bot
        · exact h1_bot
      exact subsingleton_rationalPoints hbot
    · -- When `w 0` is transcendental over `k`, `(w 0, w 1)` is a generic point of `G = 0`,
      -- giving an embedding `E →ₐ[k] k(w)`, contradicting `HasLangDimensionZero`.
      have hw_irred : IsIrreducibleEquation G (w 0) (w 1) :=
        { irreducible := model.irreducible
          transcendental := h0
          aeval_eq_zero := by rwa [← hw_eq] }
      obtain ⟨ι, hιs, hιt⟩ := model.exists_algHom hw_irred
      have himg : ∀ u : E, ι u ∈ adjoin k (range w) := by
        let S : IntermediateField k E :=
          { carrier := {u : E | ι u ∈ adjoin k (range w)}
            mul_mem' := fun ha hb ↦ by
              change ι (_ * _) ∈ adjoin k (range w)
              rw [map_mul]; exact mul_mem ha hb
            add_mem' := fun ha hb ↦ by
              change ι (_ + _) ∈ adjoin k (range w)
              rw [map_add]; exact add_mem ha hb
            inv_mem' := fun _ ha ↦ by
              change ι _⁻¹ ∈ adjoin k (range w)
              rw [map_inv₀]; exact inv_mem ha
            algebraMap_mem' := fun c ↦ by
              change ι (algebraMap k E c) ∈ adjoin k (range w)
              rw [ι.commutes]
              exact (adjoin k (range w)).algebraMap_mem c }
        have htop : S = ⊤ := by
          rw [eq_top_iff, ← model.adjoin_eq_top, adjoin_le_iff]
          rintro u (hu | hu)
          · rw [hu]; change ι s ∈ adjoin k (range w)
            rw [hιs]; exact subset_adjoin k (range w) ⟨0, rfl⟩
          · rw [hu]; change ι t ∈ adjoin k (range w)
            rw [hιt]; exact subset_adjoin k (range w) ⟨1, rfl⟩
        intro u
        have hu : u ∈ S := htop.symm ▸ IntermediateField.mem_top
        exact hu
      let j : E →ₐ[k] adjoin k (range w) :=
        { toFun := fun u ↦ ⟨ι u, himg u⟩
          map_one' := Subtype.ext (map_one ι)
          map_mul' := fun a b ↦ Subtype.ext (map_mul ι a b)
          map_zero' := Subtype.ext (map_zero ι)
          map_add' := fun a b ↦ Subtype.ext (map_add ι a b)
          commutes' := fun c ↦ Subtype.ext (ι.commutes c) }
      have halg : Algebra.IsAlgebraic k E := zero.isAlgebraic generic j bigE
      exact False.elim (model.transcendental (halg.isAlgebraic s))
  -- Map `{(x, y) | y^N = f(x)}` injectively into `points Ω X`, and thence into `𝒵`.
  have pts_le : (points Ω X).encard ≤ ack 9 (g + 1) := by
    have maps : MapsTo singleton (points Ω X) 𝒵 := fun y hy ↦ by
      obtain ⟨Z, hZ, mem⟩ := cover hy
      rwa [(subsingleton_mem Z hZ).eq_singleton_of_mem mem] at hZ
    exact (encard_le_encard_of_injOn maps singleton_injective.injOn).trans few
  let emb : K × K → Fin 2 → k := fun p ↦ ![i p.1, i p.2]
  have emb_maps : MapsTo emb {(x, y) : K × K | y ^ N = f.eval x} (points Ω X) := by
    rintro ⟨x, y⟩ hxy
    refine ⟨?_, ?_⟩
    · change MvPolynomial.eval ![i x, i y] G = 0
      rw [show G = equivMvPolynomial k (.X ^ N - .C (f.map i)) from rfl]
      rw [eval_equivMvPolynomial]
      simp only [Polynomial.evalEval_sub, Polynomial.evalEval_pow, Polynomial.evalEval_X,
        Polynomial.evalEval_C, sub_eq_zero, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        ← map_pow]
      exact congrArg i hxy
    · intro j
      fin_cases j
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
  have emb_inj : Function.Injective emb := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    have hx : i x₁ = i x₂ := congrFun h 0
    have hy : i y₁ = i y₂ := congrFun h 1
    exact Prod.ext (i.injective hx) (i.injective hy)
  exact (encard_le_encard_of_injOn emb_maps emb_inj.injOn).trans pts_le

/-- **Uniform genus-2 hyperelliptic point bound over `ℚ`.** Every degree-5 squarefree polynomial
`f ∈ ℚ[X]` defines an affine hyperelliptic curve `y ^ 2 = f(x)` with at most `ack 9 6` rational
points. -/
theorem uniform_hyperelliptic_five_encard_le {f : ℚ[X]} (squarefree : Squarefree f)
    (deg_eq : f.natDegree = 5) :
    {(x, y) : ℚ × ℚ | y ^ 2 = f.eval x}.encard ≤ ack 9 6 := by
  have h := uniform_superelliptic_encard_le (K := ℚ) (f := f) (N := 2) squarefree (by omega)
  have hmax : max (max 2 f.natDegree) (max 2 (finrank ℚ ℚ)) + 1 = 6 := by
    rw [deg_eq, Module.finrank_self]; rfl
  rwa [hmax] at h

end PostAbcErdos
