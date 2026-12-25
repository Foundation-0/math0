import CauchyBinetFaddeev.CauchyBinet
import CauchyBinetFaddeev.Faddeev
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The quadratic resolvent and rank-one updates

The matrix determinant lemma `det (A + x yᵀ) = det A + y ⬝ᵥ adj A *ᵥ x` is proved for every square
matrix over every commutative ring; Mathlib has it when `det A` is a unit. Together with the adjugate
expansion it gives the change of every `e_p` when one weighted point is added.
-/

namespace CauchyBinetFaddeev

open Matrix Polynomial Finset

variable {κ R : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]

/-- **Quadratic resolvent**: if `1 + t S` is invertible, then
`det (1 + t S) * uᵀ (1 + t S)⁻¹ u = ∑_{m < d} t ^ m * uᵀ B_m(S) u`. -/
theorem thomson_schur_quadratic_resolvent (S : Matrix κ κ R) (t : R) (u : κ → R)
    (h : IsUnit (1 + t • S)) :
    det (1 + t • S) * (u ⬝ᵥ (1 + t • S)⁻¹ *ᵥ u) =
      ∑ m ∈ range (Fintype.card κ), t ^ m * (u ⬝ᵥ faddeevB S m *ᵥ u) := by
  have hdet : IsUnit (det (1 + t • S)) := (isUnit_iff_isUnit_det _).1 h
  rw [← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, Matrix.inv_def, smul_smul,
    Ring.mul_inverse_cancel _ hdet, one_smul, adjugate_one_add_smul, Matrix.sum_mulVec,
    dotProduct_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem det_add_vecMulVec_of_isUnit {A : Matrix κ κ R} (hA : IsUnit (det A)) (x y : κ → R) :
    det (A + vecMulVec x y) = det A + y ⬝ᵥ adjugate A *ᵥ x := by
  rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow hA, det_unique (n := Unit),
    Matrix.add_apply, Matrix.one_apply_eq, mul_add, mul_one, Matrix.inv_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ hA, one_mul,
    Matrix.mul_assoc]
  rfl

theorem det_add_vecMulVec_of_mem_nonZeroDivisors {A : Matrix κ κ R}
    (hA : det A ∈ nonZeroDivisors R) (x y : κ → R) :
    det (A + vecMulVec x y) = det A + y ⬝ᵥ adjugate A *ᵥ x := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hu : IsUnit (det (f.mapMatrix A)) := by
    rw [← RingHom.map_det]
    exact IsLocalization.map_units (FractionRing R) ⟨det A, hA⟩
  have h := det_add_vecMulVec_of_isUnit hu (f ∘ x) (f ∘ y)
  apply hf
  rw [map_add, RingHom.map_det, RingHom.map_det, RingHom.map_dotProduct, map_add]
  convert h using 3
  · ext i j
    simp [vecMulVec_apply]
  · rw [← RingHom.map_adjugate]
    ext i
    exact RingHom.map_mulVec f _ _ i

/-- **Matrix determinant lemma**, with no hypothesis on `A`. -/
theorem det_add_vecMulVec (A : Matrix κ κ R) (x y : κ → R) :
    det (A + vecMulVec x y) = det A + y ⬝ᵥ adjugate A *ᵥ x := by
  have hA : det ((X : R[X]) • (1 : Matrix κ κ R[X]) + A.map C) ∈ nonZeroDivisors R[X] :=
    Monic.mem_nonZeroDivisors (leadingCoeff_det_X_one_add_C A)
  have h := congrArg (evalRingHom 0)
    (det_add_vecMulVec_of_mem_nonZeroDivisors hA (C ∘ x) (C ∘ y))
  have h1 : (evalRingHom (0 : R)).mapMatrix ((X : R[X]) • 1 + A.map C) = A := by
    ext i j
    simp
  have h2 : (evalRingHom (0 : R)).mapMatrix (vecMulVec (C ∘ x) (C ∘ y)) = vecMulVec x y := by
    ext i j
    simp [vecMulVec_apply]
  have h3 : ∀ z : κ → R, evalRingHom (0 : R) ∘ C ∘ z = z := fun z => by
    ext i
    simp
  have h4 : ∀ M : Matrix κ κ R[X], evalRingHom (0 : R) ∘ (M *ᵥ (C ∘ x)) =
      (evalRingHom (0 : R)).mapMatrix M *ᵥ x := fun M => by
    ext i
    rw [Function.comp_apply, RingHom.map_mulVec, h3]
    rfl
  rwa [map_add, RingHom.map_det, RingHom.map_det, map_add, h1, h2, RingHom.map_dotProduct, h3, h4,
    RingHom.map_adjugate, h1] at h

/-- **Rank-one bordering identity**
`det (1 + t S + μ u uᵀ) = det (1 + t S) + μ * uᵀ adj (1 + t S) u`. -/
theorem det_rank_one_bordering (S : Matrix κ κ R) (t μ : R) (u : κ → R) :
    det (1 + t • S + μ • vecMulVec u u) =
      det (1 + t • S) + μ * (u ⬝ᵥ adjugate (1 + t • S) *ᵥ u) := by
  rw [← smul_vecMulVec, det_add_vecMulVec, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- The same identity in `R[μ]`: the determinant is affine in `μ`, and `uᵀ adj (1 + t S) u` is the
coefficient of `μ`. -/
theorem det_rank_one_bordering_polynomial (S : Matrix κ κ R) (t : R) (u : κ → R) :
    det ((1 + t • S).map C + (X : R[X]) • (vecMulVec u u).map C) =
      C (det (1 + t • S)) + C (u ⬝ᵥ adjugate (1 + t • S) *ᵥ u) * X := by
  have h1 : (X : R[X]) • (vecMulVec u u).map C = vecMulVec ((X : R[X]) • (C ∘ u)) (C ∘ u) := by
    ext1 i j
    simp only [Matrix.smul_apply, Matrix.map_apply, vecMulVec_apply, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, C_mul, mul_assoc]
  have h2 : (adjugate (1 + t • S)).map C = adjugate ((1 + t • S).map C) :=
    RingHom.map_adjugate (C : R →+* R[X]) _
  have h3 : C (det (1 + t • S)) = det ((1 + t • S).map C) := RingHom.map_det (C : R →+* R[X]) _
  have h4 : (adjugate (1 + t • S)).map C *ᵥ (C ∘ u) = C ∘ (adjugate (1 + t • S) *ᵥ u) :=
    funext fun i => (RingHom.map_mulVec (C : R →+* R[X]) (adjugate (1 + t • S)) u i).symm
  rw [h1, det_add_vecMulVec, ← h3, mulVec_smul, dotProduct_smul, ← h2, h4,
    ← RingHom.map_dotProduct, smul_eq_mul, mul_comm]

/-- **Exact update rule.** Adding the weighted point `(c, x)` changes `e_{p+1}` by
`c * xᵀ B_p(S) x`. -/
theorem detCoeff_add_rank_one (S : Matrix κ κ R) (c : R) (x : κ → R) (p : ℕ) :
    detCoeff (S + c • vecMulVec x x) (p + 1) =
      detCoeff S (p + 1) + c * (x ⬝ᵥ faddeevB S p *ᵥ x) := by
  have h1 : (1 : Matrix κ κ R[X]) + (X : R[X]) • (S + c • vecMulVec x x).map C =
      (1 + (X : R[X]) • S.map C) + vecMulVec ((X * C c) • (C ∘ x)) (C ∘ x) := by
    ext1 i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, vecMulVec_apply, smul_eq_mul,
      Pi.smul_apply, Function.comp_apply, map_add, map_mul]
    ring
  have h2 : ((C ∘ x) ⬝ᵥ adjugate (1 + (X : R[X]) • S.map C) *ᵥ (C ∘ x)).coeff p =
      x ⬝ᵥ faddeevB S p *ᵥ x := by
    simp only [dotProduct, mulVec, Function.comp_apply, finsetSum_coeff, coeff_C_mul, coeff_mul_C,
      coeff_adjugate]
  rw [detCoeff, h1, det_add_vecMulVec, mulVec_smul, dotProduct_smul, coeff_add, smul_eq_mul,
    mul_assoc, coeff_X_mul, coeff_C_mul, h2]
  rfl

/-- The quadratic forms `xᵀ B_p(S) x` need only the vectors `S ^ k x` and the `e_k`. -/
theorem quadratic_eq_krylov_sum (S : Matrix κ κ R) (x : κ → R) (p : ℕ) :
    x ⬝ᵥ faddeevB S p *ᵥ x =
      ∑ k ∈ range (p + 1), (-1) ^ k * detCoeff S (p - k) * (x ⬝ᵥ S ^ k *ᵥ x) := by
  rw [faddeevB_eq_sum, Matrix.sum_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- `N + 1` points: appending `(c, x)` to `(w, u)` adds `c • x xᵀ` to the scatter matrix, and the
`e_p` follow the update rule. -/
theorem append_point_update {N : ℕ} (w : Fin N → R) (u : Matrix (Fin N) κ R) (c : R) (x : κ → R) :
    let S := scatter w u
    let S' := scatter (Fin.snoc w c : Fin (N + 1) → R) (of (Fin.snoc (fun i => u i) x))
    S' = S + c • vecMulVec x x ∧
      ∀ p, detCoeff S' (p + 1) = detCoeff S (p + 1) + c * (x ⬝ᵥ faddeevB S p *ᵥ x) := by
  intro S S'
  have h1 : ∀ i : Fin N, (of (Fin.snoc (fun i => u i) x) : Matrix (Fin (N + 1)) κ R) i.castSucc =
      u i := fun i => Fin.snoc_castSucc (α := fun _ => κ → R) x (fun i => u i) i
  have h2 : (of (Fin.snoc (fun i => u i) x) : Matrix (Fin (N + 1)) κ R) (Fin.last N) = x :=
    Fin.snoc_last (α := fun _ => κ → R) x (fun i => u i)
  have h : S' = S + c • vecMulVec x x := by
    simp only [S', S, scatter, Fin.sum_univ_castSucc, h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
  exact ⟨h, fun p => by rw [h, detCoeff_add_rank_one]⟩

/-- **Pushforward form of the quadratic resolvent.** The `λ ^ p` coefficient `xᵀ B_p(S) x` is the
weighted sum over `p`-subsets `I` of the Gram determinants of the points `x, (u i)_{i ∈ I}`. -/
theorem quadratic_eq_bordered_gram_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → R)
    (u : Matrix ι κ R) (x : κ → R) (p : ℕ) :
    x ⬝ᵥ faddeevB (scatter w u) p *ᵥ x =
      ∑ I ∈ univ.powersetCard p, (∏ i ∈ I, w i) *
        det (gram (fun o : Option I => o.elim x fun i => u i)) := by
  let w' : Option ι → R := fun o => o.elim 1 w
  let u' : Matrix (Option ι) κ R := of fun o => o.elim x u
  have hS : scatter w' u' = scatter w u + (1 : R) • vecMulVec x x := by
    rw [scatter, Fintype.sum_option, add_comm]
    rfl
  have huniv : (univ : Finset (Option ι)) = insert none (univ.map Function.Embedding.some) := by
    ext o
    cases o <;> simp
  have hnone : ∀ I : Finset ι, none ∉ I.map Function.Embedding.some := fun I => by simp
  have hold : ∀ I : Finset ι, (∏ o ∈ I.map Function.Embedding.some, w' o) *
      det (of fun a b : I.map Function.Embedding.some => u' a ⬝ᵥ u' b) =
        (∏ i ∈ I, w i) * det (of fun a b : I => u a ⬝ᵥ u b) := fun I => by
    rw [Finset.prod_map, ← det_gram_of_enum u' (f := fun a : I => some (a : ι))
      (fun a b h => Subtype.ext (Option.some_injective _ h)) (fun o => by cases o <;> simp)]
    rfl
  have hnew : ∀ I : Finset ι, (∏ o ∈ insert none (I.map Function.Embedding.some), w' o) *
      det (of fun a b : ↥(insert none (I.map Function.Embedding.some)) => u' a ⬝ᵥ u' b) =
        (∏ i ∈ I, w i) * det (gram (fun o : Option I => o.elim x fun i => u i)) := fun I => by
    rw [Finset.prod_insert (hnone I), Finset.prod_map, ← det_gram_of_enum u'
      (f := Option.map (Subtype.val : I → ι)) (Option.map_injective Subtype.val_injective)
      (fun o => ?_)]
    swap
    · rcases o with _ | i
      · exact ⟨fun _ => ⟨none, rfl⟩, fun _ => mem_insert_self _ _⟩
      · refine ⟨fun h => ⟨some ⟨i, by simpa using h⟩, rfl⟩, fun ⟨a, ha⟩ => ?_⟩
        rcases a with _ | a
        · exact absurd ha (by simp)
        · rw [← Option.some_injective _ ha]
          simp
    refine congrArg₂ (· * ·) (one_mul _) (congrArg det ?_)
    ext a b
    cases a <;> cases b <;> rfl
  have hdisj : Disjoint (powersetCard (p + 1) (univ.map Function.Embedding.some))
      ((powersetCard p (univ.map (Function.Embedding.some (α := ι)))).image (insert none)) := by
    rw [Finset.disjoint_left]
    intro J hJ hJ'
    obtain ⟨K, _, rfl⟩ := mem_image.1 hJ'
    exact hnone univ ((mem_powersetCard.1 hJ).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (insert none)
      (powersetCard p (univ.map (Function.Embedding.some (α := ι))) : Set (Finset (Option ι))) := by
    intro J hJ K hK h
    have hJ' : none ∉ J := fun hn => hnone univ ((mem_powersetCard.1 (mem_coe.1 hJ)).1 hn)
    have hK' : none ∉ K := fun hn => hnone univ ((mem_powersetCard.1 (mem_coe.1 hK)).1 hn)
    rw [← erase_insert hJ', ← erase_insert hK', h]
  have h := detCoeff_add_rank_one (scatter w u) 1 x p
  rw [← hS, one_mul, detCoeff, detCoeff, weighted_cauchy_binet_charpoly,
    weighted_cauchy_binet_charpoly, huniv, powersetCard_succ_insert (hnone univ),
    Finset.sum_union hdisj, Finset.sum_image hinj, powersetCard_map, powersetCard_map,
    Finset.sum_map, Finset.sum_map] at h
  exact (add_left_cancel (((congrArg₂ (· + ·) (Finset.sum_congr rfl fun I _ => hold I)
    (Finset.sum_congr rfl fun I _ => hnew I)).symm.trans h))).symm

end CauchyBinetFaddeev
