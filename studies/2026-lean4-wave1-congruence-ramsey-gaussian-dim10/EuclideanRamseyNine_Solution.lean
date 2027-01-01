import Mathlib

namespace OAI

noncomputable section
namespace EuclideanRamsey

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Congruent {s d D : ℕ} (a : Fin s → Space d) (b : Fin s → Space D) : Prop :=
  ∀ i j, dist (b i) (b j) = dist (a i) (a j)

def Ramsey {s d : ℕ} (a : Fin s → Space d) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
    ∀ c : Space D → Fin r, ∃ b : Fin s → Space D,
      Congruent a b ∧ ∃ k : Fin r, ∀ i, c (b i) = k

namespace NineStatement

def literalCircleConfig (t : Fin 9 → ℝ) (i : Fin 9) : Space 2 :=
  WithLp.toLp 2 ![(1 - (t i)^2) / (1 + (t i)^2),
    (2 * t i) / (1 + (t i)^2)]

open scoped Matrix
open Complex

set_option maxHeartbeats 1200000

/- The two projections of a lift to the dual numbers give the identity
   and an additive map satisfying Leibniz. No topology on the lift is used. -/
private def LeibnizRule (δ : ℂ →+ ℂ) : Prop :=
  ∀ x y, δ (x * y) = x * δ y + y * δ x

open TrivSqZeroExt in
private theorem liftTangent (A : Type) [CommRing A] [Algebra A ℂ]
    [Algebra.FormallySmooth A ℂ] (f : A →+* TrivSqZeroExt ℂ ℂ)
    (hf : ∀ a, TrivSqZeroExt.fst (f a) = algebraMap A ℂ a) :
    ∃ δ : ℂ →+ ℂ, LeibnizRule δ ∧
      ∀ a, δ (algebraMap A ℂ a) = TrivSqZeroExt.snd (f a) := by
  letI : Algebra A (TrivSqZeroExt ℂ ℂ) := f.toAlgebra
  let g : TrivSqZeroExt ℂ ℂ →ₐ[A] ℂ :=
    { (fstHom ℂ ℂ ℂ).toRingHom with commutes' := hf }
  have hg : Function.Surjective g := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker g) := ⟨2, kerIdeal_sq ℂ ℂ⟩
  let L := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A ℂ) g hg hn
  have hL (x : ℂ) : TrivSqZeroExt.fst (L x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A ℂ) g hg hn x
  let δ := (sndHom ℂ ℂ).toAddMonoidHom.comp L.toRingHom.toAddMonoidHom
  refine ⟨δ, ?_, ?_⟩
  · intro x y
    change TrivSqZeroExt.snd (L (x * y)) = x * δ y + y * δ x
    rw [map_mul, snd_mul, hL, hL]
    change x * δ y + δ x * y = x * δ y + y * δ x
    rw [mul_comm (δ x)]
  · intro a
    exact congrArg TrivSqZeroExt.snd (L.commutes a)

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem smoothOverGenerators (s : Set ℂ) :
    Algebra.FormallySmooth (Algebra.adjoin ℚ s) ℂ := by
  haveI : Algebra.FormallySmooth (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s) :=
    .of_isLocalization (nonZeroDivisors _)
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis (IntermediateField.adjoin ℚ s) ℂ
  haveI := hb.isAlgebraic_field
  haveI : Algebra.FormallySmooth (IntermediateField.adjoin ℚ s) ℂ :=
    .of_algebraicIndependent_of_isSeparable hb.1
  exact Algebra.FormallySmooth.comp _ (IntermediateField.adjoin ℚ s) _

private theorem prescribe (x v : Fin 7 → ℂ) (hx : AlgebraicIndependent ℚ x) :
    ∃ δ : ℂ →+ ℂ, LeibnizRule δ ∧ ∀ i, δ (x i) = v i := by
  haveI := smoothOverGenerators (Set.range x)
  let u : Fin 7 → TrivSqZeroExt ℂ ℂ := fun i => (x i, v i)
  let f := (MvPolynomial.aeval (R := ℚ) u).comp hx.repr
  have hf (a : Algebra.adjoin ℚ (Set.range x)) :
      TrivSqZeroExt.fst (f a) = algebraMap (Algebra.adjoin ℚ (Set.range x)) ℂ a := by
    change TrivSqZeroExt.fstHom ℚ ℂ ℂ (MvPolynomial.aeval u (hx.repr a)) = _
    rw [MvPolynomial.comp_aeval_apply]
    exact hx.aeval_repr a
  obtain ⟨δ, hd, hδ⟩ := liftTangent _ f.toRingHom hf
  refine ⟨δ, hd, fun i => ?_⟩
  have H := hδ (hx.aevalEquiv (MvPolynomial.X i))
  rw [hx.algebraMap_aevalEquiv, MvPolynomial.aeval_X] at H
  change δ (x i) = TrivSqZeroExt.snd
    (MvPolynomial.aeval u (hx.aevalEquiv.symm (hx.aevalEquiv (MvPolynomial.X i)))) at H
  rw [AlgEquiv.symm_apply_apply, MvPolynomial.aeval_X] at H
  exact H

private def cx (u : ℝ) := (1 - u ^ 2) / (1 + u ^ 2)
private def cy (u : ℝ) := (2 * u) / (1 + u ^ 2)
private def pt (u : ℝ) : Space 2 := WithLp.toLp 2 ![cx u, cy u]
private def node (u : ℝ) : ℂ := cx u + I * cy u

private theorem unit_xy (u : ℝ) : cx u ^ 2 + cy u ^ 2 = 1 := by
  unfold cx cy
  have h : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
  field_simp
  <;> ring

private theorem pt_unit (u : ℝ) : dist (pt u) 0 = 1 := by
  have h : dist (pt u) 0 ^ 2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    change dist (cx u) (0 : ℝ) ^ 2 + dist (cy u) (0 : ℝ) ^ 2 = 1
    simpa only [Real.dist_eq, sub_zero, sq_abs] using unit_xy u
  have hn : 0 ≤ dist (pt u) 0 := dist_nonneg
  nlinarith

private theorem pt_injective : Function.Injective pt := by
  have recover (u : ℝ) : cy u = u * (1 + cx u) := by
    unfold cx cy
    have h : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
    field_simp
    <;> ring
  intro u v huv
  have h₁ : cx u = cx v := congrArg (fun p : Space 2 => p 0) huv
  have h₂ : cy u = cy v := congrArg (fun p : Space 2 => p 1) huv
  rw [recover u, recover v, h₁] at h₂
  refine mul_right_cancel₀ ?_ h₂
  have h : (1 : ℝ) + v ^ 2 ≠ 0 := by positivity
  rw [show 1 + cx v = 2 / (1 + v ^ 2) by unfold cx; field_simp <;> ring]
  positivity

private theorem node_injective : Function.Injective node := by
  intro u v huv
  have h₁ : cx u = cx v := by simpa [node] using congrArg Complex.re huv
  have h₂ : cy u = cy v := by simpa [node] using congrArg Complex.im huv
  exact pt_injective (by unfold pt; rw [h₁, h₂])

private theorem node_pair (u : ℝ) : node u * ((cx u : ℂ) - I * cy u) = 1 := by
  unfold node
  rw [← sq_sub_sq, mul_pow, I_sq]
  have h := congrArg Complex.ofReal (unit_xy u)
  push_cast at h
  linear_combination h

private theorem node_ne (u : ℝ) : node u ≠ 0 :=
  left_ne_zero_of_mul_eq_one (node_pair u)

private theorem node_inv (u : ℝ) : (node u)⁻¹ = (cx u : ℂ) - I * cy u :=
  inv_eq_of_mul_eq_one_right (node_pair u)

private theorem node_ratio (u : ℝ) :
    (1 - I * u) * node u = 1 + I * u := by
  have h : 1 + (u : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + u ^ 2 ≠ 0 by positivity)
  unfold node cx cy
  push_cast
  field_simp
  linear_combination -2 * (u : ℂ) ^ 2 * I_sq

private theorem derive_nodes (t : Fin 7 → ℝ) (ht : AlgebraicIndependent ℚ t) :
    ∃ δ : ℂ →+ ℂ, LeibnizRule δ ∧
      (∀ i, δ (node (t i)) = I * node (t i) ^ 3) ∧
      ∀ i, δ ((node (t i))⁻¹) = -I * node (t i) := by
  have hx : AlgebraicIndependent ℚ (fun i => (t i : ℂ)) :=
    ht.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective
  obtain ⟨δ, hδ, hgen⟩ := prescribe _ (fun i => node (t i) ^ 3 * (1 - I * t i) ^ 2 / 2) hx
  unfold LeibnizRule at hδ
  have h₁ : δ 1 = 0 := by
    have h := hδ 1 1
    rw [one_mul] at h
    linear_combination -h
  have hI : δ I = 0 := by
    have h := hδ I I
    rw [← pow_two, I_sq, map_neg, h₁] at h
    apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 from mul_ne_zero two_ne_zero I_ne_zero)
    linear_combination -h
  have hz (i : Fin 7) : δ (node (t i)) = I * node (t i) ^ 3 := by
    have h := congrArg δ (node_ratio (t i))
    rw [hδ, map_sub, map_add, hδ, h₁, hI, hgen] at h
    have hn : (1 : ℂ) - I * t i ≠ 0 := by
      intro he
      have hh := congrArg Complex.re he
      simp at hh
    apply mul_left_cancel₀ hn
    linear_combination h + (I * node (t i) ^ 3 * (1 - I * t i) / 2) * node_ratio (t i)
  refine ⟨δ, hδ, hz, fun i => ?_⟩
  have hn := node_ne (t i)
  have h := hδ (node (t i)) ((node (t i))⁻¹)
  rw [mul_inv_cancel₀ hn, h₁, hz] at h
  apply mul_left_cancel₀ hn
  linear_combination -h - (I * node (t i) ^ 2) * mul_inv_cancel₀ hn

/- Inverse Vandermonde rows extract coefficients. Rows 0 and 2, shifted
   by one, recover the two directions of any congruent configuration. -/
private theorem moments (z : Fin 7 → ℂ) (hz : Function.Injective z) :
    ∃ w : Fin 7 → Fin 7 → ℂ, ∀ k : Fin 7, ∀ l : ℕ, l < 7 →
      (∑ i, w k i * z i ^ l) = if k.val = l then 1 else 0 := by
  let V := Matrix.vandermonde z
  have hu : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)
  refine ⟨fun k i => V⁻¹ k i, fun k l hl => ?_⟩
  let j : Fin 7 := ⟨l, hl⟩
  change (V⁻¹ * V) k j = _
  rw [Matrix.nonsing_inv_mul V hu, Matrix.one_apply]
  simp only [Fin.ext_iff, j]

private theorem shiftedMoments (z : Fin 7 → ℂ) (hn : ∀ i, z i ≠ 0)
    (w : Fin 7 → Fin 7 → ℂ)
    (hw : ∀ k : Fin 7, ∀ l : ℕ, l < 7 →
      (∑ i, w k i * z i ^ l) = if k.val = l then 1 else 0)
    (k : Fin 7) (hk : k.val ≠ 1) :
    (∑ i, w k i * z i * (z i - z 0)) = (if k.val = 2 then 1 else 0) ∧
    (∑ i, w k i * z i * ((z i)⁻¹ - (z 0)⁻¹)) = (if k.val = 0 then 1 else 0) := by
  have h₁ : (∑ i, w k i * z i) = 0 := by
    simpa only [pow_one, if_neg hk] using hw k 1 (by omega)
  constructor
  · calc
      _ = (∑ i, w k i * z i ^ 2) - (∑ i, w k i * z i) * z 0 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [hw k 2 (by omega), h₁, zero_mul, sub_zero]
  · calc
      _ = (∑ i, w k i * z i ^ 0) - (∑ i, w k i * z i) * (z 0)⁻¹ := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_sub, mul_assoc, mul_inv_cancel₀ (hn i), pow_zero]
      _ = _ := by rw [hw k 0 (by omega), h₁, zero_mul, sub_zero]

private def cv {D : ℕ} (y : Space D) : Fin D → ℂ := fun k => (y k : ℂ)

private theorem cv_dist {D : ℕ} (x y : Space D) :
    (cv x - cv y) ⬝ᵥ (cv x - cv y) = ((dist x y ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.dist_sq_eq, Complex.ofReal_sum]
  unfold dotProduct
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.dist_eq, sq_abs, Complex.ofReal_pow, Complex.ofReal_sub, pow_two]
  <;> rfl

private theorem node_dist (u v : ℝ) :
    ((dist (pt u) (pt v) ^ 2 : ℝ) : ℂ) =
      (node u - node v) * ((node u)⁻¹ - (node v)⁻¹) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, node_inv, node_inv]
  change ((dist (cx u) (cx v) ^ 2 + dist (cy u) (cy v) ^ 2 : ℝ) : ℂ) = _
  simp only [Real.dist_eq, sq_abs, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub, node]
  linear_combination ((cy u : ℂ) - cy v) ^ 2 * I_sq

private theorem copyGram {D : ℕ} {t : Fin 7 → ℝ} (b : Fin 7 → Space D)
    (hb : Congruent (fun i => pt (t i)) b) (i j : Fin 7) :
    2 * ((cv (b i) - cv (b 0)) ⬝ᵥ (cv (b j) - cv (b 0))) =
      (node (t i) - node (t 0)) * ((node (t j))⁻¹ - (node (t 0))⁻¹) +
      ((node (t i))⁻¹ - (node (t 0))⁻¹) * (node (t j) - node (t 0)) := by
  have h (p q : Fin 7) :
      (cv (b p) - cv (b q)) ⬝ᵥ (cv (b p) - cv (b q)) =
        (node (t p) - node (t q)) * ((node (t p))⁻¹ - (node (t q))⁻¹) := by
    rw [cv_dist, hb p q]
    exact node_dist _ _
  have hij := h i j
  rw [show cv (b i) - cv (b j) =
      (cv (b i) - cv (b 0)) - (cv (b j) - cv (b 0)) by abel] at hij
  let X := cv (b i) - cv (b 0)
  let Y := cv (b j) - cv (b 0)
  rw [sub_dotProduct X Y, dotProduct_sub X X Y, dotProduct_sub Y X Y, dotProduct_comm Y X] at hij
  linear_combination h i 0 + h j 0 - hij

open scoped ComplexOrder in
private theorem frameOfGram {D : ℕ} (B : Fin 7 → Fin D → ℂ)
    (hs : ∀ i, star (B i) = B i) (d e : Fin 7 → ℂ)
    (hg : ∀ i j, 2 * (B i ⬝ᵥ B j) = d i * e j + e i * d j)
    (u v : Fin 7 → ℂ)
    (hud : (∑ i, u i * d i) = 1) (hue : (∑ i, u i * e i) = 0)
    (hvd : (∑ i, v i * d i) = 0) (hve : (∑ i, v i * e i) = 1) :
    ∃ P Q : Fin D → ℂ, P ⬝ᵥ P = 0 ∧ 2 * (P ⬝ᵥ Q) = 1 ∧
      ∀ i, B i = d i • P + e i • Q := by
  let P := ∑ i, u i • B i
  let Q := ∑ i, v i • B i
  have pair (w : Fin 7 → ℂ) (j : Fin 7) :
      2 * ((∑ i, w i • B i) ⬝ᵥ B j) =
        (∑ i, w i * d i) * e j + (∑ i, w i * e i) * d j := by
    rw [sum_dotProduct, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    linear_combination (w i) * hg i j
  have hp (j) : 2 * (P ⬝ᵥ B j) = e j := by
    simpa only [hud, hue, one_mul, zero_mul, add_zero] using pair u j
  have hq (j) : 2 * (Q ⬝ᵥ B j) = d j := by
    simpa only [hvd, hve, one_mul, zero_mul, zero_add] using pair v j
  have pairP (w : Fin 7 → ℂ) : 2 * (P ⬝ᵥ (∑ i, w i • B i)) = ∑ i, w i * e i := by
    rw [dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    linear_combination (w i) * hp i
  have hpp : 2 * (P ⬝ᵥ P) = 0 := (pairP u).trans hue
  refine ⟨P, Q, (mul_eq_zero.mp hpp).resolve_left two_ne_zero, (pairP v).trans hve, ?_⟩
  intro i
  let W := B i - (d i • P + e i • Q)
  have hw (j : Fin 7) : W ⬝ᵥ B j = 0 := by
    unfold W
    rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    linear_combination hg i j - (d i) * hp j - (e i) * hq j
  apply sub_eq_zero.mp
  change W = 0
  apply dotProduct_self_star_eq_zero.mp
  have hwP : W ⬝ᵥ star P = 0 := by
    simp only [P, star_sum, star_smul, hs, dotProduct_sum, dotProduct_smul, hw, smul_zero,
      Finset.sum_const_zero]
  have hwQ : W ⬝ᵥ star Q = 0 := by
    simp only [Q, star_sum, star_smul, hs, dotProduct_sum, dotProduct_smul, hw, smul_zero,
      Finset.sum_const_zero]
  change W ⬝ᵥ star (B i - (d i • P + e i • Q)) = 0
  rw [star_sub, hs, star_add, star_smul, star_smul, dotProduct_sub, dotProduct_add,
    dotProduct_smul, dotProduct_smul, hw, hwP, hwQ, smul_zero, smul_zero, add_zero, sub_zero]

private theorem copyFrame {D : ℕ} {t : Fin 7 → ℝ} (ht : Function.Injective t)
    (b : Fin 7 → Space D) (hb : Congruent (fun i => pt (t i)) b) :
    ∃ X P Q : Fin D → ℂ, P ⬝ᵥ P = 0 ∧ 2 * (P ⬝ᵥ Q) = 1 ∧
      ∀ i, cv (b i) = X + node (t i) • P + (node (t i))⁻¹ • Q := by
  let B := fun i => cv (b i) - cv (b 0)
  let z := fun i => node (t i)
  have hs (i : Fin 7) : star (B i) = B i := by
    funext k
    change star ((b i k : ℂ) - b 0 k) = (b i k : ℂ) - b 0 k
    simp [Complex.star_def]
  obtain ⟨w, hw⟩ := moments z (node_injective.comp ht)
  have hn (i : Fin 7) : z i ≠ 0 := node_ne (t i)
  have hu := shiftedMoments z hn w hw 2 (by norm_num)
  have hv := shiftedMoments z hn w hw 0 (by norm_num)
  rw [if_pos (show (2 : Fin 7).val = 2 by rfl), if_neg (show (2 : Fin 7).val ≠ 0 by norm_num)] at hu
  rw [if_neg (show (0 : Fin 7).val ≠ 2 by norm_num), if_pos (show (0 : Fin 7).val = 0 by rfl)] at hv
  obtain ⟨P, Q, hpp, hpq, h⟩ := frameOfGram B hs (fun i => z i - z 0)
    (fun i => (z i)⁻¹ - (z 0)⁻¹) (copyGram b hb)
    (fun i => w 2 i * z i) (fun i => w 0 i * z i) hu.1 hu.2 hv.1 hv.2
  refine ⟨cv (b 0) - z 0 • P - (z 0)⁻¹ • Q, P, Q, hpp, hpq, fun i => ?_⟩
  have he := h i
  rw [sub_smul, sub_smul] at he
  calc
    cv (b i) = B i + cv (b 0) := (sub_add_cancel _ _).symm
    _ = _ := by
      rw [he]
      change _ = cv (b 0) - z 0 • P - (z 0)⁻¹ • Q + z i • P + (z i)⁻¹ • Q
      abel

private def dvec {D : ℕ} (δ : ℂ →+ ℂ) (p : Fin D → ℂ) : Fin D → ℂ :=
  fun k => δ (p k)

private theorem tangent_coeff {D : ℕ} {δ : ℂ →+ ℂ} (hδ : LeibnizRule δ)
    (P Q : Fin D → ℂ) (hpp : P ⬝ᵥ P = 0) (hpq : 2 * (P ⬝ᵥ Q) = 1) :
    2 * I * (P ⬝ᵥ (dvec δ P - I • Q)) = 1 := by
  have ht : 2 * (P ⬝ᵥ dvec δ P) = 0 := by
    calc
      _ = δ (P ⬝ᵥ P) := by
        unfold dotProduct
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hδ (P i) (P i), two_mul]
        <;> rfl
      _ = 0 := by rw [hpp, map_zero]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  calc
    _ = I * (2 * (P ⬝ᵥ dvec δ P)) - I ^ 2 * (2 * (P ⬝ᵥ Q)) := by ring
    _ = 1 := by rw [ht, hpq, I_sq]; ring

private theorem tangent_eval {D : ℕ} {δ : ℂ →+ ℂ} (hδ : LeibnizRule δ)
    (X P Q : Fin D → ℂ) (z : ℂ) (hn : z ≠ 0)
    (hd : δ z = I * z ^ 3) (hi : δ (z⁻¹) = -I * z) :
    z • dvec δ (X + z • P + z⁻¹ • Q) =
      dvec δ Q + z • dvec δ X + z ^ 2 • (dvec δ P - I • Q) + (I * z ^ 4) • P := by
  funext k
  simp only [dvec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add,
    hδ z (P k), hδ (z⁻¹) (Q k), hd, hi]
  linear_combination δ (Q k) * mul_inv_cancel₀ hn

/- Multiplying the bilinear square by z² leaves a monic polynomial of
   degree six. Its coefficients below degree six may vary with the copy. -/
private theorem square_eval {D : ℕ} (A B C P : Fin D → ℂ) (z : ℂ)
    (hpp : P ⬝ᵥ P = 0) (hpc : 2 * I * (P ⬝ᵥ C) = 1) :
    let V := A + z • B + z ^ 2 • C + (I * z ^ 4) • P
    V ⬝ᵥ V =
      (A ⬝ᵥ A) * z ^ 0 +
      (A ⬝ᵥ B + B ⬝ᵥ A) * z ^ 1 +
      (B ⬝ᵥ B + A ⬝ᵥ C + C ⬝ᵥ A) * z ^ 2 +
      (B ⬝ᵥ C + C ⬝ᵥ B) * z ^ 3 +
      (C ⬝ᵥ C + I * (P ⬝ᵥ A + A ⬝ᵥ P)) * z ^ 4 +
      (I * (P ⬝ᵥ B + B ⬝ᵥ P)) * z ^ 5 + z ^ 6 := by
  dsimp only
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hpp]
  rw [dotProduct_comm C P]
  linear_combination z ^ 6 * hpc

private theorem extractSix (w z y : Fin 7 → ℂ)
    (hw : ∀ l : ℕ, l < 7 → (∑ i, w i * z i ^ l) = if 6 = l then 1 else 0)
    (a b c d e f : ℂ)
    (h : ∀ i, z i ^ 2 * y i = a * z i ^ 0 + b * z i ^ 1 + c * z i ^ 2 +
      d * z i ^ 3 + e * z i ^ 4 + f * z i ^ 5 + z i ^ 6) :
    ∑ i, w i * z i ^ 2 * y i = 1 := by
  calc
    _ = ∑ i, (a * (w i * z i ^ 0) + b * (w i * z i ^ 1) + c * (w i * z i ^ 2) +
        d * (w i * z i ^ 3) + e * (w i * z i ^ 4) + f * (w i * z i ^ 5) +
        w i * z i ^ 6) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, h]
      ring
    _ = 1 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega),
        hw 4 (by omega), hw 5 (by omega), hw 6 (by omega)]
      norm_num

private def energy {D : ℕ} (δ : ℂ →+ ℂ) (x : Space D) : ℂ :=
  dvec δ (cv x) ⬝ᵥ dvec δ (cv x)

private theorem weighted_copy {D : ℕ} (t : Fin 7 → ℝ) (ht : Function.Injective t)
    {δ : ℂ →+ ℂ} (hδ : LeibnizRule δ)
    (hd : ∀ i, δ (node (t i)) = I * node (t i) ^ 3)
    (hi : ∀ i, δ ((node (t i))⁻¹) = -I * node (t i))
    (w : Fin 7 → ℂ)
    (hw : ∀ l : ℕ, l < 7 → (∑ i, w i * node (t i) ^ l) = if 6 = l then 1 else 0)
    (b : Fin 7 → Space D) (hb : Congruent (fun i => pt (t i)) b) :
    ∑ i, w i * node (t i) ^ 2 * energy δ (b i) = 1 := by
  obtain ⟨X, P, Q, hpp, hpq, h⟩ := copyFrame ht b hb
  let A := dvec δ Q
  let B := dvec δ X
  let C := dvec δ P - I • Q
  refine extractSix w (fun i => node (t i)) (fun i => energy δ (b i)) hw
    (A ⬝ᵥ A) (A ⬝ᵥ B + B ⬝ᵥ A) (B ⬝ᵥ B + A ⬝ᵥ C + C ⬝ᵥ A)
    (B ⬝ᵥ C + C ⬝ᵥ B) (C ⬝ᵥ C + I * (P ⬝ᵥ A + A ⬝ᵥ P))
    (I * (P ⬝ᵥ B + B ⬝ᵥ P)) (fun i => ?_)
  let z := node (t i)
  let v := dvec δ (cv (b i))
  calc
    _ = (z • v) ⬝ᵥ (z • v) := by
      change z ^ 2 * (v ⬝ᵥ v) = _
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, pow_two, mul_assoc]
    _ = _ := by
      unfold v
      rw [h i, tangent_eval hδ X P Q z (node_ne _) (hd i) (hi i)]
      exact square_eval A B C P z hpp (tangent_coeff hδ P Q hpp hpq)

-- Record seven floor residues. Rounding costs at most seven in the sum,
-- while a half turn scaled by 32 is sixteen away from every multiple of 32.
private theorem noColor {a : Fin 7 → Space 2}
    (h : ∀ D : ℕ, ∃ F : Fin 7 → Space D → ℝ,
      (∀ y, ∑ i, F i y = 0) ∧
      (∀ b : Fin 7 → Space D, Congruent a b → ∑ i, F i (b i) = 1 / 2)) :
    ¬ Ramsey a := by
  classical
  intro hr
  let code := Fintype.equivFin (Fin 7 → Fin 32)
  obtain ⟨D, _, hD⟩ := hr (Fintype.card (Fin 7 → Fin 32)) Fintype.one_lt_card
  obtain ⟨F, hz, hc⟩ := h D
  let bin : ℤ → Fin 32 := fun m => ⟨(m % 32).toNat, by omega⟩
  let color : Space D → Fin 7 → Fin 32 := fun y i => bin ⌊32 * F i y⌋
  obtain ⟨b, hb, k, hk⟩ := hD (fun y => code (color y))
  let q : Fin 7 → ℤ := fun i => ⌊32 * F i (b i)⌋ / 32 - ⌊32 * F i (b 0)⌋ / 32
  let e : Fin 7 → ℝ := fun i => 32 * (F i (b i) - F i (b 0)) - 32 * (q i : ℝ)
  have he : ∀ i, -1 ≤ e i ∧ e i ≤ 1 := by
    intro i
    have hcol : color (b i) = color (b 0) := code.injective ((hk i).trans (hk 0).symm)
    have hbini := congrArg Fin.val (congrFun hcol i)
    change (⌊32 * F i (b i)⌋ % 32).toNat = (⌊32 * F i (b 0)⌋ % 32).toNat at hbini
    have hi : ⌊32 * F i (b i)⌋ - ⌊32 * F i (b 0)⌋ = 32 * q i := by
      unfold q
      omega
    have hi' : (⌊32 * F i (b i)⌋ : ℝ) - (⌊32 * F i (b 0)⌋ : ℝ) = 32 * (q i : ℝ) := by
      exact_mod_cast hi
    unfold e
    constructor
    · linarith only [hi', Int.floor_le (32 * F i (b i)), Int.lt_floor_add_one (32 * F i (b 0))]
    · linarith only [hi', Int.floor_le (32 * F i (b 0)), Int.lt_floor_add_one (32 * F i (b i))]
  have hlo : (∑ _i : Fin 7, (-1 : ℝ)) ≤ ∑ i, e i :=
    Finset.sum_le_sum fun i _ => (he i).1
  have hhi : (∑ i, e i) ≤ ∑ _i : Fin 7, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => (he i).2
  have hs : (∑ i, e i) = 32 * (1 / 2 - 0) - 32 * ((∑ i, q i : ℤ) : ℝ) := by
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hc b hb, hz, Int.cast_sum]
  rw [hs] at hlo hhi
  rw [show (∑ _i : Fin 7, (-1 : ℝ)) = -7 by norm_num] at hlo
  rw [show (∑ _i : Fin 7, (1 : ℝ)) = 7 by norm_num] at hhi
  rcases le_or_gt (∑ i, q i) 0 with hq | hq
  · have hn : ((∑ i, q i : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hq
    linarith only [hn, hhi]
  · have hp : (1 : ℤ) ≤ ∑ i, q i := by omega
    have hp' : (1 : ℝ) ≤ ((∑ i, q i : ℤ) : ℝ) := by exact_mod_cast hp
    linarith only [hp', hlo]

/-- Seven independent parameters suffice for the obstruction. -/
theorem seven_circle_configuration (t : Fin 7 → ℝ) (ht : AlgebraicIndependent ℚ t) :
    ¬ Ramsey (fun i : Fin 7 => (WithLp.toLp 2
      ![(1 - (t i)^2) / (1 + (t i)^2), (2 * t i) / (1 + (t i)^2)] : Space 2)) := by
  change ¬ Ramsey (fun i => pt (t i))
  obtain ⟨δ, hδ, hd, hi⟩ := derive_nodes t ht
  obtain ⟨w, hw⟩ := moments (fun i => node (t i)) (node_injective.comp ht.injective)
  have hz : (∑ i, w 6 i * node (t i) ^ 2) = 0 :=
    (hw 6 2 (by omega)).trans (if_neg (by norm_num))
  apply noColor
  intro D
  refine ⟨fun i y => (w 6 i * node (t i) ^ 2 * energy δ y).re / 2, ?_, ?_⟩
  · intro y
    rw [← Finset.sum_div, ← Complex.re_sum, ← Finset.sum_mul, hz, zero_mul,
      Complex.zero_re, zero_div]
  · intro b hb
    rw [← Finset.sum_div, ← Complex.re_sum, weighted_copy t ht.injective hδ hd hi (w 6) (hw 6) b hb,
      Complex.one_re]

/-- Nine algebraically independent real parameters give distinct unit-circle
points whose configuration is not Ramsey. -/
theorem nine_circle_configuration (t : Fin 9 → ℝ)
    (ht : AlgebraicIndependent ℚ t) :
    Function.Injective (literalCircleConfig t) ∧
      (∀ i, dist (literalCircleConfig t i) 0 = 1) ∧
      ¬ Ramsey (literalCircleConfig t) := by
  refine ⟨pt_injective.comp ht.injective, fun i => pt_unit (t i), ?_⟩
  intro hr
  let f : Fin 7 → Fin 9 := fun i => ⟨i.val, by omega⟩
  have hf : Function.Injective f := fun i j h => Fin.ext (congrArg Fin.val h)
  apply seven_circle_configuration (t ∘ f) (ht.comp f hf)
  intro r hr₂
  obtain ⟨D, hD, h⟩ := hr r hr₂
  refine ⟨D, hD, fun c => ?_⟩
  obtain ⟨b, hb, k, hk⟩ := h c
  exact ⟨b ∘ f, fun i j => hb (f i) (f j), k, fun i => hk (f i)⟩

end NineStatement
end EuclideanRamsey

end

end OAI
