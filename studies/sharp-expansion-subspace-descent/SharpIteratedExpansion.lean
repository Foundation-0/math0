import AffineExpansion
import PolynomialExpansion

/-!
# Sharp geometric-mean affine expansion, `h(h-1)/(2(n+1))` iterated shifted products,
and arbitrary-degree bivariate rational expansion

Upgrades the three-set affine expansion engine from uniform ambient cardinality
`max(#A, #B, #C) ≤ N` to the exact geometric-mean product volume `(#A * #B * #C)^(1/3)`
with zero threshold bloat (`tower 9 (700 * (n + 1) + finrank ℚ F)`).

As direct consequences:
1. Iterated shifted products sharpen from `h - (h - 1)^2 / (n + 1)` to the exact
   triangular exponent `h - h * (h - 1) / (2 * (n + 1))` for every `h ≥ 2`
   (strictly sharper for all `h ≥ 3`).
2. A kernel-verified negative control proves that the max-budgeted two-sequence game
   cannot reach `3 - 3 / (n + 1)`, certifying that the geometric-mean volume upgrade
   is load-bearing.
3. Coefficient-uniform bivariate expansion lifts from polynomials to arbitrary-degree
   rational functions `P₁(y)/Q₁(y) * a + P₂(y)/Q₂(y)`, including every non-degenerate
   `PGL₂(F)` Möbius family across all four coefficient regimes.
-/

open Finset Real NumberField Module Growth
open scoped BigOperators Pointwise

namespace SharpExpansion

open SumProduct

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

private theorem exp_pow_le_tower_three {k y : ℕ} (lt : 88 * k < y) :
    exp ((11 * k) ^ 8) ≤ tower 3 y := by
  have power_le : 2 * (11 * k) ^ 8 ≤ 2 ^ y := by
    grw [Nat.pow_le_two_pow_mul (11 * _), ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (by omega)
  calc exp ((11 * k) ^ 8) ≤ 2 ^ 2 ^ y := exp_le_two_pow (mod_cast power_le)
    _ ≤ tower 3 y := mod_cast tower_mono (by omega : 2 ≤ 3) le_rfl

/-- **Geometric-mean volume three-set affine expansion.**
Replaces the uniform upper bound `#A, #B, #C ≤ N` in `lt_card_affine_or_lt_card_mul`
by the exact product volume `P = #A * #B * #C` with exponent `-1 / (3 * (n + 1))`,
under the identical tower threshold `tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #A * #B * #C`. -/
theorem lt_card_affine_or_lt_card_mul_volume (ρ : F → Fˣ) (n : ℕ) {A B C : Finset F}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) (hA₀ : 0 ∉ A) (hC₀ : 0 ∉ C)
    (hP : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #A * #B * #C) :
    (#A * #B : ℝ) * ((#A * #B * #C : ℕ) : ℝ) ^ (-(1 / (3 * ((n : ℝ) + 1)))) <
        #(affineImage ρ A B) ∨
      (#A * #C : ℝ) * ((#A * #B * #C : ℕ) : ℝ) ^ (-(1 / (3 * ((n : ℝ) + 1)))) < #(A * C) := by
  by_contra! ⟨hsum, hmul⟩
  set P : ℕ := #A * #B * #C
  have P_pos : 0 < P := mul_pos (mul_pos hA.card_pos hB.card_pos) hC.card_pos
  have hs : 0 < n + 1 := n.succ_pos
  rw [← Nat.cast_add_one, one_div, rpow_neg P.cast_nonneg, le_mul_inv_iff₀' (by positivity)]
    at hsum hmul
  generalize n + 1 = s at *
  obtain ⟨k, k_eq⟩ : ∃ k : ℕ, k = 7 * s := exists_eq
  obtain ⟨y, y_eq⟩ : ∃ y : ℕ, y = 88 * k + finrank ℚ F + 1 := exists_eq
  let u := tower 3 y
  let σ := GrowthScale.fixedTower 5
  let m := σ (y + 20)
  have hu : exp ((11 * k) ^ 8) ≤ u := exp_pow_le_tower_three (by omega)
  have one_le : (1 : ℝ) ≤ k := mod_cast by omega
  have k_le : k ≤ σ y := (le_tower 8 y).trans' (by omega)
  have u_le : u ≤ σ y := tower_mono (by omega) le_rfl
  have hm : k * (2 * u) ≤ m := by small [k_le, u_le]
  have m_le : 6 * (k * (m + 2)) ≤ σ (y + 30) := by small [k_le]
  have top_le : y + 30 ≤ 700 * s + finrank ℚ F := by omega
  have large : 2 ^ σ (y + 30) ≤ P := (tower_mono (k := 9) le_rfl top_le).trans hP
  have le_log : (3 * (k * (m + 2)) : ℝ) ≤ log P := (le_log_iff_exp_le (mod_cast P_pos)).2 <|
    calc exp (3 * (k * (m + 2))) ≤ 2 ^ σ (y + 30) := exp_le_two_pow (by
          have h2 : (2 : ℝ) * (3 * (k * (m + 2))) = (6 * (k * (m + 2)) : ℕ) := by push_cast; ring
          rw [h2]
          exact mod_cast m_le)
      _ ≤ P := mod_cast large
  have space_eq : log #(A ×ˢ B ×ˢ C) = log P := by
    rw [card_product, card_product, ← mul_assoc]
  have saving_eq : k * log ((P : ℝ) ^ ((3 * (s : ℝ))⁻¹)) = (7 / 3 : ℝ) * log P := by
    rw [log_rpow (by positivity), k_eq]
    push_cast
    field
  obtain ⟨τ₀, le_affinePotential⟩ : ∃ τ₀ : Refinement A B C,
      k * (log ((P : ℝ) ^ ((3 * (s : ℝ))⁻¹)) - 1) - 2 * log #(A ×ˢ B ×ˢ C) ≤
        τ₀.affinePotential ρ k m :=
    Refinement.exists_le_affinePotential ρ k m (hA.product (hB.product hC)) (by positivity) hsum hmul
  have large_affinePotential : k * m < τ₀.affinePotential ρ k m := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    linarith
  obtain ⟨τ, stable : IsMaxOn (Refinement.affinePotential ρ k m) Set.univ τ, ω,
    hω : ω ∈ τ.triples, two : 1 < #(τ.piece ω)⟩ :=
    τ₀.exists_isMaxOn_affinePotential large_affinePotential
  obtain ⟨Δ, step_le, many : (2 ^ m : ℕ) < {x | IsUnitNearOne Δ u x}.encard⟩ :=
    τ.affine_many_units (notMem_mono τ.subset hC₀) hu (mod_cast hm) hA₀ one_le stable hω two
  have degree_le : finrank ℚ F ≤ u := (le_tower 3 y).trans' (by omega)
  have few : {x | IsUnitNearOne Δ u x}.encard ≤ (2 ^ m : ℕ) :=
    encard_isUnitNearOne_le_tower degree_le step_le le_rfl
  exact many.not_ge few

/-- **Geometric-mean volume three-set shifted product theorem.** -/
theorem shifted_three_sets_volume (n : ℕ) {t : F} (ht : t ≠ 0) {A B C : Finset F}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (az : 0 ∉ A) (bz : 0 ∉ B) (cz : 0 ∉ C)
    (hP : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #A * #B * #C) :
    (#A * #B : ℝ) * ((#A * #B * #C : ℕ) : ℝ) ^ (-(1 / (3 * ((n : ℝ) + 1)))) <
        #((A.image (· + t)) * B) ∨
      (#A * #C : ℝ) * ((#A * #B * #C : ℕ) : ℝ) ^ (-(1 / (3 * ((n : ℝ) + 1)))) < #(A * C) := by
  let ρ : F → Fˣ := fun x ↦ if hx : x = 0 then 1 else Units.mk0 (x / t) (div_ne_zero hx ht)
  let D := B.image (fun b ↦ t * b)
  have size : #D = #B := card_image_of_injective _ (mul_right_injective₀ ht)
  have sub : affineImage ρ A D ⊆ (A.image (· + t)) * B := by
    intro x hx
    obtain ⟨a, ha, d, hd, rfl⟩ := mem_image₂.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd
    have nz := mul_ne_zero ht (show b ≠ 0 from fun e ↦ bz (e ▸ hb))
    have coeff : (ρ (t * b) : F) = b := by simp [ρ, nz, ht]
    exact mem_mul.mpr ⟨a + t, mem_image_of_mem _ ha, b, hb, by rw [coeff]; ring⟩
  have hP' : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #A * #D * #C := by rwa [size]
  have expand := lt_card_affine_or_lt_card_mul_volume ρ n hA (hB.image _) hC az cz hP'
  rw [size] at expand
  exact expand.imp_left fun h ↦ h.trans_le (Nat.cast_le.mpr (card_le_card sub))

section SharpIterated

omit [NumberField F] in
private theorem nonzero_pow' {S : Finset F} (ha : 0 ∉ S) (k : ℕ) : 0 ∉ S ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    intro hz
    obtain ⟨x, hx, y, hy, e⟩ := mem_mul.mp hz
    rcases mul_eq_zero.mp e with rfl | rfl
    · exact ih hx
    · exact ha hy

omit [NumberField F] in
private theorem card_le_card_pow {S : Finset F} (hS : S.Nonempty) (hz : 0 ∉ S)
    {k : ℕ} (hk : 1 ≤ k) : #S ≤ #(S ^ k) := by
  obtain ⟨s, hs⟩ := hS
  have hs0 : s ≠ 0 := fun e ↦ hz (e ▸ hs)
  have hmem : s ^ (k - 1) ∈ S ^ (k - 1) := by
    induction (k - 1) with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact mul_mem_mul ih hs
  have sub : S.image (fun x ↦ x * s ^ (k - 1)) ⊆ S ^ k := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [show k = (k - 1) + 1 by omega, pow_succ']
    exact mul_mem_mul hx hmem
  calc #S = #(S.image (fun x ↦ x * s ^ (k - 1))) :=
        (card_image_of_injective _ (mul_left_injective₀ (pow_ne_zero _ hs0))).symm
    _ ≤ #(S ^ k) := card_le_card sub

omit [NumberField F] in
private theorem grow_powers_step {S : Finset F} {q : ℝ} (hq : 0 < q) (size : (#S : ℝ) = q)
    (r : ℕ → ℝ) (m : ℕ)
    (step : ∀ i : ℕ, 1 ≤ i → i ≤ m → q ^ (r i) * (#(S ^ i) : ℝ) ≤ #(S * S ^ i)) :
    q ^ (1 + ∑ i ∈ Finset.Icc 1 m, r i) ≤ (#(S ^ (m + 1)) : ℝ) := by
  induction m with
  | zero => simp [size]
  | succ m ih =>
    have sum_split :
        ∑ i ∈ Finset.Icc 1 (m + 1), r i = (∑ i ∈ Finset.Icc 1 m, r i) + r (m + 1) := by
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsub, Finset.sum_insert (by simp), add_comm]
    rw [sum_split, show 1 + ((∑ i ∈ Finset.Icc 1 m, r i) + r (m + 1)) =
        r (m + 1) + (1 + ∑ i ∈ Finset.Icc 1 m, r i) by ring,
      Real.rpow_add hq, pow_succ' S (m + 1)]
    exact (mul_le_mul_of_nonneg_left (ih fun i hi hi' ↦ step i hi (by omega))
      (by positivity)).trans (step _ (by omega) le_rfl)

private theorem sum_Icc_cast (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, (i : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsub, Finset.sum_insert (by simp), ih]
    push_cast
    ring

/-- **Sharp `h - h(h-1)/(2(n+1))` iterated shifted-product theorem.**
Using the geometric-mean volume expansion `shifted_three_sets_volume` with per-step
asymmetric volumes `#X * #(Y^i) * #(X^j) ≤ q^(1 + i + j)` sharpens the explicit
large-set exponent from `h - (h - 1)^2 / (n + 1)` to `h - h * (h - 1) / (2 * (n + 1))`
for every `h ≥ 2` (strictly sharper for all `h ≥ 3`). -/
theorem iterated_shifted_products_sharp_large (n h : ℕ) (hh : 2 ≤ h) {t : F} (ht : t ≠ 0)
    {A : Finset F}
    (large : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #((A.erase 0).erase (-t)) ^ 3) :
    (#((A.erase 0).erase (-t)) : ℝ) ^ ((h : ℝ) - (h : ℝ) * ((h : ℝ) - 1) / (2 * ((n : ℝ) + 1))) ≤
      max (#(A ^ h) : ℝ) #((A.image (· + t)) ^ h) := by
  let X := (A.erase 0).erase (-t)
  let Y := X.image (· + t)
  let m := h - 1
  let q := #X
  let r (i : ℕ) : ℝ := 1 - ((1 + m + i : ℕ) : ℝ) / (3 * ((n : ℝ) + 1))
  have hm : 0 < m := by omega
  have he : m + 1 = h := by omega
  change tower 9 (700 * (n + 1) + finrank ℚ F) ≤ q ^ 3 at large
  have hq : 0 < q := by
    by_contra! hz
    have ge := (le_tower _ _).trans large
    rw [Nat.eq_zero_of_le_zero hz] at ge
    norm_num at ge
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have one_le_q : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have nx : X.Nonempty := card_pos.mp hq
  have ny : Y.Nonempty := nx.image _
  have sx : X ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have sy : Y ⊆ A.image (· + t) := image_mono _ sx
  have zx : 0 ∉ X := fun hz ↦ notMem_erase 0 A (mem_erase.mp hz).2
  have zy : 0 ∉ Y := by
    intro hz
    obtain ⟨x, hx, e⟩ := mem_image.mp hz
    exact (mem_erase.mp hx).1 (eq_neg_of_add_eq_zero_left e)
  have cy : #Y = q := card_image_of_injective _ (add_left_injective t)
  let grows (S : Finset F) (i : ℕ) :=
    (q : ℝ) ^ (r i) * (#(S ^ i) : ℝ) ≤ #(S * S ^ i)
  have both (i j : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ m) (hj1 : 1 ≤ j) (hj : j ≤ m) :
      grows Y i ∨ grows X j := by
    have hYi_ge : q ≤ #(Y ^ i) := cy ▸ card_le_card_pow ny zy hi1
    have hXj_ge : q ≤ #(X ^ j) := card_le_card_pow nx zx hj1
    have hP_ge : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #X * #(Y ^ i) * #(X ^ j) := by
      refine large.trans ?_
      rw [show q ^ 3 = q * q * q by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl hYi_ge) hXj_ge
    have step := shifted_three_sets_volume n ht (A := X) (B := Y ^ i) (C := X ^ j)
      nx ny.pow nx.pow zx (nonzero_pow' zy _) (nonzero_pow' zx _) hP_ge
    have hP_le : #X * #(Y ^ i) * #(X ^ j) ≤ q ^ (1 + i + j) := by
      have hYi_le : #(Y ^ i) ≤ q ^ i := card_pow_le.trans (by rw [cy])
      have hXj_le : #(X ^ j) ≤ q ^ j := card_pow_le
      calc #X * #(Y ^ i) * #(X ^ j) ≤ q * q ^ i * q ^ j :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl hYi_le) hXj_le
        _ = q ^ (1 + i + j) := by rw [pow_add, pow_add, pow_one]
    have hP_pos : (0 : ℝ) < (#X * #(Y ^ i) * #(X ^ j) : ℕ) := by
      have : 0 < #X * #(Y ^ i) * #(X ^ j) :=
        mul_pos (mul_pos hq (hq.trans_le hYi_ge)) (hq.trans_le hXj_ge)
      exact_mod_cast this
    have scale (k : ℕ) (hk : 1 + i + j ≤ 1 + m + k) (s : ℝ) (hs0 : 0 ≤ s) :
        (q : ℝ) ^ (r k) * s ≤ (q * s : ℝ) * ((#X * #(Y ^ i) * #(X ^ j) : ℕ) : ℝ) ^
          (-(1 / (3 * ((n : ℝ) + 1)))) := by
      have hpow_le : ((#X * #(Y ^ i) * #(X ^ j) : ℕ) : ℝ) ≤ (q : ℝ) ^ (1 + m + k) := by
        calc ((#X * #(Y ^ i) * #(X ^ j) : ℕ) : ℝ) ≤ ((q ^ (1 + i + j) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hP_le
          _ = (q : ℝ) ^ (1 + i + j) := by push_cast; rfl
          _ ≤ (q : ℝ) ^ (1 + m + k) := pow_le_pow_right₀ one_le_q hk
      have hrpow :
          ((q : ℝ) ^ (1 + m + k)) ^ (-(1 / (3 * ((n : ℝ) + 1)))) ≤
            ((#X * #(Y ^ i) * #(X ^ j) : ℕ) : ℝ) ^ (-(1 / (3 * ((n : ℝ) + 1)))) :=
        Real.rpow_le_rpow_of_nonpos hP_pos hpow_le (neg_nonpos.mpr (by positivity))
      have heq : (q : ℝ) ^ (r k) * s =
          (q * s : ℝ) * ((q : ℝ) ^ (1 + m + k)) ^ (-(1 / (3 * ((n : ℝ) + 1)))) := by
        rw [show r k = 1 + ((1 + m + k : ℕ) : ℝ) * (-(1 / (3 * ((n : ℝ) + 1)))) by
              unfold r; ring,
          Real.rpow_add pos, Real.rpow_one, Real.rpow_natCast_mul pos.le]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hrpow (by positivity)
    rcases step with hL | hR
    · left
      exact (scale i (by omega) (#(Y ^ i) : ℝ) (by positivity)).trans hL.le
    · right
      exact (scale j (by omega) (#(X ^ j) : ℝ) (by positivity)).trans hR.le
  have exponent :
      (h : ℝ) - (h : ℝ) * ((h : ℝ) - 1) / (2 * ((n : ℝ) + 1)) =
        1 + ∑ i ∈ Finset.Icc 1 m, r i := by
    have hcard : (Finset.Icc 1 m).card = m := by simp
    have hsum :
        ∑ i ∈ Finset.Icc 1 m, r i =
          (m : ℝ) - (m : ℝ) * ((m : ℝ) + 1) / (2 * ((n : ℝ) + 1)) := by
      unfold r
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
        ← Finset.sum_div]
      have hnum :
          ∑ i ∈ Finset.Icc 1 m, ((1 + m + i : ℕ) : ℝ) =
            (3 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) / 2 := by
        have split : ∀ i ∈ Finset.Icc 1 m,
            ((1 + m + i : ℕ) : ℝ) = ((1 + m : ℕ) : ℝ) + (i : ℝ) := by
          intro i _; push_cast; ring
        rw [Finset.sum_congr rfl split, Finset.sum_add_distrib, Finset.sum_const, hcard,
          nsmul_eq_mul, sum_Icc_cast]
        push_cast
        ring
      rw [hnum]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]
    rw [hsum]
    have cm : (m : ℝ) + 1 = h := by exact_mod_cast he
    rw [← cm]
    ring
  rw [exponent]
  by_cases allY : ∀ i, 1 ≤ i → i ≤ m → grows Y i
  · have bound := grow_powers_step (S := Y) pos (by exact_mod_cast cy) r m allY
    rw [he] at bound
    exact bound.trans ((Nat.cast_le.mpr (card_le_card (pow_subset_pow_left sy))).trans
      (le_max_right _ _))
  · push Not at allY
    obtain ⟨i, hi1, hi, slow⟩ := allY
    have allX : ∀ j, 1 ≤ j → j ≤ m → grows X j :=
      fun j hj1 hj ↦ (both i j hi1 hi hj1 hj).resolve_left slow
    have bound := grow_powers_step (S := X) pos rfl r m allX
    rw [he] at bound
    exact bound.trans ((Nat.cast_le.mpr (card_le_card (pow_subset_pow_left sx))).trans
      (le_max_left _ _))

/-- The sharp triangular exponent strictly beats `(h - 1)^2 / (n + 1)` for every `h ≥ 3`. -/
theorem iterated_shifted_products_sharp_strict_improvement (n h : ℕ) (hh : 3 ≤ h) :
    (h : ℝ) - ((h : ℝ) - 1) ^ 2 / ((n : ℝ) + 1) <
      (h : ℝ) - (h : ℝ) * ((h : ℝ) - 1) / (2 * ((n : ℝ) + 1)) := by
  have hh' : (3 : ℝ) ≤ h := by exact_mod_cast hh
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [sub_lt_sub_iff_left]
  rw [div_lt_div_iff₀ (by positivity) hn]
  have hlt : (h : ℝ) * ((h : ℝ) - 1) < 2 * ((h : ℝ) - 1) ^ 2 := by nlinarith
  nlinarith

/-- **Sharp `h - h(h-1)/(2(n+1))` iterated expansion for two non-proportional affine maps.** -/
theorem iterated_two_affine_sharp_large (n h : ℕ) (hh : 2 ≤ h)
    {a₁ b₁ a₂ b₂ : F} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (det : a₁ * b₂ ≠ a₂ * b₁)
    {A : Finset F}
    (large : tower 9 (700 * (n + 1) + finrank ℚ F) ≤
      #(((A.image (· + b₁ / a₁)).erase 0).erase (-(b₂ / a₂ - b₁ / a₁))) ^ 3) :
    (#(((A.image (· + b₁ / a₁)).erase 0).erase (-(b₂ / a₂ - b₁ / a₁))) : ℝ) ^
        ((h : ℝ) - (h : ℝ) * ((h : ℝ) - 1) / (2 * ((n : ℝ) + 1))) ≤
      max (#((A.image (fun x ↦ a₁ * x + b₁)) ^ h) : ℝ)
        #((A.image (fun x ↦ a₂ * x + b₂)) ^ h) := by
  have hshift : b₂ / a₂ - b₁ / a₁ ≠ 0 := by
    intro eq
    apply det
    have hdiv : b₂ / a₂ = b₁ / a₁ := sub_eq_zero.mp eq
    have e := (div_eq_div_iff ha₂ ha₁).mp hdiv
    linear_combination e
  have card_aff (a b : F) (ha : a ≠ 0) :
      #((A.image (fun x ↦ a * x + b)) ^ h) = #((A.image (· + b / a)) ^ h) := by
    rw [← card_pow_scaled (A.image (· + b / a)) ha h, image_image]
    have e : (a * ·) ∘ (· + b / a) = fun x : F ↦ a * x + b := by
      ext x; simp [mul_add]; field_simp
    rw [e]
  rw [card_aff a₁ b₁ ha₁, card_aff a₂ b₂ ha₂]
  have e := iterated_shifted_products_sharp_large n h hh hshift
    (A := A.image (· + b₁ / a₁)) large
  have shift_eq : (fun x : F ↦ x + (b₂ / a₂ - b₁ / a₁)) ∘ (· + b₁ / a₁) = (· + b₂ / a₂) := by
    ext x; simp
  rwa [image_image, shift_eq] at e

/-- **Sharp Negative Control: max-budget two-sequence obstruction at `h = 3`.**
Without upgrading from `N = max(#(Y^i), #(X^j))` to the geometric-mean volume
`(#X * #(Y^i) * #(X^j))^(1/3)`, the two-sequence inequality system at `h = 3` admits
an explicit counterexample with `max(a₂, b₂) = 3 - 4ε + 2ε² < 3 - 3ε` for all
`0 < ε < 1/2`. -/
theorem max_budget_two_sequence_obstruction {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let a : Fin 3 → ℝ := ![1, 2 - ε, 2 - ε]
    let b : Fin 3 → ℝ := ![1, 2 - 2 * ε + ε ^ 2, 3 - 4 * ε + 2 * ε ^ 2]
    a 0 = 1 ∧ b 0 = 1 ∧ a 0 ≤ a 1 ∧ a 1 ≤ a 2 ∧ b 0 ≤ b 1 ∧ b 1 ≤ b 2 ∧
      (∀ i j : Fin 2,
        1 - ε * max (a i.castSucc) (b j.castSucc) ≤ a i.succ - a i.castSucc ∨
        1 - ε * max (a i.castSucc) (b j.castSucc) ≤ b j.succ - b j.castSucc) ∧
      max (a 2) (b 2) = 3 - 4 * ε + 2 * ε ^ 2 ∧
      max (a 2) (b 2) < 3 - 3 * ε := by
  intro a b
  have ha01 : a 0 ≤ a 1 := by simp [a]; linarith
  have hb01 : b 0 ≤ b 1 := by simp [b]; nlinarith
  have hb12 : b 1 ≤ b 2 := by simp [b]; nlinarith
  have hba1 : b 1 ≤ a 1 := by simp [a, b]; nlinarith
  have hab2 : a 2 ≤ b 2 := by simp [a, b]; nlinarith
  refine ⟨rfl, rfl, ha01, le_rfl, hb01, hb12, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · left
      show 1 - ε * max (a 0) (b 0) ≤ a 1 - a 0
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, max_self]
      linarith
    · left
      show 1 - ε * max (a 0) (b 1) ≤ a 1 - a 0
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_right (by nlinarith : (1 : ℝ) ≤ 2 - 2 * ε + ε ^ 2)]
      nlinarith
    · right
      show 1 - ε * max (a 1) (b 0) ≤ b 1 - b 0
      simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_left (by linarith : (1 : ℝ) ≤ 2 - ε)]
      nlinarith
    · right
      show 1 - ε * max (a 1) (b 1) ≤ b 2 - b 1
      change 1 - ε * max (2 - ε) (2 - 2 * ε + ε ^ 2) ≤
        (3 - 4 * ε + 2 * ε ^ 2) - (2 - 2 * ε + ε ^ 2)
      rw [max_eq_left (by nlinarith : 2 - 2 * ε + ε ^ 2 ≤ 2 - ε)]
      nlinarith
  · rw [max_eq_right hab2]
    rfl
  · rw [max_eq_right hab2]
    change 3 - 4 * ε + 2 * ε ^ 2 < 3 - 3 * ε
    nlinarith

end SharpIterated

section RationalExpansion

open Polynomial

omit [NumberField F] in
private theorem poly_eval_zeros_le (A : Finset F) {p : F[X]} (hp : p ≠ 0) :
    #{x ∈ A | p.eval x = 0} ≤ p.natDegree := by
  refine (card_le_card ?_).trans (p.roots.toFinset_card_le.trans p.card_roots')
  intro x hx
  exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (mem_filter.mp hx).2)

/-- **Coefficient-uniform arbitrary-degree rational bivariate expansion (large sets).**
For arbitrary rational functions `P₁(y)/Q₁(y)` (nonzero) and `P₂(y)/Q₂(y)` (nonconstant),
uniformly in all coefficients, expanding after excluding the poles of `Q₁` and `Q₂`. -/
theorem rational_bivariate_expansion_large (n r₁ q₁ r₂ q₂ : ℕ)
    (hf : 1 ≤ max r₂ q₂) {P₁ Q₁ P₂ Q₂ : F[X]}
    (hP₁ : P₁ ≠ 0) (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (hr₁ : P₁.natDegree ≤ r₁) (hq₁ : Q₁.natDegree ≤ q₁)
    (hr₂ : P₂.natDegree ≤ r₂) (hq₂ : Q₂.natDegree ≤ q₂)
    (nonconst : ∀ b : F, P₂ - C b * Q₂ ≠ 0)
    {A : Finset F}
    (enough : 2 * (r₁ + q₁ + q₂) ≤ #A)
    (large : tower 9 (700 * (n + 1) + finrank ℚ F) + (q₁ + q₂) ≤ #A) :
    (#A : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) ≤
      16 * ((max r₂ q₂ : ℕ) : ℝ) *
        max (#(A * A) : ℝ)
          #(image₂ (fun a y ↦ P₁.eval y / Q₁.eval y * a + P₂.eval y / Q₂.eval y)
            A (A.filter (fun y ↦ Q₁.eval y ≠ 0 ∧ Q₂.eval y ≠ 0))) := by
  let Areg := A.filter (fun y ↦ Q₁.eval y ≠ 0 ∧ Q₂.eval y ≠ 0)
  have hsubA : Areg ⊆ A := filter_subset ..
  have hpoles : #{y ∈ A | ¬ (Q₁.eval y ≠ 0 ∧ Q₂.eval y ≠ 0)} ≤ q₁ + q₂ := by
    have hsub : {y ∈ A | ¬ (Q₁.eval y ≠ 0 ∧ Q₂.eval y ≠ 0)} ⊆
        {y ∈ A | Q₁.eval y = 0} ∪ {y ∈ A | Q₂.eval y = 0} := by
      intro y hy
      obtain ⟨hyA, hq⟩ := mem_filter.mp hy
      simp only [mem_union, mem_filter]
      by_cases h1 : Q₁.eval y = 0
      · exact Or.inl ⟨hyA, h1⟩
      · exact Or.inr ⟨hyA, by tauto⟩
    calc #{y ∈ A | ¬ (Q₁.eval y ≠ 0 ∧ Q₂.eval y ≠ 0)}
        ≤ #({y ∈ A | Q₁.eval y = 0} ∪ {y ∈ A | Q₂.eval y = 0}) := card_le_card hsub
      _ ≤ #{y ∈ A | Q₁.eval y = 0} + #{y ∈ A | Q₂.eval y = 0} := card_union_le _ _
      _ ≤ q₁ + q₂ := Nat.add_le_add ((poly_eval_zeros_le A hQ₁).trans hq₁)
            ((poly_eval_zeros_le A hQ₂).trans hq₂)
  have hsplit : #Areg + #{y ∈ A | ¬ (Q₁.eval y ≠ 0 ∧ Q₂.eval y ≠ 0)} = #A :=
    card_filter_add_card_filter_not _
  have hAreg_ge_large : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #Areg := by omega
  have hAreg_ge_r1 : 2 * r₁ ≤ #Areg := by omega
  have hhalf : #A ≤ 2 * #Areg := by omega
  have hAreg_pos : 0 < #Areg := lt_of_lt_of_le (by omega) ((le_tower _ _).trans hAreg_ge_large)
  let g (y : F) : F := P₁.eval y / Q₁.eval y
  let h (y : F) : F := P₂.eval y / Q₂.eval y
  have hzeros : #{y ∈ Areg | g y = 0} ≤ r₁ := by
    have hsub : {y ∈ Areg | g y = 0} ⊆ {y ∈ A | P₁.eval y = 0} := by
      intro y hy
      obtain ⟨hyR, hgy⟩ := mem_filter.mp hy
      obtain ⟨hyA, hq1, _⟩ := mem_filter.mp hyR
      exact mem_filter.mpr ⟨hyA, (div_eq_zero_iff.mp hgy).resolve_right hq1⟩
    exact (card_le_card hsub).trans ((poly_eval_zeros_le A hP₁).trans hr₁)
  have hfibres (b : F) : #{y ∈ Areg | h y = b} ≤ max r₂ q₂ := by
    have hsub : {y ∈ Areg | h y = b} ⊆ {y ∈ A | (P₂ - C b * Q₂).eval y = 0} := by
      intro y hy
      obtain ⟨hyR, hhy⟩ := mem_filter.mp hy
      obtain ⟨hyA, _, hq2⟩ := mem_filter.mp hyR
      refine mem_filter.mpr ⟨hyA, ?_⟩
      simp only [eval_sub, eval_mul, eval_C, sub_eq_zero]
      exact (div_eq_iff hq2).mp hhy
    have hdeg : (P₂ - C b * Q₂).natDegree ≤ max r₂ q₂ :=
      (natDegree_sub_le _ _).trans
        (max_le (hr₂.trans (le_max_left _ _))
          (((natDegree_C_mul_le b Q₂).trans hq₂).trans (le_max_right _ _)))
    exact (card_le_card hsub).trans ((poly_eval_zeros_le A (nonconst b)).trans hdeg)
  have hbound := bounded_fibre_expansion_large n r₁ (max r₂ q₂) hf g h
    hzeros hfibres hAreg_ge_r1 hAreg_ge_large
  have hAreg_le : (#Areg : ℝ) ≤ #A := Nat.cast_le.mpr (card_le_card hsubA)
  have hA_half : (#A : ℝ) ≤ 2 * #Areg := by exact_mod_cast hhalf
  have hAreg_rpos : (0 : ℝ) < #Areg := by exact_mod_cast hAreg_pos
  have hA_rpos : (0 : ℝ) < #A := lt_of_lt_of_le hAreg_rpos hAreg_le
  have hexp_le : (0 : ℝ) ≤ 2 - 1 / ((n : ℝ) + 1) := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hcompare : (#A : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) ≤ 4 * (#Areg : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) := by
    calc (#A : ℝ) ^ (2 - 1 / ((n : ℝ) + 1))
        ≤ (2 * (#Areg : ℝ)) ^ (2 - 1 / ((n : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hA_half hexp_le
      _ = (2 : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) * (#Areg : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * (#Areg : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) := by
          have h2pow : (2 : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
              linarith)
          exact mul_le_mul_of_nonneg_right h2pow (by positivity)
      _ = 4 * (#Areg : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) := by norm_num
  have himg_sub : image₂ (fun a y ↦ g y * a + h y) Areg Areg ⊆
      image₂ (fun a y ↦ P₁.eval y / Q₁.eval y * a + P₂.eval y / Q₂.eval y) A Areg :=
    image₂_subset hsubA subset_rfl
  have hmax_le : max (#(Areg * Areg) : ℝ) #(image₂ (fun a y ↦ g y * a + h y) Areg Areg) ≤
      max (#(A * A) : ℝ)
        #(image₂ (fun a y ↦ P₁.eval y / Q₁.eval y * a + P₂.eval y / Q₂.eval y) A Areg) :=
    max_le_max (Nat.cast_le.mpr (card_le_card (mul_subset_mul hsubA hsubA)))
      (Nat.cast_le.mpr (card_le_card himg_sub))
  calc (#A : ℝ) ^ (2 - 1 / ((n : ℝ) + 1))
      ≤ 4 * (#Areg : ℝ) ^ (2 - 1 / ((n : ℝ) + 1)) := hcompare
    _ ≤ 4 * (4 * ((max r₂ q₂ : ℕ) : ℝ) *
          max (#(Areg * Areg) : ℝ) #(image₂ (fun a y ↦ g y * a + h y) Areg Areg)) :=
        mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ ≤ 4 * (4 * ((max r₂ q₂ : ℕ) : ℝ) *
          max (#(A * A) : ℝ)
            #(image₂ (fun a y ↦ P₁.eval y / Q₁.eval y * a + P₂.eval y / Q₂.eval y) A Areg)) := by
        gcongr
    _ = 16 * ((max r₂ q₂ : ℕ) : ℝ) *
          max (#(A * A) : ℝ)
            #(image₂ (fun a y ↦ P₁.eval y / Q₁.eval y * a + P₂.eval y / Q₂.eval y) A Areg) := by
        ring

/-- **Coefficient-uniform arbitrary-degree rational bivariate expansion (all nonempty sets).** -/
theorem rational_bivariate_expansion (d r₁ q₁ r₂ q₂ : ℕ) (hf : 1 ≤ max r₂ q₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K : Type} [Field K] [NumberField K] [DecidableEq K],
      finrank ℚ K ≤ d → ∀ P₁ Q₁ P₂ Q₂ : K[X],
        P₁ ≠ 0 → Q₁ ≠ 0 → Q₂ ≠ 0 →
        P₁.natDegree ≤ r₁ → Q₁.natDegree ≤ q₁ →
        P₂.natDegree ≤ r₂ → Q₂.natDegree ≤ q₂ →
        (∀ b : K, P₂ - C b * Q₂ ≠ 0) →
        ∀ A : Finset K, A.Nonempty →
          c * (#A : ℝ) ^ (2 - ε) ≤
            max (#(A * A) : ℝ)
              #(image₂ (fun a y ↦ P₁.eval y / Q₁.eval y * a + P₂.eval y / Q₂.eval y)
                A (A.filter (fun y ↦ Q₁.eval y ≠ 0 ∧ Q₂.eval y ≠ 0))) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let T := tower 9 (700 * (n + 1) + d) + 2 * (r₁ + q₁ + q₂)
  have hf_pos : (0 : ℝ) < ((max r₂ q₂ : ℕ) : ℝ) := by exact_mod_cast (show 0 < max r₂ q₂ by omega)
  refine ⟨(16 * ((max r₂ q₂ : ℕ) : ℝ) + (T : ℝ) ^ 2)⁻¹, by positivity, ?_⟩
  intro K _ _ _ hd P₁ Q₁ P₂ Q₂ hP₁ hQ₁ hQ₂ hr₁ hq₁ hr₂ hq₂ nonconst A hA
  rw [inv_mul_le_iff₀ (by positivity)]
  have one : 1 ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
  by_cases big : T ≤ #A
  · have enough : 2 * (r₁ + q₁ + q₂) ≤ #A := by unfold T at big; omega
    have large : tower 9 (700 * (n + 1) + finrank ℚ K) + (q₁ + q₂) ≤ #A := by
      have hm := tower_mono (k := 9) le_rfl (Nat.add_le_add_left hd (700 * (n + 1)))
      unfold T at big
      omega
    exact (Real.rpow_le_rpow_of_exponent_le one (sub_le_sub_left hn.le 2)).trans
      ((rational_bivariate_expansion_large n r₁ q₁ r₂ q₂ hf hP₁ hQ₁ hQ₂ hr₁ hq₁ hr₂ hq₂
          nonconst enough large).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)))
  · have prod : 1 ≤ (#(A * A) : ℝ) := by exact_mod_cast (hA.mul hA).card_pos
    calc (#A : ℝ) ^ (2 - ε)
        ≤ (#A : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
      _ ≤ 16 * ((max r₂ q₂ : ℕ) : ℝ) + (T : ℝ) ^ 2 := by
          rw [Real.rpow_two]
          exact le_add_of_nonneg_of_le (by positivity) (by gcongr; omega)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (prod.trans (le_max_left _ _))

/-- **Full `PGL₂(F)` bivariate Möbius expansion (all four coefficient cases, uniform in `α,β,γ,δ`).**
For EVERY non-degenerate Möbius transformation `φ(y) = (α y + β) / (γ y + δ)` (`α δ - β γ ≠ 0`,
including general Case 4 with `α, β, γ, δ` all nonzero!) and any nonzero polynomial slope `g`
of degree `≤ r`, the bivariate image `{g(y) * a + φ(y)}` expands against `A * A` with exponent
`2 - ε` and constant independent of `α, β, γ, δ` and the coefficients of `g`. -/
theorem full_pgl2_bivariate_expansion (d r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {K : Type} [Field K] [NumberField K] [DecidableEq K],
      finrank ℚ K ≤ d → ∀ g : K[X], g ≠ 0 → g.natDegree ≤ r →
        ∀ {α β γ δ : K}, α * δ - β * γ ≠ 0 →
        ∀ A : Finset K, A.Nonempty →
          c * (#A : ℝ) ^ (2 - ε) ≤
            max (#(A * A) : ℝ)
              #(image₂ (fun a y ↦ g.eval y * a + (α * y + β) / (γ * y + δ))
                A (A.filter (fun y ↦ γ * y + δ ≠ 0))) := by
  obtain ⟨c, hc, bound⟩ := rational_bivariate_expansion d r 0 1 1 (by decide) hε
  refine ⟨c, hc, ?_⟩
  intro K _ _ _ hd g hg hr α β γ δ det A hA
  let P₂ : K[X] := C α * X + C β
  let Q₂ : K[X] := C γ * X + C δ
  have hQ₂ : Q₂ ≠ 0 := by
    intro h0
    have c1 : γ = 0 := by
      have := congrArg (fun p : K[X] ↦ p.coeff 1) h0
      simpa [Q₂] using this
    have c0 : δ = 0 := by
      have := congrArg (fun p : K[X] ↦ p.coeff 0) h0
      simpa [Q₂] using this
    exact det (by simp [c1, c0])
  have hP₂_deg : P₂.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le α X).trans (by simp)
  have hQ₂_deg : Q₂.natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le γ X).trans (by simp)
  have nonconst (b : K) : P₂ - C b * Q₂ ≠ 0 := by
    intro h0
    have c1 : α - b * γ = 0 := by
      have := congrArg (fun p : K[X] ↦ p.coeff 1) h0
      simpa [P₂, Q₂] using this
    have c0 : β - b * δ = 0 := by
      have := congrArg (fun p : K[X] ↦ p.coeff 0) h0
      simpa [P₂, Q₂] using this
    have hα : α = b * γ := sub_eq_zero.mp c1
    have hβ : β = b * δ := sub_eq_zero.mp c0
    apply det
    rw [hα, hβ]
    ring
  have hres := bound hd g 1 P₂ Q₂ hg one_ne_zero hQ₂ hr (by simp) hP₂_deg hQ₂_deg nonconst A hA
  simpa only [P₂, Q₂, eval_one, div_one, eval_add, eval_mul, eval_C, eval_X, ne_eq,
    one_ne_zero, not_false_eq_true, true_and] using hres

end RationalExpansion

#print axioms lt_card_affine_or_lt_card_mul_volume
#print axioms shifted_three_sets_volume
#print axioms iterated_shifted_products_sharp_large
#print axioms iterated_shifted_products_sharp_strict_improvement
#print axioms iterated_two_affine_sharp_large
#print axioms max_budget_two_sequence_obstruction
#print axioms rational_bivariate_expansion_large
#print axioms rational_bivariate_expansion
#print axioms full_pgl2_bivariate_expansion

end SharpExpansion
