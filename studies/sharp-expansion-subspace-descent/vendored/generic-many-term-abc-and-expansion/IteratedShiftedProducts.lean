import ShiftedProducts

/-!
# Iterated products of two translates

Use the three-set inequality with independent powers. If one translate has even
one slow step, the other one grows at every step. All powers are pointwise.
-/

open Finset Real Module Growth
open scoped Pointwise

namespace SumProduct

variable {K : Type} [Field K] [DecidableEq K] {A : Finset K}

private theorem nonzero_pow (ha : 0 ∉ A) (k : ℕ) : 0 ∉ A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    intro hz
    obtain ⟨x, hx, y, hy, e⟩ := mem_mul.mp hz
    rcases mul_eq_zero.mp e with rfl | rfl
    · exact ih hx
    · exact ha hy

private theorem grow_powers {q r : ℝ} (hq : 0 < q) (size : (#A : ℝ) = q)
    (m : ℕ) (step : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      q ^ r * (#(A ^ i) : ℝ) ≤ #(A * A ^ i)) :
    q ^ (1 + m * r) ≤ (#(A ^ (m + 1)) : ℝ) := by
  induction m with
  | zero => simp [size]
  | succ m ih =>
    rw [show 1 + ((m + 1 : ℕ) : ℝ) * r = r + (1 + m * r) by push_cast; ring,
      Real.rpow_add hq, pow_succ' A (m + 1)]
    exact (mul_le_mul_of_nonneg_left (ih fun i hi hi' => step i hi (by omega))
      (by positivity)).trans (step _ (by omega) le_rfl)

variable [NumberField K]

/-- The ambient bound only needs to cover powers up to h - 1.
The large-set condition is on the size after erasing zero and the translated zero. -/
theorem iterated_shifted_products_large (n h : ℕ) (hh : 2 ≤ h) {t : K} (ht : t ≠ 0)
    (large : tower 9 (700 * (n + 1) + finrank ℚ K) ≤ #((A.erase 0).erase (-t)) ^ (h - 1)) :
    (#((A.erase 0).erase (-t)) : ℝ) ^ ((h : ℝ) - (h - 1) ^ 2 / (n + 1)) ≤
      max (#(A ^ h) : ℝ) #((A.image (· + t)) ^ h) := by
  let X := (A.erase 0).erase (-t)
  let Y := X.image (· + t)
  let m := h - 1
  let q := #X
  let r : ℝ := 1 - (m : ℝ) / (n + 1)
  have hm : 0 < m := by omega
  have he : m + 1 = h := by omega
  change tower 9 (700 * (n + 1) + finrank ℚ K) ≤ q ^ m at large
  have hq : 0 < q := by
    by_contra! hz
    have ge := (le_tower _ _).trans large
    rw [Nat.eq_zero_of_le_zero hz, zero_pow hm.ne'] at ge
    omega
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have nx : X.Nonempty := card_pos.mp hq
  have ny : Y.Nonempty := nx.image _
  have sx : X ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have sy : Y ⊆ A.image (· + t) := image_mono _ sx
  have zx : 0 ∉ X := fun hz => notMem_erase 0 A (mem_erase.mp hz).2
  have zy : 0 ∉ Y := by
    intro hz
    obtain ⟨x, hx, e⟩ := mem_image.mp hz
    exact (mem_erase.mp hx).1 (eq_neg_of_add_eq_zero_left e)
  have cy : #Y = q := card_image_of_injective _ (add_left_injective t)
  let grows (S : Finset K) (i : ℕ) :=
    (q : ℝ) ^ r * (#(S ^ i) : ℝ) ≤ #(S * S ^ i)
  have both (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) : grows Y i ∨ grows X j := by
    have step := shifted_three_sets n ht (A := X) (B := Y ^ i) (C := X ^ j)
      nx ny.pow nx.pow zx (nonzero_pow zy _) (nonzero_pow zx _)
      (Nat.le_self_pow hm.ne' q)
      (card_pow_le.trans (by rw [cy]; exact Nat.pow_le_pow_right hq hi))
      (card_pow_le.trans (Nat.pow_le_pow_right hq hj)) large
    have scale (s : ℝ) :
        (q : ℝ) ^ r * s = (q * s : ℝ) * (↑(q ^ m) : ℝ) ^ (-(1 / (n + 1) : ℝ)) := by
      rw [show r = 1 + (m : ℝ) * (-(1 / (n + 1) : ℝ)) by unfold r; ring,
        Real.rpow_add pos, Real.rpow_one, Real.rpow_natCast_mul pos.le, Nat.cast_pow]
      ring
    unfold grows
    rw [scale, scale]
    exact step.imp (fun e => e.le) (fun e => e.le)
  have exponent : (h : ℝ) - (h - 1) ^ 2 / (n + 1) = 1 + m * r := by
    have cm : (m : ℝ) + 1 = h := by exact_mod_cast he
    unfold r
    rw [← cm]
    ring
  rw [exponent]
  by_cases allY : ∀ i, 1 ≤ i → i ≤ m → grows Y i
  · have bound := grow_powers (A := Y) pos (by exact_mod_cast cy) m allY
    rw [he] at bound
    exact bound.trans ((Nat.cast_le.mpr (card_le_card (pow_subset_pow_left sy))).trans
      (le_max_right _ _))
  · push Not at allY
    obtain ⟨i, _, hi, slow⟩ := allY
    have allX : ∀ j, 1 ≤ j → j ≤ m → grows X j :=
      fun j _ hj => (both i j hi hj).resolve_left slow
    have bound := grow_powers (A := X) pos rfl m allX
    rw [he] at bound
    exact bound.trans ((Nat.cast_le.mpr (card_le_card (pow_subset_pow_left sx))).trans
      (le_max_left _ _))

omit [Field K] [NumberField K] in
private theorem erase_loss (S : Finset K) (x : K) : #S ≤ #(S.erase x) + 1 := by
  by_cases hx : x ∈ S
  · rw [card_erase_of_mem hx]
    omega
  · rw [erase_eq_of_notMem hx]
    omega

/-- Uniform over nonzero shifts and fields of bounded degree, including small sets. -/
theorem iterated_shifted_products (d h : ℕ) (hh : 2 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type} [Field F] [NumberField F] [DecidableEq F],
      finrank ℚ F ≤ d → ∀ {t : F}, t ≠ 0 → ∀ A : Finset F, A.Nonempty →
        c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤
          max (#(A ^ h) : ℝ) #((A.image (· + t)) ^ h) := by
  let η := min ε 1
  have hp : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hη : 0 < η := lt_min hε one_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt
    (div_pos hη (show 0 < ((h : ℝ) - 1) ^ 2 from sq_pos_of_pos (by linarith)))
  have loss : ((h : ℝ) - 1) ^ 2 / (n + 1) ≤ η := by
    have e := (lt_div_iff₀ (show 0 < ((h : ℝ) - 1) ^ 2 from
      sq_pos_of_pos (by linarith))).mp hn
    convert e.le using 1
    ring
  let T := tower 9 (700 * (n + 1) + d) + 4
  refine ⟨((T : ℝ) ^ h)⁻¹, by unfold T; positivity, ?_⟩
  intro F _ _ _ hd t ht A hA
  have hT : (2 : ℝ) ≤ T := by exact_mod_cast (show 2 ≤ T by unfold T; omega)
  have one : 1 ≤ (#A : ℝ) := by exact_mod_cast hA.card_pos
  rw [inv_mul_le_iff₀ (by positivity)]
  by_cases big : T ≤ #A
  · let X := (A.erase 0).erase (-t)
    have loss₁ := erase_loss A 0
    have loss₂ := erase_loss (A.erase 0) (-t)
    have half : (#A : ℝ) ≤ 2 * #X := by
      exact_mod_cast (show #A ≤ 2 * #X by unfold X T at *; omega)
    have oneX : 1 ≤ (#X : ℝ) := by
      exact_mod_cast (show 1 ≤ #X by unfold X T at *; omega)
    have large : tower 9 (700 * (n + 1) + finrank ℚ F) ≤ #X ^ (h - 1) :=
      (tower_mono le_rfl (Nat.add_le_add_left hd _)).trans
        ((show tower 9 (700 * (n + 1) + d) ≤ #X by unfold X T at *; omega).trans
          (Nat.le_self_pow (by omega) _))
    have nonneg : 0 ≤ (h : ℝ) - η := by linarith [show η ≤ 1 from min_le_right ..]
    calc
      _ ≤ (#A : ℝ) ^ ((h : ℝ) - η) := Real.rpow_le_rpow_of_exponent_le one
        (sub_le_sub_left (min_le_left ..) _)
      _ ≤ (2 * (#X : ℝ)) ^ ((h : ℝ) - η) := Real.rpow_le_rpow (by positivity) half nonneg
      _ = (2 : ℝ) ^ ((h : ℝ) - η) * (#X : ℝ) ^ ((h : ℝ) - η) :=
        Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ (T : ℝ) ^ h * _ := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (sub_le_self (h : ℝ) hη.le)).trans (by rw [Real.rpow_natCast]; gcongr)
        · exact (Real.rpow_le_rpow_of_exponent_le oneX (sub_le_sub_left loss _)).trans
            (iterated_shifted_products_large n h hh ht (A := A) large)
  · have oneP : 1 ≤ (#(A ^ h) : ℝ) := by exact_mod_cast (hA.pow (n := h)).card_pos
    calc
      _ ≤ (#A : ℝ) ^ (h : ℝ) := Real.rpow_le_rpow_of_exponent_le one (sub_le_self _ hε.le)
      _ ≤ (T : ℝ) ^ h := by rw [Real.rpow_natCast]; gcongr; omega
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (oneP.trans (le_max_left _ _))

/-- The same constant works for every pair of distinct shifts. -/
theorem iterated_two_shifts (d h : ℕ) (hh : 2 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type} [Field F] [NumberField F] [DecidableEq F],
      finrank ℚ F ≤ d → ∀ {t₁ t₂ : F}, t₁ ≠ t₂ → ∀ A : Finset F, A.Nonempty →
        c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤
          max (#((A.image (· + t₁)) ^ h) : ℝ) #((A.image (· + t₂)) ^ h) := by
  obtain ⟨c, hc, bound⟩ := iterated_shifted_products d h hh hε
  refine ⟨c, hc, ?_⟩
  intro F _ _ _ hd t₁ t₂ ht A hA
  have e := bound hd (sub_ne_zero.mpr ht.symm) _ (hA.image (· + t₁))
  have shift : (fun x : F => x + (t₂ - t₁)) ∘ (· + t₁) = (· + t₂) := by
    ext x
    simp
  rwa [card_image_of_injective _ (add_left_injective t₁), image_image, shift] at e

omit [NumberField K] in
theorem card_pow_scaled (A : Finset K) {a : K} (ha : a ≠ 0) (h : ℕ) :
    #((A.image (a * ·)) ^ h) = #(A ^ h) := by
  have e : A.image (a * ·) = ({a} : Finset K) * A := by
    rw [singleton_mul, smul_finset_def]
    rfl
  rw [e, mul_pow, singleton_pow, singleton_mul, smul_finset_def]
  exact card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero h ha))

omit [NumberField K] in
private theorem card_pow_affine (A : Finset K) {a : K} (ha : a ≠ 0) (b : K) (h : ℕ) :
    #((A.image (fun x => a * x + b)) ^ h) = #((A.image (· + b / a)) ^ h) := by
  rw [← card_pow_scaled (A.image (· + b / a)) ha h, image_image]
  have e : (a * ·) ∘ (· + b / a) = fun x : K => a * x + b := by
    ext x
    simp [mul_add]
    field_simp
  rw [e]

/-- Two nonconstant affine maps whose roots differ. -/
theorem iterated_two_affine (d h : ℕ) (hh : 2 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type} [Field F] [NumberField F] [DecidableEq F],
      finrank ℚ F ≤ d → ∀ {a₁ b₁ a₂ b₂ : F}, a₁ ≠ 0 → a₂ ≠ 0 → a₁ * b₂ ≠ a₂ * b₁ →
      ∀ A : Finset F, A.Nonempty →
        c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤
          max (#((A.image (fun x => a₁ * x + b₁)) ^ h) : ℝ)
            #((A.image (fun x => a₂ * x + b₂)) ^ h) := by
  obtain ⟨c, hc, bound⟩ := iterated_two_shifts d h hh hε
  refine ⟨c, hc, ?_⟩
  intro F _ _ _ hd a₁ b₁ a₂ b₂ ha₁ ha₂ det A hA
  rw [card_pow_affine A ha₁, card_pow_affine A ha₂]
  refine bound hd (fun eq => det ?_) A hA
  have e := (div_eq_div_iff ha₁ ha₂).mp eq
  linear_combination -e

#print axioms iterated_shifted_products_large
#print axioms iterated_shifted_products
#print axioms iterated_two_shifts
#print axioms card_pow_scaled
#print axioms iterated_two_affine
end SumProduct
