import EuclideanPairs

/- For the openai/math EuclideanRamsey statement.
   Separate residues work even when the coefficients are irrational. -/

namespace OAI.EuclideanRamsey

open scoped RealInnerProductSpace

private noncomputable def bucket (m : ℕ) (hm : 0 < m) (x : ℝ) : Fin m :=
  ⟨⌊(m : ℝ) * Int.fract x⌋₊,
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg x))).mpr
      (by
        have hp : (0 : ℝ) < m := by exact_mod_cast hm
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hp)⟩

private theorem bucket_close {m : ℕ} {hm : 0 < m} {x y : ℝ}
    (h : bucket m hm x = bucket m hm y) :
    |(m : ℝ) * (x - y - ↑(⌊x⌋ - ⌊y⌋ : ℤ))| ≤ 1 := by
  have he : ⌊(m : ℝ) * Int.fract x⌋₊ = ⌊(m : ℝ) * Int.fract y⌋₊ :=
    congrArg Fin.val h
  have hx := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (Int.fract_nonneg y))
  have hx' := Nat.lt_floor_add_one ((m : ℝ) * Int.fract x)
  have hy' := Nat.lt_floor_add_one ((m : ℝ) * Int.fract y)
  rw [he] at hx hx'
  have heq : x - y - ↑(⌊x⌋ - ⌊y⌋ : ℤ) = Int.fract x - Int.fract y := by
    rw [Int.cast_sub]
    linarith [Int.fract_add_floor x, Int.fract_add_floor y]
  rw [heq]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A half-integer sum of differences cannot come from equal bucket indices. -/
private theorem bucket_obstruction {s : ℕ} (f g : Fin s → ℝ)
    (hsum : ∑ i, (f i - g i) = 1 / 2)
    (he : ∀ i, bucket (2*s+1) (by omega) (f i) = bucket (2*s+1) (by omega) (g i)) :
    False := by
  let k : ℤ := ∑ i, (⌊f i⌋ - ⌊g i⌋)
  have h : |((2*s+1 : ℕ) : ℝ) * (1/2 - (k : ℝ))| ≤ (s : ℝ) := by
    unfold k
    rw [← hsum, Int.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin s, (1 : ℝ) := Finset.sum_le_sum fun i _ => bucket_close (he i)
      _ = (s : ℝ) := by simp
  push_cast at h
  rcases abs_le.mp h with ⟨hl, hu⟩
  rcases (show k ≤ 0 ∨ 1 ≤ k by omega) with hk | hk
  · have hkn : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) s) hkn]
  · have hkp : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_left hkp (Nat.cast_nonneg (α := ℝ) s)]

/-- A uniform coloring obstruction using real-valued functions of the individual
    points. The functions may depend on the ambient dimension. -/
theorem ramsey_sum_obstruction {s d : ℕ} (a : Fin s → Space d) (hs : 2 ≤ s)
    (H : ∀ D : ℕ, Fin s → Space D → ℝ)
    (hzero : ∀ (D : ℕ) (v : Space D), ∑ i, H D i v = 0)
    (hone : ∀ (D : ℕ) (b : Fin s → Space D), Congruent a b → ∑ i, H D i (b i) = 1) :
    ¬ Ramsey a := by
  intro hr
  let j : Fin s := ⟨0, by omega⟩
  let e := Fintype.equivFin (Fin s → Fin (2*s+1))
  obtain ⟨D, _, hD⟩ := hr (Fintype.card (Fin s → Fin (2*s+1)) + 2) (by omega)
  let c (x : Space D) := e (fun i => bucket (2*s+1) (by omega) (H D i x / 2))
  obtain ⟨b, hb, k, hk⟩ := hD (fun x => (c x).castAdd 2)
  apply bucket_obstruction (fun i => H D i (b i) / 2) (fun i => H D i (b j) / 2)
  · rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
      hone D b hb, hzero D (b j), zero_div, sub_zero]
  intro i
  have hval := congrArg Fin.val ((hk i).trans (hk j).symm)
  have he : c (b i) = c (b j) := Fin.ext hval
  exact congrFun (e.injective he) i

private theorem weighted_dist_sq {s d : ℕ} (a : Fin s → Space d) (w : Fin s → ℝ)
    (hw : ∑ i, w i = 0) (x : Space d) :
    ∑ i, w i * dist (a i) x ^ 2 =
      (∑ i, w i * ‖a i‖ ^ 2) - 2 * ⟪∑ i, w i • a i, x⟫ := by
  simp only [dist_eq_norm, norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hw, zero_mul, add_zero, sum_inner,
    real_inner_smul_left]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Zero total mass and barycenter make the weighted second moment invariant
    under every distance-preserving realization, even in another dimension. -/
theorem moment_congruent {s d D : ℕ} {a : Fin s → Space d} {b : Fin s → Space D}
    (hc : Congruent a b) (j : Fin s) (w : Fin s → ℝ)
    (hw : ∑ i, w i = 0) (ha : ∑ i, w i • a i = 0) :
    ∑ i, w i * ‖b i‖ ^ 2 = ∑ i, w i * ‖a i‖ ^ 2 := by
  let q := ∑ i, w i • b i
  let C := ((∑ i, w i * ‖b i‖ ^ 2) - ∑ i, w i * ‖a i‖ ^ 2) / 2
  have hq (k : Fin s) : ⟪q, b k⟫ = C := by
    have h : ∑ i, w i * dist (b i) (b k) ^ 2 = ∑ i, w i * dist (a i) (a k) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hc i k]
    rw [weighted_dist_sq b w hw, weighted_dist_sq a w hw, ha, inner_zero_left] at h
    unfold q C
    linarith
  have hq0 : q = 0 := by
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    change ⟪q, ∑ i, w i • b i⟫ = 0
    simp only [inner_sum, real_inner_smul_right, hq, ← Finset.sum_mul, hw, zero_mul]
  have h := hq j
  rw [hq0, inner_zero_left] at h
  unfold C at h
  linarith

/-- Every real affine dependence among Ramsey points annihilates squared norms. -/
theorem ramsey_moment {s d : ℕ} {a : Fin s → Space d} (hr : Ramsey a)
    (hs : 2 ≤ s) (w : Fin s → ℝ) (hw : ∑ i, w i = 0) (ha : ∑ i, w i • a i = 0) :
    ∑ i, w i * ‖a i‖ ^ 2 = 0 := by
  by_contra hz
  let z := ∑ i, w i * ‖a i‖ ^ 2
  refine ramsey_sum_obstruction a hs (fun _ i x => w i * ‖x‖ ^ 2 / z) ?_ ?_ hr
  · intro D v
    rw [← Finset.sum_div, ← Finset.sum_mul, hw, zero_mul, zero_div]
  · intro D b hb
    rw [← Finset.sum_div, moment_congruent hb ⟨0, by omega⟩ w hw ha]
    exact div_self hz

/-- Restriction preserves the dimension bound for each palette. -/
theorem ramsey_restrict {s d t : ℕ} {a : Fin s → Space d} (hr : Ramsey a)
    (ι : Fin t → Fin s) : Ramsey (a ∘ ι) := by
  intro r h
  obtain ⟨D, hD, hr'⟩ := hr r h
  refine ⟨D, hD, ?_⟩
  intro c
  obtain ⟨b, hb, k, hk⟩ := hr' c
  exact ⟨b ∘ ι, fun i j => hb (ι i) (ι j), k, fun i => hk (ι i)⟩

private theorem line_three (a : Fin 3 → Space 1) (ha : Function.Injective a)
    (hm : ∀ w : Fin 3 → ℝ, ∑ i, w i = 0 → ∑ i, w i • a i = 0 →
      ∑ i, w i * ‖a i‖ ^ 2 = 0) : False := by
  let x (i : Fin 3) := a i 0
  have hx : Function.Injective x := by
    intro i j h
    apply ha
    apply PiLp.ext
    intro k
    fin_cases k
    exact h
  let w : Fin 3 → ℝ := ![x 1 - x 2, x 2 - x 0, x 0 - x 1]
  have hw : ∑ i, w i = 0 := by
    simp [Fin.sum_univ_succ, w]
  have hwa : ∑ i, w i • a i = 0 := by
    rw [Fin.sum_univ_three]
    apply PiLp.ext
    intro k
    fin_cases k
    simp [PiLp.add_apply, PiLp.smul_apply, w, x]
    ring
  have h := hm w hw hwa
  have hnorm (i : Fin 3) : ‖a i‖ ^ 2 = x i ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, x]
  have hprod : (x 0 - x 1) * (x 0 - x 2) * (x 1 - x 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide)))
      (sub_ne_zero.mpr (hx.ne (by decide)))) (sub_ne_zero.mpr (hx.ne (by decide)))
  apply hprod
  simp [Fin.sum_univ_three, w, hnorm] at h
  linear_combination h

/-- Three distinct positions on a line are forbidden, with no arithmetic
    condition on the ratio of the two displacements. -/
theorem line_not_ramsey {s : ℕ} (a : Fin s → Space 1) (hs : 3 ≤ s)
    (ha : Function.Injective a) : ¬ Ramsey a := by
  intro hr
  have hi : Function.Injective (Fin.castLE hs) := fun _ _ h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  exact line_three (a ∘ Fin.castLE hs) (ha.comp hi)
    (ramsey_moment (ramsey_restrict hr _) (by decide))

/-- Applying multiplication to the tensor equations produces a single
    quadratic with spatial block equal to the identity. -/
theorem field_monic {s d : ℕ} {a : Fin s → Space d} (h : FieldCriterion a) :
    ∃ (L : Fin d → ℝ) (c : ℝ), ∀ i, ‖a i‖ ^ 2 + (∑ j, L j * a i j) + c = 0 := by
  obtain ⟨P, hp, hd⟩ := h
  refine ⟨fun j => ↑(multiply a (P none (some j))) + ↑(multiply a (P (some j) none)),
    ↑(multiply a (P none none)), ?_⟩
  intro i
  have h1 := congrArg (multiply a) (hp i)
  unfold multiply at h1 hd ⊢
  simp [augmented, Fintype.sum_option, hd, mul_ite, ite_mul] at h1
  have h2 := congrArg (fun z : Coeff a => (z : ℝ)) h1
  simp [coordinate, Finset.sum_add_distrib] at h2
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [add_mul, Finset.sum_add_distrib, sq]
  simp only [mul_comm] at h2 ⊢
  linarith

/-- A monic equation forces the vanishing of the second moment for each
    affine dependence. -/
theorem monic_moment {s d : ℕ} {a : Fin s → Space d} (L : Fin d → ℝ) (c : ℝ)
    (h : ∀ i, ‖a i‖ ^ 2 + (∑ j, L j * a i j) + c = 0)
    (w : Fin s → ℝ) (hw : ∑ i, w i = 0) (ha : ∑ i, w i • a i = 0) :
    ∑ i, w i * ‖a i‖ ^ 2 = 0 := by
  have hcoord (j : Fin d) : ∑ i, w i * a i j = 0 := by
    let p : Space d →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ j
    have h1 := congrArg p ha
    rw [map_sum, map_zero] at h1
    exact h1
  have hmix : ∑ i, w i * (∑ j, L j * a i j) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp only [mul_left_comm (w _) (L j), ← Finset.mul_sum, hcoord j, mul_zero]
  have ht : ∑ i, w i * (‖a i‖ ^ 2 + (∑ j, L j * a i j) + c) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]
  simpa only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, zero_mul,
    hmix, add_zero] using ht

theorem field_moment {s d : ℕ} {a : Fin s → Space d} (h : FieldCriterion a)
    (w : Fin s → ℝ) (hw : ∑ i, w i = 0) (ha : ∑ i, w i • a i = 0) :
    ∑ i, w i * ‖a i‖ ^ 2 = 0 := by
  obtain ⟨L, c, hm⟩ := field_monic h
  exact monic_moment L c hm w hw ha

/-- The tensor criterion puts all the points on one Euclidean sphere. -/
theorem field_spherical {s d : ℕ} {a : Fin s → Space d} (h : FieldCriterion a) :
    ∃ x : Space d, ∃ r : ℝ, 0 ≤ r ∧ ∀ i, dist (a i) x = r := by
  obtain ⟨L, c, hm⟩ := field_monic h
  let x : Space d := WithLp.toLp 2 (fun j => -(L j) / 2)
  refine ⟨x, Real.sqrt (‖x‖ ^ 2 - c), Real.sqrt_nonneg _, ?_⟩
  intro i
  have hsq : dist (a i) x ^ 2 = ‖x‖ ^ 2 - c := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    calc
      _ = ∑ j, ((a i j) ^ 2 + L j * a i j + (x j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        change (a i j - -(L j) / 2) ^ 2 = (a i j) ^ 2 + L j * a i j + (-(L j)/2) ^ 2
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq]
        linarith [hm i]
  rw [← hsq, Real.sqrt_sq dist_nonneg]

theorem line_not_field {s : ℕ} (a : Fin s → Space 1) (hs : 3 ≤ s)
    (ha : Function.Injective a) : ¬ FieldCriterion a := by
  intro h
  obtain ⟨L, c, hm⟩ := field_monic h
  have hi : Function.Injective (Fin.castLE hs) := fun _ _ he =>
    Fin.ext (by simpa using congrArg Fin.val he)
  apply line_three (a ∘ Fin.castLE hs) (ha.comp hi)
  exact monic_moment L c fun i => hm (Fin.castLE hs i)

/-- Complete classification in dimension one. For at least three points both
    predicates fail. For pairs both predicates hold, in every dimension. -/
theorem classification_line {s : ℕ} (a : Fin s → Space 1) (hs : 2 ≤ s)
    (ha : Function.Injective a) : Ramsey a ↔ FieldCriterion a := by
  rcases hs.eq_or_lt with he | ht
  · subst s
    exact classification_pairs a
  · exact iff_of_false (line_not_ramsey a ht ha) (line_not_field a ht ha)

end OAI.EuclideanRamsey
