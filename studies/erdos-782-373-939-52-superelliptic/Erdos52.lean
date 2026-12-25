import Theorems.SumProduct
import IteratedShiftedProducts
import PolynomialExpansion

/-!
# Formalisation of Erdős Problem #52 (Sum-Product Conjecture) and Shifted/Polynomial Upgrades

We formalize:
1. **Canonical formalisation of Erdős Problem #52 (`erdos_52`):** statement intended to match
   `FormalConjectures/ErdosProblems/52.lean`, bridging `Theorems.erdos_szemeredi` from
   `lsernau/abc-lean` (including the `A = ∅` boundary case and `0 < ε < 1`).
2. **Iterated integer sum-product (`erdos_52_iterated_int`):** `h`-fold sums vs. `h`-fold products
   over `ℤ` including `A = ∅`.
3. **Iterated integer shifted-product expansion (`erdos_52_iterated_shifted_int`):** lifting the
   iterated shifted-product theorem `SumProduct.iterated_shifted_products` to finite integer sets `A : Finset ℤ`
   uniformly over all nonzero integer shifts `t ≠ 0`.
4. **Bivariate integer polynomial-image expansion (`erdos_52_polynomial_image_int`):** lifting
   `SumProduct.polynomial_bivariate_expansion` to arbitrary integer polynomials `g, h : ℤ[X]` with
   `g ≠ 0`, `deg g ≤ r`, `1 ≤ deg h ≤ f`, uniformly over coefficients and sets `A : Finset ℤ`.
5. **Sharpness controls (`ap_sumset_linear`, `gp_pow_linear`, `gp_shift_zero_obstruction`):**
   explicit arithmetic progressions (`#(A + A) ≤ 2|A| - 1`) and geometric progressions
   (`#(A ^ h) ≤ h(|A| - 1) + 1`) certifying that neither term in `max` can be dropped and that the
   nonzero-shift condition `t ≠ 0` in `erdos_52_iterated_shifted_int` is sharp.
-/

open Finset Real Module Polynomial
open scoped Pointwise

namespace Erdos52

/-! ### Part 1: Canonical Erdős #52 and Iterated Sum-Product over `ℤ` -/

/-- **Canonical Erdős Problem #52 (Erdős–Szemerédi Sum-Product Conjecture, $250).**
Intended to match (upstream file not in this repository; not checked) `FormalConjectures/ErdosProblems/52.lean`.
Bridge to `Theorems.erdos_szemeredi` (`lsernau/abc-lean`), handling `A = ∅`. -/
theorem erdos_52 : ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
    (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  intro ε hε hε1
  obtain ⟨C, hC, hbound⟩ := Theorems.erdos_szemeredi hε
  refine ⟨C, hC, fun A ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow (by linarith : (2 : ℝ) - ε ≠ 0), mul_zero, ge_iff_le]
    positivity
  · simpa only [Nat.cast_max, ge_iff_le] using hbound A hne

/-- **Iterated integer Erdős–Szemerédi bound** (all `h ≥ 1`, `0 < ε < h`, including `A = ∅`). -/
theorem erdos_52_iterated_int {h : ℕ} (hh : 1 ≤ h) {ε : ℝ} (hε : 0 < ε) (hεh : ε < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℤ,
      C * (A.card : ℝ) ^ ((h : ℝ) - ε) ≤ max ((h • A).card : ℝ) ((A ^ h).card : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := Theorems.erdos_szemeredi_iterated hh hε
  refine ⟨C, hC, fun A ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow (by linarith : (h : ℝ) - ε ≠ 0), mul_zero]
    positivity
  · simpa only [Nat.cast_max] using hbound A hne

/-! ### Part 2: Integer Lifting Lemmas for Shifted-Product and Polynomial Upgrades -/

private theorem image_cast_mul (A B : Finset ℤ) :
    (A * B).image (Int.cast : ℤ → ℚ) =
      (A.image (Int.cast : ℤ → ℚ)) * (B.image (Int.cast : ℤ → ℚ)) := by
  ext z
  simp only [Finset.mem_image, Finset.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨(a : ℚ), ⟨a, ha, rfl⟩, (b : ℚ), ⟨b, hb, rfl⟩, by push_cast; rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, by push_cast; rfl⟩

private theorem image_cast_pow (A : Finset ℤ) (k : ℕ) :
    (A ^ k).image (Int.cast : ℤ → ℚ) = (A.image (Int.cast : ℤ → ℚ)) ^ k := by
  induction k with
  | zero =>
    ext z
    simp only [pow_zero, Finset.mem_image, Finset.mem_one, exists_eq_left, Int.cast_one, eq_comm]
  | succ k ih =>
    rw [pow_succ, pow_succ, image_cast_mul, ih]

/-- **Iterated integer shifted-product expansion.** For every `h ≥ 2` and `0 < ε < h`, there is a
constant `C > 0` uniform over ALL nonzero integer shifts `t ≠ 0` and ALL finite sets `A : Finset ℤ`
such that `max #(A ^ h) #((A + t) ^ h) ≥ C * #A ^ (h - ε)`. -/
theorem erdos_52_iterated_shifted_int {h : ℕ} (hh : 2 ≤ h) {ε : ℝ} (hε : 0 < ε) (hεh : ε < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℤ, t ≠ 0 → ∀ A : Finset ℤ,
      C * (A.card : ℝ) ^ ((h : ℝ) - ε) ≤
        max ((A ^ h).card : ℝ) (((A.image (· + t)) ^ h).card : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := SumProduct.iterated_shifted_products 1 h hh hε
  refine ⟨C, hC, fun t ht A ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow (by linarith : (h : ℝ) - ε ≠ 0), mul_zero]
    positivity
  · let A_Q : Finset ℚ := A.image (Int.cast : ℤ → ℚ)
    have hne_Q : A_Q.Nonempty := hne.image _
    have hcard_A : A_Q.card = A.card := Finset.card_image_of_injective A Int.cast_injective
    have hcard_pow : (A_Q ^ h).card = (A ^ h).card := by
      rw [← image_cast_pow, Finset.card_image_of_injective _ Int.cast_injective]
    have hshift : (A.image (· + t)).image (Int.cast : ℤ → ℚ) = A_Q.image (· + (t : ℚ)) := by
      ext z
      simp only [A_Q, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨(a : ℚ), ⟨a, ha, rfl⟩, by push_cast; rfl⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a + t, ⟨a, ha, rfl⟩, by push_cast; rfl⟩
    have hcard_shift_pow : ((A_Q.image (· + (t : ℚ))) ^ h).card = ((A.image (· + t)) ^ h).card := by
      rw [← hshift, ← image_cast_pow, Finset.card_image_of_injective _ Int.cast_injective]
    have ht_Q : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht
    have hres := hbound (F := ℚ) (by simp) ht_Q A_Q hne_Q
    rwa [hcard_A, hcard_pow, hcard_shift_pow] at hres

/-- **Bivariate integer polynomial-image expansion.** For every `r`, `f ≥ 1`, and `0 < ε < 2`,
there is a constant `C > 0` uniform over ALL integer polynomials `g, h : ℤ[X]` with `g ≠ 0`,
`deg g ≤ r`, `1 ≤ deg h ≤ f` and ALL finite sets `A : Finset ℤ` such that
`max #(A * A) #{g(y) * a + h(y) : a, y ∈ A} ≥ C * #A ^ (2 - ε)`. -/
theorem erdos_52_polynomial_image_int {r f : ℕ} (hf : 1 ≤ f) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g h : ℤ[X]), g ≠ 0 → g.natDegree ≤ r →
      1 ≤ h.natDegree → h.natDegree ≤ f → ∀ A : Finset ℤ,
        C * (A.card : ℝ) ^ (2 - ε) ≤
          max ((A * A).card : ℝ)
            ((Finset.image₂ (fun a y ↦ g.eval y * a + h.eval y) A A).card : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := SumProduct.polynomial_bivariate_expansion 1 r f hf hε
  refine ⟨C, hC, fun g h hg hgr hh1 hhf A ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow (by linarith : (2 : ℝ) - ε ≠ 0), mul_zero]
    positivity
  · let A_Q : Finset ℚ := A.image (Int.cast : ℤ → ℚ)
    let g_Q : ℚ[X] := g.map (Int.castRingHom ℚ)
    let h_Q : ℚ[X] := h.map (Int.castRingHom ℚ)
    have hne_Q : A_Q.Nonempty := hne.image _
    have hcard_A : A_Q.card = A.card := Finset.card_image_of_injective A Int.cast_injective
    have hcard_mul : (A_Q * A_Q).card = (A * A).card := by
      rw [← image_cast_mul, Finset.card_image_of_injective _ Int.cast_injective]
    have hg_Q_ne : g_Q ≠ 0 := by
      intro h0
      exact hg ((Polynomial.map_eq_zero_iff Int.cast_injective).mp h0)
    have hg_deg : g_Q.natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
    have hh_deg : h_Q.natDegree = h.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective h
    have heval_map : ∀ (p : ℤ[X]) (y : ℤ),
        (p.map (Int.castRingHom ℚ)).eval (y : ℚ) = ((p.eval y : ℤ) : ℚ) := by
      intro p y
      rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom ℚ) y).symm
    have himg2 :
        (Finset.image₂ (fun a y ↦ g.eval y * a + h.eval y) A A).image (Int.cast : ℤ → ℚ) =
          Finset.image₂ (fun a y ↦ g_Q.eval y * a + h_Q.eval y) A_Q A_Q := by
      ext z
      simp only [A_Q, Finset.mem_image, Finset.mem_image₂]
      constructor
      · rintro ⟨_, ⟨a, ha, y, hy, rfl⟩, rfl⟩
        refine ⟨(a : ℚ), ⟨a, ha, rfl⟩, (y : ℚ), ⟨y, hy, rfl⟩, ?_⟩
        rw [heval_map g y, heval_map h y]
        push_cast
        rfl
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨g.eval y * a + h.eval y, ⟨a, ha, y, hy, rfl⟩, ?_⟩
        rw [heval_map g y, heval_map h y]
        push_cast
        rfl
    have hcard_img2 :
        (Finset.image₂ (fun a y ↦ g_Q.eval y * a + h_Q.eval y) A_Q A_Q).card =
          (Finset.image₂ (fun a y ↦ g.eval y * a + h.eval y) A A).card := by
      rw [← himg2, Finset.card_image_of_injective _ Int.cast_injective]
    have hres := hbound (F := ℚ) (by simp) g_Q h_Q hg_Q_ne (hg_deg ▸ hgr)
      (hh_deg ▸ hh1) (hh_deg ▸ hhf) A_Q hne_Q
    rwa [hcard_A, hcard_mul, hcard_img2] at hres

/-! ### Part 3: Sharpness and Negative Controls -/

/-- Sharpness control 1 (Arithmetic progression): `A = {1, ..., N}` has `#A = N` and
`#(A + A) ≤ 2 * N - 1`, showing `A + A` alone stays linear without `A * A`. -/
theorem ap_sumset_linear (N : ℕ) (hN : 1 ≤ N) :
    let A : Finset ℤ := Finset.Icc 1 (N : ℤ)
    A.card = N ∧ (A + A).card ≤ 2 * N - 1 := by
  intro A
  constructor
  · simp [A, Int.card_Icc]
  · have hsub : A + A ⊆ Finset.Icc (2 : ℤ) (2 * (N : ℤ)) := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      rw [Finset.mem_Icc] at ha hb ⊢
      omega
    have hcard_target : (Finset.Icc (2 : ℤ) (2 * (N : ℤ))).card = 2 * N - 1 := by
      rw [Int.card_Icc]
      omega
    exact (Finset.card_le_card hsub).trans hcard_target.le

/-- Sharpness control 2 (Geometric progression): `A = {2^0, ..., 2^(M - 1)}` has `#A = M` and
`#(A ^ h) ≤ h * (M - 1) + 1`, showing `A ^ h` alone stays linear in `|A|` for every `h ≥ 1`. -/
theorem gp_pow_linear (M h : ℕ) (hM : 1 ≤ M) :
    let A : Finset ℤ := (Finset.range M).image (fun i : ℕ ↦ (2 : ℤ) ^ i)
    A.card = M ∧ (A ^ h).card ≤ h * (M - 1) + 1 := by
  intro A
  have hinj : Function.Injective (fun i : ℕ ↦ (2 : ℤ) ^ i) := by
    intro i j hij
    dsimp only at hij
    have hnat : (2 : ℕ) ^ i = (2 : ℕ) ^ j := by exact_mod_cast hij
    exact Nat.pow_right_injective (by norm_num) hnat
  constructor
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · have hsub : ∀ k : ℕ, A ^ k ⊆ (Finset.range (k * (M - 1) + 1)).image (fun i : ℕ ↦ (2 : ℤ) ^ i) := by
      intro k
      induction k with
      | zero =>
        intro z hz
        simp only [pow_zero, Finset.mem_one] at hz
        subst hz
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
      | succ k ih =>
        rw [pow_succ]
        intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (ih hu)
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_range] at hi hj
        refine Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr ?_, by rw [pow_add]⟩
        have h1 : (k + 1) * (M - 1) = k * (M - 1) + (M - 1) := by ring
        omega
    calc (A ^ h).card
        ≤ ((Finset.range (h * (M - 1) + 1)).image (fun i : ℕ ↦ (2 : ℤ) ^ i)).card :=
          Finset.card_le_card (hsub h)
      _ ≤ (Finset.range (h * (M - 1) + 1)).card := Finset.card_image_le
      _ = h * (M - 1) + 1 := Finset.card_range _

/-- Sharpness control 3 (`t = 0` obstruction): when `t = 0`, `A.image (· + 0) = A`, so the
`max (#(A ^ h)) (#((A.image (· + 0)) ^ h))` bound of `erdos_52_iterated_shifted_int` fails
dramatically on geometric progressions (`≤ h * (M - 1) + 1`). -/
theorem gp_shift_zero_obstruction (M h : ℕ) (hM : 1 ≤ M) :
    let A : Finset ℤ := (Finset.range M).image (fun i : ℕ ↦ (2 : ℤ) ^ i)
    max ((A ^ h).card : ℝ) (((A.image (· + (0 : ℤ))) ^ h).card : ℝ) ≤ (h * (M - 1) + 1 : ℕ) := by
  intro A
  have hzero : A.image (· + (0 : ℤ)) = A := by simp
  rw [hzero, max_self]
  exact_mod_cast (gp_pow_linear M h hM).2

end Erdos52
