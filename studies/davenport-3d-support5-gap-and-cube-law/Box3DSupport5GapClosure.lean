import Init
import Box3DSecondOrderGap

/-!
# Closure of the rank-three support-five gap

For `2 ≤ m₁ ≤ m₂ ≤ m₃` the base study shows that every full-rank minimal zero-sum with exactly five
distinct support vectors in `[-m₁,m₁]×[-m₂,m₂]×[-m₃,m₃]` has length at most `C₃ - 1`, and that
length `C₃ - 2` occurs whenever the box attains the support-four ceiling `C₃`.  This module removes
the remaining value: length `C₃ - 1` never occurs, in any box.

Outline.
1. Two-ray decomposition (`rank3_min5_det012_decomp`, `near_ceiling_chiral`): a five-term atom of
   length `≥ C₃ - 1` lies in a two-dimensional kernel cone whose extreme rays are support-four
   atoms; by the second-order gap one of them is a chiral ceiling circuit `r` of length `C₃`.
2. Kernel calculus (`ker_prop`, `gen_level_one`): the kernel is `ℤ·y ⊕ ℤ·r` with a level-one
   vector `y` (Cramer's rule plus the Bézout identity of `r`).
3. Level argument (`core_level`, `level_one_of_gap`, `pigeon_int`): the binding coordinate turns the
   cone into a two-dimensional lattice problem; an atom of length `≥ C₃ - 1` must sit at level one.
4. Diophantine exclusion (`dio3`, `plus_H5`, `minus_H5`): at level one the fifth vector would be
   `∑ eᵢ vᵢ` with `∑ eᵢ = 2`, which always leaves the box.

Main statements: `box3d_rank3_support5_le_ceiling_sub_two` (all boxes) and
`box3d_rank3_support5_exact` (exact value `C₃ - 2` on attaining boxes).
-/

namespace Box3DSupport5GapClosure
open DavenportSupport4And3DBox
open DavenportSupport4And3DBox.Part2_2D
open DavenportSupport4And3DBox.Part3_2D_Support4
open Box3DDavenportSpectrum
open Box3DSupport5Collapse
open Box3DSecondOrderGap

/-! ## Part 1: Abstract arithmetic of the two-dimensional level structure -/


theorem level_one_of_gap {β κ t qa ca C σS σa c1 k1 σ1 : Int}
    (hβ : 0 < β) (ht1 : 1 ≤ t)
    (hca : ca = β * qa + t * κ) (htri : ca + t ≤ β)
    (hE : β * σa = t * σS + ca * C) (hσa : C - 1 ≤ σa) (hσS : σS ≤ C - 2) (hβS : β ≤ σS)
    (hc1 : κ = β * k1 + c1) (hc10 : 0 ≤ c1) (hc1β : c1 < β)
    (hb1 : β * σ1 = σS + c1 * C) (hσ1 : σ1 ≤ C - 1)
    (hrec : ∀ ℓ q : Int, 1 ≤ ℓ → ℓ < t → 0 ≤ β * q + ℓ * κ → β * q + ℓ * κ ≤ ca → False) :
    t = 1 := by
  by_cases ht2 : t = 1
  · exact ht2
  exfalso
  have ht2 : 2 ≤ t := by omega
  have hC : 3 ≤ C := by omega
  -- Step 1: ca = β - t
  have hca_eq : ca = β - t := by
    by_cases hlt : ca ≤ β - t - 1
    · exfalso
      have p1 : t * σS ≤ t * (C - 2) := Int.mul_le_mul_of_nonneg_left hσS (by omega)
      have p2 : ca * C ≤ (β - t - 1) * C := Int.mul_le_mul_of_nonneg_right hlt (by omega)
      have p3 : β * (C - 1) ≤ β * σa := Int.mul_le_mul_of_nonneg_left hσa (by omega)
      have e1 : t * (C - 2) = t * C - 2 * t := by grind
      have e2 : (β - t - 1) * C = β * C - t * C - C := by grind
      have e3 : β * (C - 1) = β * C - β := by grind
      omega
    · omega
  -- Step 2: t * σS ≥ t * C - β and β ≥ 2 t
  have hkey : t * C - β ≤ t * σS := by
    have p3 : β * (C - 1) ≤ β * σa := Int.mul_le_mul_of_nonneg_left hσa (by omega)
    have e2 : (β - t) * C = β * C - t * C := by grind
    have e3 : β * (C - 1) = β * C - β := by grind
    rw [hca_eq] at hE; omega
  have hβ2t : 2 * t ≤ β := by
    have p1 : t * σS ≤ t * (C - 2) := Int.mul_le_mul_of_nonneg_left hσS (by omega)
    have e1 : t * (C - 2) = t * C - 2 * t := by grind
    omega
  -- Step 3: c1 ≠ β - 1
  have hc1ne : c1 ≠ β - 1 := by
    intro hc
    have p2 : β * σ1 ≤ β * (C - 1) := Int.mul_le_mul_of_nonneg_left hσ1 (by omega)
    rw [hc] at hb1
    have e4 : (β - 1) * C = β * C - C := by grind
    have e3 : β * (C - 1) = β * C - β := by grind
    have hS' : σS ≤ C - β := by omega
    have p1 : t * σS ≤ t * (C - β) := Int.mul_le_mul_of_nonneg_left hS' (by omega)
    have e1 : t * (C - β) = t * C - t * β := by grind
    have p5 : 2 * β ≤ t * β := Int.mul_le_mul_of_nonneg_right ht2 (by omega)
    omega
  -- Step 4: record at ℓ = 1 gives c1 > β - t
  have hc1gt : β - t < c1 := by
    by_cases h : c1 ≤ β - t
    · exfalso
      apply hrec 1 (-k1) (by omega) (by omega)
      · have e : β * (-k1) + 1 * κ = c1 := by rw [hc1]; grind
        omega
      · have e : β * (-k1) + 1 * κ = c1 := by rw [hc1]; grind
        omega
    · omega
  -- Step 5: n := β - c1 ∈ [2, t - 1]; ℓ0 := (β - 1) / n
  generalize hn : β - c1 = n at *
  have hn2 : 2 ≤ n := by omega
  have hnt : n < t := by omega
  have hdm : (β - 1) % n + n * ((β - 1) / n) = β - 1 := by rw [Int.emod_def]; omega
  have hm0 := Int.emod_nonneg (β - 1) (show n ≠ 0 by omega)
  have hmlt := Int.emod_lt_of_pos (β - 1) (show 0 < n by omega)
  generalize (β - 1) / n = ℓ0 at *
  generalize (β - 1) % n = ρ at *
  -- β - 1 = ρ + n * ℓ0, 0 ≤ ρ < n
  have hℓ0 : 1 ≤ ℓ0 := by
    by_cases h : ℓ0 ≤ 0
    · have : n * ℓ0 ≤ n * 0 := Int.mul_le_mul_of_nonneg_left h (by omega)
      omega
    · omega
  by_cases hcase : ℓ0 < t
  · -- record at ℓ0 with value β - ℓ0 * n
    have hval : β * (1 - ℓ0 * k1 - ℓ0) + ℓ0 * κ = β - ℓ0 * n := by
      rw [hc1]; have : c1 = β - n := by omega
      rw [this]; grind
    have hle : ℓ0 * n ≤ β - 1 := by
      have : ℓ0 * n = n * ℓ0 := Int.mul_comm _ _
      omega
    by_cases hsmall : t ≤ ℓ0 * n
    · exact hrec ℓ0 (1 - ℓ0 * k1 - ℓ0) hℓ0 hcase (by omega) (by omega)
    · have : ℓ0 * n = n * ℓ0 := Int.mul_comm _ _
      omega
  · -- ℓ0 ≥ t: then t * n ≤ β - 1, and β ∣ t * (n - 1) with 0 < t*(n-1) < β
    have htn : t * n ≤ ℓ0 * n := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hcomm : ℓ0 * n = n * ℓ0 := Int.mul_comm _ _
    have hdiv : t * n - t = β * (qa + t * k1 + t - 1) := by
      have hc1' : c1 = β - n := by omega
      rw [hca_eq, hc1, hc1'] at hca
      grind
    have hpos : 1 ≤ t * n - t := by
      have : 2 * t ≤ t * n := by
        have := Int.mul_le_mul_of_nonneg_left hn2 (show 0 ≤ t by omega)
        rw [Int.mul_comm t 2] at this; omega
      omega
    generalize qa + t * k1 + t - 1 = Q at hdiv
    by_cases hQ : 1 ≤ Q
    · have : β * 1 ≤ β * Q := Int.mul_le_mul_of_nonneg_left hQ (by omega)
      omega
    · have : β * Q ≤ β * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega



theorem dio_coord_bounds {m P X : Int} (hm : 2 ≤ m) (hX : X = m * P) :
    (P = 0 ∧ X = 0) ∨ (1 ≤ P ∧ m + 2 * P - 2 ≤ X) ∨ (P ≤ -1 ∧ X ≤ -m + 2 * P + 2) := by
  rcases Int.lt_trichotomy P 0 with h | h | h
  · right; right
    have : 0 ≤ (m - 2) * (-P - 1) := Int.mul_nonneg (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    have e : (m - 2) * (-P - 1) = -(m * P) - m + 2 * P + 2 := by grind
    omega
  · left; subst h; simp at hX; exact ⟨rfl, hX⟩
  · right; left
    have : 0 ≤ (m - 2) * (P - 1) := Int.mul_nonneg (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    have e : (m - 2) * (P - 1) = m * P - m - 2 * P + 2 := by grind
    omega

/-- Cyclic Diophantine exclusion: no integers `α β γ` satisfy the three box constraints. -/
theorem dio3 {m1 m2 m3 α β γ : Int} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (h1l : -m1 ≤ 2 * (m1 * (α + β - 1)) - α) (h1r : 2 * (m1 * (α + β - 1)) - α ≤ m1)
    (h2l : -m2 ≤ 2 * (m2 * (β + γ - 1)) - β) (h2r : 2 * (m2 * (β + γ - 1)) - β ≤ m2)
    (h3l : -m3 ≤ 2 * (m3 * (γ + α - 1)) - γ) (h3r : 2 * (m3 * (γ + α - 1)) - γ ≤ m3) :
    False := by
  have c1 := dio_coord_bounds (P := α + β - 1) hm1 rfl
  have c2 := dio_coord_bounds (P := β + γ - 1) hm2 rfl
  have c3 := dio_coord_bounds (P := γ + α - 1) hm3 rfl
  generalize m1 * (α + β - 1) = X1 at *
  generalize m2 * (β + γ - 1) = X2 at *
  generalize m3 * (γ + α - 1) = X3 at *
  rcases c1 with c1 | c1 | c1 <;> rcases c2 with c2 | c2 | c2 <;> rcases c3 with c3 | c3 | c3 <;> omega


/-- Pigeonhole on an integer interval: `n` pairwise distinct values in `[lo, lo + m)` force `n ≤ m`. -/
theorem pigeon_int (n : Nat) : ∀ (f : Int → Int) (lo m : Int), 0 ≤ m →
    (∀ i, 1 ≤ i → i ≤ (n : Int) → lo ≤ f i ∧ f i < lo + m) →
    (∀ i j, 1 ≤ i → i ≤ (n : Int) → 1 ≤ j → j ≤ (n : Int) → f i = f j → i = j) →
    (n : Int) ≤ m := by
  induction n with
  | zero => intro f lo m hm _ _; omega
  | succ n ih =>
    intro f lo m hm hr hinj
    have hN := hr ((n : Int) + 1) (by omega) (by omega)
    let g : Int → Int := fun i => if f i = lo + m - 1 then f ((n : Int) + 1) else f i
    have key := ih g lo (m - 1) (by omega) ?_ ?_
    · omega
    · intro i hi1 hin
      have hfi := hr i hi1 (by omega)
      rcases Classical.em (f i = lo + m - 1) with h | h
      · have hne : f ((n : Int) + 1) ≠ lo + m - 1 := by
          intro h'
          have := hinj i ((n : Int) + 1) hi1 (by omega) (by omega) (by omega) (h.trans h'.symm)
          omega
        have hg : g i = f ((n : Int) + 1) := by simp only [g, h, ite_true]
        rw [hg]; omega
      · have hg : g i = f i := by simp only [g, h, ite_false]
        rw [hg]; omega
    · intro i j hi1 hin hj1 hjn hg
      rcases Classical.em (f i = lo + m - 1) with h1 | h1 <;>
      rcases Classical.em (f j = lo + m - 1) with h2 | h2
      · exact hinj i j hi1 (by omega) hj1 (by omega) (h1.trans h2.symm)
      · simp only [g, h1, h2, ite_true, ite_false] at hg
        have := hinj ((n : Int) + 1) j (by omega) (by omega) hj1 (by omega) hg; omega
      · simp only [g, h1, h2, ite_true, ite_false] at hg
        have := hinj i ((n : Int) + 1) hi1 (by omega) (by omega) (by omega) hg; omega
      · simp only [g, h1, h2, ite_false] at hg
        exact hinj i j hi1 (by omega) hj1 (by omega) hg

/-- Least positive witness of a predicate on the integers (no `Nat.find` in `Init`). -/
theorem int_least (P : Int → Prop) (hpos : ∀ k, P k → 1 ≤ k) (n : Nat) :
    ∀ k : Int, k ≤ (n : Int) → P k → ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  induction n with
  | zero => intro k hk hP; have := hpos k hP; omega
  | succ n ih =>
    intro k hk hP
    rcases Classical.em (∃ k', k' ≤ (n : Int) ∧ P k') with h | h
    · obtain ⟨k', hk', hP'⟩ := h; exact ih k' hk' hP'
    · exact ⟨k, hP, fun k' hk' hP' => h ⟨k', by omega, hP'⟩⟩

/-! ## Part 2: Kernel calculus for five vectors in `ℤ³` -/

theorem zs_lin4 {v : Fin 5 → Int × Int × Int} {x0 x1 x2 x3 : Fin 5 → Int} (α0 α1 α2 α3 : Int)
    (h0 : ZeroSum5_3D v x0) (h1 : ZeroSum5_3D v x1) (h2 : ZeroSum5_3D v x2) (h3 : ZeroSum5_3D v x3) :
    ZeroSum5_3D v (fun i => α0 * x0 i + α1 * x1 i + α2 * x2 i + α3 * x3 i) := by
  refine ⟨?_, ?_, ?_⟩
  · have e : sum5 (fun i => (α0 * x0 i + α1 * x1 i + α2 * x2 i + α3 * x3 i) * (v i).1) =
        α0 * sum5 (fun i => x0 i * (v i).1) + α1 * sum5 (fun i => x1 i * (v i).1) +
        α2 * sum5 (fun i => x2 i * (v i).1) + α3 * sum5 (fun i => x3 i * (v i).1) := by
      dsimp [sum5]; grind
    rw [e, h0.1, h1.1, h2.1, h3.1]; simp
  · have e : sum5 (fun i => (α0 * x0 i + α1 * x1 i + α2 * x2 i + α3 * x3 i) * (v i).2.1) =
        α0 * sum5 (fun i => x0 i * (v i).2.1) + α1 * sum5 (fun i => x1 i * (v i).2.1) +
        α2 * sum5 (fun i => x2 i * (v i).2.1) + α3 * sum5 (fun i => x3 i * (v i).2.1) := by
      dsimp [sum5]; grind
    rw [e, h0.2.1, h1.2.1, h2.2.1, h3.2.1]; simp
  · have e : sum5 (fun i => (α0 * x0 i + α1 * x1 i + α2 * x2 i + α3 * x3 i) * (v i).2.2) =
        α0 * sum5 (fun i => x0 i * (v i).2.2) + α1 * sum5 (fun i => x1 i * (v i).2.2) +
        α2 * sum5 (fun i => x2 i * (v i).2.2) + α3 * sum5 (fun i => x3 i * (v i).2.2) := by
      dsimp [sum5]; grind
    rw [e, h0.2.2, h1.2.2, h2.2.2, h3.2.2]; simp

theorem zs_lin {v : Fin 5 → Int × Int × Int} {x z : Fin 5 → Int} (α β : Int)
    (hx : ZeroSum5_3D v x) (hz : ZeroSum5_3D v z) :
    ZeroSum5_3D v (fun i => α * x i + β * z i) := by
  have h := zs_lin4 α β 0 0 hx hz hz hz
  simp only [Int.zero_mul, Int.add_zero] at h
  exact h

/-- Two kernel vectors vanishing at index `4` are proportional when `det(v₀,v₁,v₂) ≠ 0`. -/
theorem ker_prop {v : Fin 5 → Int × Int × Int} (hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0)
    {x z : Fin 5 → Int} (hx : ZeroSum5_3D v x) (hz : ZeroSum5_3D v z)
    (hx4 : x 4 = 0) (hz4 : z 4 = 0) :
    ∀ i, z 3 * x i = x 3 * z i := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hz1, hz2, hz3⟩ := hz
  dsimp [sum5] at hx1 hx2 hx3 hz1 hz2 hz3
  rw [hx4] at hx1 hx2 hx3
  rw [hz4] at hz1 hz2 hz3
  obtain ⟨e0, e1, e2⟩ := det3_kill_zero (c0 := z 3 * x 0 - x 3 * z 0) (c1 := z 3 * x 1 - x 3 * z 1)
    (c2 := z 3 * x 2 - x 3 * z 2) hdet (by grind) (by grind) (by grind)
  intro i
  rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · exact Int.mul_comm _ _
  · rw [hx4, hz4]; simp

/-- Level-one generation: if the cofactors of `v₀,…,v₃` are `±r` and `r` has Bézout coefficients,
    then some kernel vector has last coordinate `1`. -/
theorem gen_level_one {v : Fin 5 → Int × Int × Int} {r ur : Fin 5 → Int} {ε : Int}
    (hε : ε = 1 ∨ ε = -1)
    (hc0 : det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * r 0) (hc1 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * r 1)
    (hc2 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * r 2) (hc3 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 = ε * r 3)
    (hr4 : r 4 = 0) (hbez : sum5 (fun i => ur i * r i) = 1) :
    ∃ y : Fin 5 → Int, ZeroSum5_3D v y ∧ y 4 = 1 := by
  obtain ⟨a1, a2, a3, _⟩ := cramer4_3d (v 4).1 (v 4).2.1 (v 4).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  obtain ⟨b1, b2, b3, _⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  obtain ⟨c1, c2, c3, _⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  obtain ⟨d1, d2, d3, _⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 4).1 (v 4).2.1 (v 4).2.2
  let z0 : Fin 5 → Int
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => -det3 (v 4).1 (v 4).2.1 (v 4).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨2, _⟩ => det3 (v 4).1 (v 4).2.1 (v 4).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨3, _⟩ => -det3 (v 4).1 (v 4).2.1 (v 4).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2
    | ⟨4, _⟩ => det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  let z1 : Fin 5 → Int
    | ⟨0, _⟩ => det3 (v 4).1 (v 4).2.1 (v 4).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨3, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 2).1 (v 2).2.1 (v 2).2.2
    | ⟨4, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  let z2 : Fin 5 → Int
    | ⟨0, _⟩ => det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨1, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 4).1 (v 4).2.1 (v 4).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 4).1 (v 4).2.1 (v 4).2.2
    | ⟨4, _⟩ => det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
  let z3 : Fin 5 → Int
    | ⟨0, _⟩ => det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 4).1 (v 4).2.1 (v 4).2.2
    | ⟨1, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 4).1 (v 4).2.1 (v 4).2.2
    | ⟨2, _⟩ => det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 4).1 (v 4).2.1 (v 4).2.2
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2
  have hz0 : ZeroSum5_3D v z0 :=
    ⟨by dsimp [sum5, z0]; omega, by dsimp [sum5, z0]; omega, by dsimp [sum5, z0]; omega⟩
  have hz1 : ZeroSum5_3D v z1 :=
    ⟨by dsimp [sum5, z1]; omega, by dsimp [sum5, z1]; omega, by dsimp [sum5, z1]; omega⟩
  have hz2 : ZeroSum5_3D v z2 :=
    ⟨by dsimp [sum5, z2]; omega, by dsimp [sum5, z2]; omega, by dsimp [sum5, z2]; omega⟩
  have hz3 : ZeroSum5_3D v z3 :=
    ⟨by dsimp [sum5, z3]; omega, by dsimp [sum5, z3]; omega, by dsimp [sum5, z3]; omega⟩
  refine ⟨_, zs_lin4 (ε * ur 0) (ε * ur 1) (ε * ur 2) (ε * ur 3) hz0 hz1 hz2 hz3, ?_⟩
  have e0 : z0 4 = ε * r 0 := hc0
  have e1 : z1 4 = ε * r 1 := hc1
  have e2 : z2 4 = ε * r 2 := hc2
  have e3 : z3 4 = ε * r 3 := hc3
  show ε * ur 0 * z0 4 + ε * ur 1 * z1 4 + ε * ur 2 * z2 4 + ε * ur 3 * z3 4 = 1
  rw [e0, e1, e2, e3]
  dsimp [sum5] at hbez
  rw [hr4] at hbez
  rcases hε with rfl | rfl <;> grind

/-- Minimal ratio among the first four coordinates. -/
theorem argmin4 {y r : Fin 5 → Int} (h0 : 0 < r 0) (h1 : 0 < r 1) (h2 : 0 < r 2) (h3 : 0 < r 3) :
    ∃ j : Fin 5, j ≠ 4 ∧ 0 < r j ∧ ∀ i : Fin 5, i ≠ 4 → y j * r i ≤ y i * r j := by
  have h01 : ∃ p : Fin 5, p ≠ 4 ∧ 0 < r p ∧ y p * r 0 ≤ y 0 * r p ∧ y p * r 1 ≤ y 1 * r p := by
    by_cases h : y 0 * r 1 ≤ y 1 * r 0
    · exact ⟨0, by decide, h0, by omega, h⟩
    · exact ⟨1, by decide, h1, by omega, by omega⟩
  have h23 : ∃ p : Fin 5, p ≠ 4 ∧ 0 < r p ∧ y p * r 2 ≤ y 2 * r p ∧ y p * r 3 ≤ y 3 * r p := by
    by_cases h : y 2 * r 3 ≤ y 3 * r 2
    · exact ⟨2, by decide, h2, by omega, h⟩
    · exact ⟨3, by decide, h3, by omega, by omega⟩
  rcases h01 with ⟨p1, hp1, hr1, hp10, hp11⟩
  rcases h23 with ⟨p2, hp2, hr2, hp22, hp23⟩
  by_cases h : y p1 * r p2 ≤ y p2 * r p1
  · refine ⟨p1, hp1, hr1, fun i hi => ?_⟩
    rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
    · exact hp10
    · exact hp11
    · exact ratio_trans hr1 hr2 h2 h hp22
    · exact ratio_trans hr1 hr2 h3 h hp23
    · exact absurd rfl hi
  · have h' : y p2 * r p1 ≤ y p1 * r p2 := by omega
    refine ⟨p2, hp2, hr2, fun i hi => ?_⟩
    rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
    · exact ratio_trans hr2 hr1 h0 h' hp10
    · exact ratio_trans hr2 hr1 h1 h' hp11
    · exact hp22
    · exact hp23
    · exact absurd rfl hi

/-! ## Part 3: The level argument for a ceiling circuit plus one extra vector -/

/-- Core level theorem.  Let `v₀,…,v₃` have cofactor vector `ε·(D₀,…,D₃)` with all `Dᵢ > 0`,
    `∑ Dᵢ = C`, and let `r` be the corresponding primitive circuit (Bézout coefficients `ur`).
    Assume (H4) minimal zero-sums missing one of `v₀,…,v₃` have length `≤ C - 2`,
    (H5) `v₄` is not of the form `∑ eᵢ vᵢ` with `∑ eᵢ = 2`, and (H6) full-support minimal
    zero-sums have length `≤ C - 1`.  Then every full-support minimal zero-sum has length `≤ C - 2`. -/
theorem core_level {C ε D0 D1 D2 D3 : Int} {v : Fin 5 → Int × Int × Int} {a r ur : Fin 5 → Int}
    (hε : ε = 1 ∨ ε = -1)
    (hc0 : det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * D0) (hc1 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * D1)
    (hc2 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * D2) (hc3 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 = ε * D3)
    (hD0 : 0 < D0) (hD1 : 0 < D1) (hD2 : 0 < D2) (hD3 : 0 < D3) (hDs : D0 + D1 + D2 + D3 = C)
    (hr4 : r 4 = 0) (hzr : ZeroSum5_3D v r) (hrs : sum5 r = C)
    (hbez : sum5 (fun i => ur i * r i) = 1)
    (ha : ∀ i, 0 < a i) (hza : ZeroSum5_3D v a) (hmin : Minimal5_3D v a)
    (H4 : ∀ b : Fin 5 → Int, (∀ i, 0 ≤ b i) → 0 < sum5 b → ZeroSum5_3D v b → Minimal5_3D v b →
      (b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0 ∨ b 3 = 0) → sum5 b ≤ C - 2)
    (H5 : ∀ x : Fin 5 → Int, ZeroSum5_3D v x → x 4 = -1 → sum5 x = 1 → False)
    (H6 : ∀ b : Fin 5 → Int, (∀ i, 0 < b i) → ZeroSum5_3D v b → Minimal5_3D v b →
      sum5 b ≤ C - 1) :
    sum5 a ≤ C - 2 := by
  have hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0 := by
    intro h; rw [h] at hc3; rcases hε with rfl | rfl <;> omega
  -- Step 1: `r` is the cofactor circuit `D`.
  let dv : Fin 5 → Int
    | ⟨0, _⟩ => D0
    | ⟨1, _⟩ => D1
    | ⟨2, _⟩ => D2
    | ⟨3, _⟩ => D3
    | ⟨4, _⟩ => 0
  have hzd : ZeroSum5_3D v dv := by
    obtain ⟨cx, cy, cz, _⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    rw [hc0, hc1, hc2, hc3] at cx cy cz
    have ex : D0 * (v 0).1 + D1 * (v 1).1 + D2 * (v 2).1 + D3 * (v 3).1 = 0 := by
      rcases hε with rfl | rfl <;> grind
    have ey : D0 * (v 0).2.1 + D1 * (v 1).2.1 + D2 * (v 2).2.1 + D3 * (v 3).2.1 = 0 := by
      rcases hε with rfl | rfl <;> grind
    have ez : D0 * (v 0).2.2 + D1 * (v 1).2.2 + D2 * (v 2).2.2 + D3 * (v 3).2.2 = 0 := by
      rcases hε with rfl | rfl <;> grind
    exact ⟨by dsimp [sum5, dv]; omega, by dsimp [sum5, dv]; omega, by dsimp [sum5, dv]; omega⟩
  have hp := ker_prop hdet hzr hzd hr4 rfl
  have hp0 : D3 * r 0 = r 3 * D0 := hp 0
  have hp1 : D3 * r 1 = r 3 * D1 := hp 1
  have hp2 : D3 * r 2 = r 3 * D2 := hp 2
  have hr3 : r 3 = D3 := by
    have hs : r 0 + r 1 + r 2 + r 3 = C := by dsimp [sum5] at hrs; rw [hr4] at hrs; omega
    have e : C * D3 = C * r 3 := by
      have : D3 * (r 0 + r 1 + r 2 + r 3) = r 3 * (D0 + D1 + D2 + D3) := by grind
      rw [hs, hDs] at this; grind
    exact (Int.eq_of_mul_eq_mul_left (by omega) e).symm
  have hr0 : r 0 = D0 := by
    rw [hr3] at hp0; exact Int.eq_of_mul_eq_mul_left (by omega) hp0
  have hr1 : r 1 = D1 := by
    rw [hr3] at hp1; exact Int.eq_of_mul_eq_mul_left (by omega) hp1
  have hr2 : r 2 = D2 := by
    rw [hr3] at hp2; exact Int.eq_of_mul_eq_mul_left (by omega) hp2
  have hrpos : ∀ i, i ≠ 4 → 0 < r i := by
    intro i hi; rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · exact absurd rfl hi
  have hrnn : ∀ i, 0 ≤ r i := by
    intro i; rcases Classical.em (i = 4) with h | h
    · rw [h, hr4]; omega
    · have := hrpos i h; omega
  -- Step 2: kernel vectors vanishing at `4` are integer multiples of `r`.
  have krep : ∀ x : Fin 5 → Int, ZeroSum5_3D v x → x 4 = 0 →
      ∀ i, x i = sum5 (fun k => ur k * x k) * r i := by
    intro x hx hx4 i
    have hq := ker_prop hdet hx hzr hx4 hr4
    have pk : ∀ k, x i * r k = x k * r i := by
      intro k
      have h1 := hq i
      have h2 := hq k
      have e : r 3 * (x i * r k - x k * r i) = 0 := by grind
      rcases Int.mul_eq_zero.1 e with h | h
      · omega
      · omega
    have p0 := pk 0
    have p1 := pk 1
    have p2 := pk 2
    have p3 := pk 3
    have p4 := pk 4
    dsimp [sum5] at hbez ⊢
    grind
  -- Step 3: a level-one kernel vector `y`.
  obtain ⟨y, hzy, hy4⟩ := gen_level_one (r := r) (ur := ur) hε (by rw [hr0]; exact hc0)
    (by rw [hr1]; exact hc1) (by rw [hr2]; exact hc2) (by rw [hr3]; exact hc3) hr4 hbez
  have rep : ∀ x : Fin 5 → Int, ZeroSum5_3D v x → ∃ μ : Int, ∀ i, x i = x 4 * y i + μ * r i := by
    intro x hx
    have hx' := zs_lin 1 (-(x 4)) hx hzy
    have h4 : 1 * x 4 + -(x 4) * y 4 = 0 := by rw [hy4]; omega
    refine ⟨sum5 (fun k => ur k * (1 * x k + -(x 4) * y k)), fun i => ?_⟩
    have := krep _ hx' h4 i
    simp only [Int.neg_mul, Int.one_mul] at this ⊢
    omega
  -- Step 4: the binding coordinate `j`.
  obtain ⟨j, hj4, hrj, hjmin⟩ := argmin4 (y := y) (hrpos 0 (by decide)) (hrpos 1 (by decide))
    (hrpos 2 (by decide)) (hrpos 3 (by decide))
  have bind : ∀ x : Fin 5 → Int, ZeroSum5_3D v x → 0 ≤ x 4 → 0 ≤ x j → ∀ i, 0 ≤ x i := by
    intro x hx hx4 hxj i
    obtain ⟨μ, hμ⟩ := rep x hx
    rcases Classical.em (i = 4) with hi | hi
    · rw [hi]; exact hx4
    · have hmi := hjmin i hi
      have e1 := hμ i
      have e2 := hμ j
      have key : x i * r j = r i * x j + x 4 * (y i * r j - y j * r i) := by grind
      have q1 : 0 ≤ x 4 * (y i * r j - y j * r i) := Int.mul_nonneg hx4 (by omega)
      have q2 : 0 ≤ r i * x j := Int.mul_nonneg (hrnn i) hxj
      by_cases hneg : 0 ≤ x i
      · exact hneg
      · have := Int.mul_neg_of_neg_of_pos (show x i < 0 by omega) hrj
        omega
  -- Step 5: the least level `β` of the second extreme ray.
  obtain ⟨β, ⟨hβ1, η, hη⟩, hβmin⟩ := int_least (fun k => 1 ≤ k ∧ ∃ q, k * y j = r j * q)
    (fun k h => h.1) (r j).toNat (r j) (by omega) ⟨by omega, y j, rfl⟩
  have hβdiv : ∀ k, 1 ≤ k → k < β → ∀ q, k * y j ≠ r j * q :=
    fun k hk1 hkβ q hq => hβmin k hkβ ⟨hk1, q, hq⟩
  -- Step 6: the second extreme ray `s` and its length bound.
  let s : Fin 5 → Int := fun i => β * y i + (-η) * r i
  have hzs : ZeroSum5_3D v s := zs_lin β (-η) hzy hzr
  have hse : ∀ i, s i = β * y i - η * r i := fun i => by
    simp only [s, Int.neg_mul]; omega
  have hs4 : s 4 = β := by rw [hse, hy4, hr4]; omega
  have hsj : s j = 0 := by rw [hse, hη]; grind
  have hsnn : ∀ i, 0 ≤ s i := bind s hzs (by omega) (by omega)
  have hsmin : Minimal5_3D v s := by
    intro b hb hpos hzb i
    obtain ⟨μ, hμ⟩ := rep b hzb
    have hbj : b j = 0 := by have := hb j; omega
    have hb4 : 0 ≤ b 4 ∧ b 4 ≤ β := by have := hb 4; omega
    have hbj' := hμ j
    rcases Classical.em (b 4 = 0) with h0 | h0
    · exfalso
      have hμ0 : μ = 0 := by
        have e : μ * r j = 0 := by rw [h0] at hbj'; omega
        rcases Int.mul_eq_zero.1 e with h | h
        · exact h
        · omega
      have hall : ∀ k, b k = 0 := fun k => by rw [hμ k, h0, hμ0]; simp
      dsimp [sum5] at hpos
      rw [hall 0, hall 1, hall 2, hall 3, hall 4] at hpos
      omega
    · have hb4β : b 4 = β := by
        by_cases hne : b 4 = β
        · exact hne
        · exact absurd (by grind) (hβdiv (b 4) (by omega) (by omega) (-μ))
      have hμη : μ = -η := by
        have e : r j * (μ + η) = 0 := by rw [hb4β] at hbj'; grind
        rcases Int.mul_eq_zero.1 e with h | h
        · omega
        · omega
      rw [hμ i, hb4β, hμη]
  have hspos : 0 < sum5 s := by
    have := hsnn 0; have := hsnn 1; have := hsnn 2; have := hsnn 3
    dsimp [sum5]; omega
  have hsz : s 0 = 0 ∨ s 1 = 0 ∨ s 2 = 0 ∨ s 3 = 0 := by
    rcases fin5_elim j with h | h | h | h | h <;> rw [h] at hsj
    · exact Or.inl hsj
    · exact Or.inr (Or.inl hsj)
    · exact Or.inr (Or.inr (Or.inl hsj))
    · exact Or.inr (Or.inr (Or.inr hsj))
    · exact absurd h hj4
  have hSle : sum5 s ≤ C - 2 := H4 s hsnn hspos hzs hsmin hsz
  have hSge : β ≤ sum5 s := by
    have := hsnn 0; have := hsnn 1; have := hsnn 2; have := hsnn 3
    dsimp [sum5]; omega
  -- Step 7: the least level-one vector `b1`.
  let k1 := y j / r j
  let b1 : Fin 5 → Int := fun i => 1 * y i + (-k1) * r i
  have hzb1 : ZeroSum5_3D v b1 := zs_lin 1 (-k1) hzy hzr
  have hb1e : ∀ i, b1 i = y i - k1 * r i := fun i => by
    simp only [b1, Int.neg_mul, Int.one_mul]; omega
  have hb14 : b1 4 = 1 := by rw [hb1e, hy4, hr4]; omega
  have hb1j : b1 j = y j % r j := by rw [hb1e, Int.emod_def]; grind
  have hb1j0 : 0 ≤ b1 j := by rw [hb1j]; exact Int.emod_nonneg _ (by omega)
  have hb1jl : b1 j < r j := by rw [hb1j]; exact Int.emod_lt_of_pos _ hrj
  have hb1nn : ∀ i, 0 ≤ b1 i := bind b1 hzb1 (by omega) hb1j0
  have hb1min : Minimal5_3D v b1 := by
    intro b hb hpos hzb i
    obtain ⟨μ, hμ⟩ := rep b hzb
    have hb4 : b 4 = 0 ∨ b 4 = 1 := by have := hb 4; omega
    have hbj := hμ j
    have hbjb := hb j
    rcases hb4 with h0 | h1
    · exfalso
      rw [h0] at hbj
      have hμ0 : μ = 0 := by
        have hlo : 0 ≤ μ * r j := by omega
        have hhi : μ * r j < 1 * r j := by omega
        have q1 : 0 ≤ μ := by
          by_cases h : 0 ≤ μ
          · exact h
          · have := Int.mul_neg_of_neg_of_pos (show μ < 0 by omega) hrj; omega
        have q2 : μ < 1 := Int.lt_of_mul_lt_mul_right hhi (by omega)
        omega
      have hall : ∀ k, b k = 0 := fun k => by rw [hμ k, h0, hμ0]; simp
      dsimp [sum5] at hpos
      rw [hall 0, hall 1, hall 2, hall 3, hall 4] at hpos
      omega
    · rw [h1] at hbj
      have hb1jv := hb1e j
      have e : b j - b1 j = (μ + k1) * r j := by grind
      have hlo : (-1) * r j < (μ + k1) * r j := by omega
      have hhi : (μ + k1) * r j ≤ 0 := by omega
      have q1 : μ + k1 ≤ 0 := by
        by_cases h : μ + k1 ≤ 0
        · exact h
        · have := Int.mul_pos (show 0 < μ + k1 by omega) hrj; omega
      have q2 : -1 < μ + k1 := Int.lt_of_mul_lt_mul_right hlo (by omega)
      have hμk : μ = -k1 := by omega
      rw [hμ i, h1, hμk]
  have hb1pos : 0 < sum5 b1 := by
    have := hb1nn 0; have := hb1nn 1; have := hb1nn 2; have := hb1nn 3
    dsimp [sum5]; omega
  have hσ1 : sum5 b1 ≤ C - 1 := by
    rcases Classical.em (b1 0 = 0 ∨ b1 1 = 0 ∨ b1 2 = 0 ∨ b1 3 = 0) with hz | hz
    · have := H4 b1 hb1nn hb1pos hzb1 hb1min hz; omega
    · have hall : ∀ i, 0 < b1 i := by
        intro i
        have := hb1nn i
        rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
        · by_cases h : b1 0 = 0
          · exact absurd (Or.inl h) hz
          · omega
        · by_cases h : b1 1 = 0
          · exact absurd (Or.inr (Or.inl h)) hz
          · omega
        · by_cases h : b1 2 = 0
          · exact absurd (Or.inr (Or.inr (Or.inl h))) hz
          · omega
        · by_cases h : b1 3 = 0
          · exact absurd (Or.inr (Or.inr (Or.inr h))) hz
          · omega
        · omega
      exact H6 b1 hall hzb1 hb1min
  -- Step 8: the atom `a` at level `t = a 4`.
  by_cases hcon : sum5 a ≤ C - 2
  · exact hcon
  exfalso
  have hσa : C - 1 ≤ sum5 a := by omega
  obtain ⟨la, hla⟩ := rep a hza
  have ht1 : 1 ≤ a 4 := ha 4
  have haj : 0 < a j := ha j
  have hajr : a j < r j := by
    by_cases hlt : a j < r j
    · exact hlt
    · exfalso
      let b : Fin 5 → Int := fun i => 1 * a i + (-1) * r i
      have hzb : ZeroSum5_3D v b := zs_lin 1 (-1) hza hzr
      have hbe : ∀ i, b i = a i - r i := fun i => by simp only [b]; omega
      have hbnn := bind b hzb (by rw [hbe, hr4]; omega) (by rw [hbe]; omega)
      have hb_bnd : ∀ i, 0 ≤ b i ∧ b i ≤ a i := fun i =>
        ⟨hbnn i, by rw [hbe]; have := hrnn i; omega⟩
      have hbpos : 0 < sum5 b := by
        have := hbnn 0; have := hbnn 1; have := hbnn 2; have := hbnn 3
        have h4 : b 4 = a 4 := by rw [hbe, hr4]; omega
        dsimp [sum5]; omega
      have := hmin b hb_bnd hbpos hzb 0
      rw [hbe] at this; omega
  have hrecA : ∀ ℓ μ : Int, 1 ≤ ℓ → ℓ < a 4 → 0 ≤ ℓ * y j + μ * r j →
      ℓ * y j + μ * r j ≤ a j → False := by
    intro ℓ μ hl1 hlt hx0 hxa
    let x : Fin 5 → Int := fun i => ℓ * y i + μ * r i
    have hzx : ZeroSum5_3D v x := zs_lin ℓ μ hzy hzr
    have hx4 : x 4 = ℓ := by simp only [x]; rw [hy4, hr4]; omega
    have hxnn := bind x hzx (by omega) hx0
    let w : Fin 5 → Int := fun i => 1 * a i + (-1) * x i
    have hzw : ZeroSum5_3D v w := zs_lin 1 (-1) hza hzx
    have hwe : ∀ i, w i = a i - x i := fun i => by simp only [w]; omega
    have hwnn := bind w hzw (by rw [hwe, hx4]; omega)
      (by rw [hwe]; show 0 ≤ a j - (ℓ * y j + μ * r j); omega)
    have hx_bnd : ∀ i, 0 ≤ x i ∧ x i ≤ a i := fun i =>
      ⟨hxnn i, by have := hwnn i; rw [hwe] at this; omega⟩
    have hxpos : 0 < sum5 x := by
      have := hxnn 0; have := hxnn 1; have := hxnn 2; have := hxnn 3
      dsimp [sum5]; omega
    have := hmin x hx_bnd hxpos hzx 4
    omega
  -- Step 9: normalised data for the abstract level lemma.
  let ca := β * la + a 4 * η
  let c1 := η - β * k1
  have hlaj := hla j
  have hrjca : r j * ca = β * a j := by grind
  have hrjc1 : r j * c1 = β * b1 j := by rw [hb1e]; grind
  have hca0 : 0 < ca := by
    have : 0 < r j * ca := by rw [hrjca]; exact Int.mul_pos (by omega) haj
    exact Int.pos_of_mul_pos_right this hrj
  have hcaβ : ca < β := by
    have : r j * ca < r j * β := by
      rw [hrjca]
      have := Int.mul_lt_mul_of_pos_left hajr (show 0 < β by omega)
      grind
    exact Int.lt_of_mul_lt_mul_left this (by omega)
  have hc10 : 0 ≤ c1 := by
    by_cases h : 0 ≤ c1
    · exact h
    · have : r j * c1 < 0 := Int.mul_neg_of_pos_of_neg hrj (by omega)
      have : 0 ≤ β * b1 j := Int.mul_nonneg (by omega) hb1j0
      omega
  have hc1β : c1 < β := by
    have : r j * c1 < r j * β := by
      rw [hrjc1]
      have := Int.mul_lt_mul_of_pos_left hb1jl (show 0 < β by omega)
      grind
    exact Int.lt_of_mul_lt_mul_left this (by omega)
  have hsa : sum5 a = a 4 * sum5 y + la * C := by
    have e0 := hla 0
    have e1 := hla 1
    have e2 := hla 2
    have e3 := hla 3
    rw [← hrs]; dsimp [sum5]; rw [hy4, hr4]; grind
  have hss : sum5 s = β * sum5 y - η * C := by
    rw [← hrs]; dsimp [sum5]; rw [hse 0, hse 1, hse 2, hse 3, hse 4]; grind
  have hsb1 : sum5 b1 = sum5 y - k1 * C := by
    rw [← hrs]; dsimp [sum5]; rw [hb1e 0, hb1e 1, hb1e 2, hb1e 3, hb1e 4]; grind
  have hE : β * sum5 a = a 4 * sum5 s + ca * C := by rw [hsa, hss]; grind
  have hb1E : β * sum5 b1 = sum5 s + c1 * C := by rw [hsb1, hss]; grind
  have hrec : ∀ ℓ q : Int, 1 ≤ ℓ → ℓ < a 4 → 0 ≤ β * q + ℓ * η → β * q + ℓ * η ≤ ca → False := by
    intro ℓ q h1 h2 h3 h4
    have e : r j * (β * q + ℓ * η) = β * (ℓ * y j + q * r j) := by grind
    apply hrecA ℓ q h1 h2
    · have : 0 ≤ r j * (β * q + ℓ * η) := Int.mul_nonneg (by omega) h3
      by_cases hneg : 0 ≤ ℓ * y j + q * r j
      · exact hneg
      · have := Int.mul_neg_of_pos_of_neg (show 0 < β by omega) (show ℓ * y j + q * r j < 0 by omega)
        omega
    · have : r j * (β * q + ℓ * η) ≤ r j * ca := Int.mul_le_mul_of_nonneg_left h4 (by omega)
      exact Int.le_of_mul_le_mul_left (show β * (ℓ * y j + q * r j) ≤ β * a j by omega) (by omega)
  -- Step 10: `t < β` and the pigeonhole bound `ca + t ≤ β`.
  have htβ : a 4 < β := by
    by_cases hlt : a 4 < β
    · exact hlt
    · exfalso
      rcases Classical.em (a 4 = β) with heq | hne
      · have e : ca = β * (la + η) := by
          show β * la + a 4 * η = β * (la + η); rw [heq]; grind
        by_cases hk : 1 ≤ la + η
        · have := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ β by omega); omega
        · have := Int.mul_le_mul_of_nonneg_left (show la + η ≤ 0 by omega) (show 0 ≤ β by omega)
          omega
      · exact hrec β (-η) (by omega) (by omega) (by rw [Int.mul_neg]; grind)
          (by rw [Int.mul_neg]; have : β * η = β * η := rfl; omega)
  have htri : ca + a 4 ≤ β := by
    let f : Int → Int := fun ℓ => (ℓ * η) % β
    have hrange : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ ((a 4).toNat : Int) → ca ≤ f ℓ ∧ f ℓ < ca + (β - ca) := by
      intro ℓ hl1 hln
      have hlt' : f ℓ < β := Int.emod_lt_of_pos _ (by omega)
      refine ⟨?_, by omega⟩
      rcases Classical.em (ℓ = a 4) with heq | hne
      · have e : ℓ * η = ca + β * (-la) := by rw [heq]; show a 4 * η = β * la + a 4 * η + β * (-la); grind
        show ca ≤ (ℓ * η) % β
        rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hcaβ]
        omega
      · by_cases hge : ca ≤ f ℓ
        · exact hge
        · exfalso
          have hdef : (ℓ * η) % β = ℓ * η - β * (ℓ * η / β) := Int.emod_def _ _
          have hnn : 0 ≤ (ℓ * η) % β := Int.emod_nonneg _ (by omega)
          have hfl : f ℓ = (ℓ * η) % β := rfl
          exact hrec ℓ (-(ℓ * η / β)) hl1 (by omega) (by rw [Int.mul_neg]; omega)
            (by rw [Int.mul_neg]; show -(β * (ℓ * η / β)) + ℓ * η ≤ ca; omega)
    have hinj : ∀ i k, 1 ≤ i → i ≤ ((a 4).toNat : Int) → 1 ≤ k → k ≤ ((a 4).toNat : Int) →
        f i = f k → i = k := by
      intro i k hi1 hin hk1 hkn hf
      have hdi : (i * η) % β = i * η - β * (i * η / β) := Int.emod_def _ _
      have hdk : (k * η) % β = k * η - β * (k * η / β) := Int.emod_def _ _
      have hf' : (i * η) % β = (k * η) % β := hf
      have key : ∀ i k : Int, 1 ≤ i → i < k → k < β →
          i * η - β * (i * η / β) = k * η - β * (k * η / β) → False := by
        intro i k hi hik hkβ heq
        generalize k * η / β = A at heq
        generalize i * η / β = B at heq
        have hM : (k - i) * η = β * (A - B) := by
          have e1 : (k - i) * η = k * η - i * η := Int.sub_mul _ _ _
          have e2 : β * (A - B) = β * A - β * B := Int.mul_sub _ _ _
          omega
        have hd : β * ((k - i) * y j) = β * (r j * (A - B)) := by
          have e3 : β * ((k - i) * y j) = (k - i) * (β * y j) := by grind
          rw [e3, hη]
          have e4 : (k - i) * (r j * η) = r j * ((k - i) * η) := by grind
          rw [e4, hM]; grind
        exact hβdiv (k - i) (by omega) (by omega) _ (Int.eq_of_mul_eq_mul_left (by omega) hd)
      rcases Int.lt_trichotomy i k with h | h | h
      · exact absurd (by omega) (key i k hi1 h (by omega))
      · exact h
      · exact absurd (by omega) (key k i hk1 h (by omega))
    have hpig := pigeon_int (a 4).toNat f ca (β - ca) (by omega) hrange hinj
    omega
  -- Step 11: the abstract level lemma forces `t = 1`, contradicting (H5).
  have hlev := level_one_of_gap (β := β) (κ := η) (t := a 4) (qa := la) (ca := ca) (C := C)
    (σS := sum5 s) (σa := sum5 a) (c1 := c1) (k1 := k1) (σ1 := sum5 b1)
    (by omega) ht1 rfl htri hE hσa hSle hSge (by show η = β * k1 + (η - β * k1); omega)
    hc10 hc1β hb1E hσ1 hrec
  have hsa1 : sum5 a = C - 1 := by have := H6 a ha hza hmin; omega
  let x : Fin 5 → Int := fun i => 1 * r i + (-1) * a i
  have hzx : ZeroSum5_3D v x := zs_lin 1 (-1) hzr hza
  apply H5 x hzx
  · show 1 * r 4 + (-1) * a 4 = -1; rw [hr4, hlev]; omega
  · show sum5 (fun i => 1 * r i + (-1) * a i) = 1
    dsimp [sum5] at hrs hsa1 ⊢; omega

/-! ## Part 4: Chiral instances of the side conditions -/

theorem chiralD_pos {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3) :
    0 < chiralDX m1 m2 m3 ∧ 0 < chiralDY m1 m2 m3 ∧ 0 < chiralDZ m1 m2 m3 ∧
    0 < chiralDC m1 m2 m3 ∧
    chiralDC m1 m2 m3 + chiralDX m1 m2 m3 + chiralDY m1 m2 m3 + chiralDZ m1 m2 m3 =
      Ceiling3D m1 m2 m3 := by
  have p23 : 4 ≤ m2 * m3 := by
    have := Int.mul_le_mul_of_nonneg_left hm3 (show 0 ≤ m2 by omega); omega
  have p31 : 4 ≤ m3 * m1 := by
    have := Int.mul_le_mul_of_nonneg_left hm1 (show 0 ≤ m3 by omega); omega
  have p12 : 4 ≤ m1 * m2 := by
    have := Int.mul_le_mul_of_nonneg_left hm2 (show 0 ≤ m1 by omega); omega
  have hA : 0 < 4 * m2 * m3 - 2 * m3 + 1 := by
    have e : 4 * m2 * m3 - 2 * m3 + 1 = (2 * m3) * (2 * m2 - 1) + 1 := by grind
    have := Int.mul_pos (show 0 < (2 * m3) by omega) (show 0 < (2 * m2 - 1) by omega)
    omega
  have hB : 0 < 4 * m3 * m1 - 2 * m1 + 1 := by
    have e : 4 * m3 * m1 - 2 * m1 + 1 = (2 * m1) * (2 * m3 - 1) + 1 := by grind
    have := Int.mul_pos (show 0 < (2 * m1) by omega) (show 0 < (2 * m3 - 1) by omega)
    omega
  have hC : 0 < 4 * m1 * m2 - 2 * m2 + 1 := by
    have e : 4 * m1 * m2 - 2 * m2 + 1 = (2 * m2) * (2 * m1 - 1) + 1 := by grind
    have := Int.mul_pos (show 0 < (2 * m2) by omega) (show 0 < (2 * m1 - 1) by omega)
    omega
  have hP : 0 < (2 * m1 - 1) * (2 * m2 - 1) := Int.mul_pos (by omega) (by omega)
  have hP3 : 2 ≤ (2 * m1 - 1) * (2 * m2 - 1) * (2 * m3 - 1) := by
    have h1 : 1 ≤ (2 * m1 - 1) * (2 * m2 - 1) := by omega
    have := Int.mul_le_mul h1 (show 3 ≤ 2 * m3 - 1 by omega) (by omega) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [chiralDX]; exact Int.mul_pos (by omega) hA
  · dsimp [chiralDY]; exact Int.mul_pos (by omega) hB
  · dsimp [chiralDZ]; exact Int.mul_pos (by omega) hC
  · have e : 2 * chiralDC m1 m2 m3 = (2 * m1 - 1) * (2 * m2 - 1) * (2 * m3 - 1) - 1 := by
      dsimp [chiralDC]; grind
    omega
  · dsimp [chiralDC, chiralDX, chiralDY, chiralDZ, Ceiling3D]; grind

/-- (H5) for a positive chiral tetrahedron: an in-box vector is never `∑ eᵢ vᵢ` with `∑ eᵢ = 2`. -/
theorem plus_H5 {m1 m2 m3 sx sy sz : Int} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hsz : sz = 1 ∨ sz = -1)
    {v : Fin 5 → Int × Int × Int}
    (h0 : v 0 = (-sx * m1, sy * m2, -sz * m3)) (h1 : v 1 = (sx * (m1 - 1), sy * m2, sz * m3))
    (h2 : v 2 = (sx * m1, -sy * (m2 - 1), -sz * m3)) (h3 : v 3 = (-sx * m1, -sy * m2, sz * (m3 - 1)))
    (hb4 : InBox3 m1 m2 m3 (v 4).1 (v 4).2.1 (v 4).2.2) :
    ∀ x : Fin 5 → Int, ZeroSum5_3D v x → x 4 = -1 → sum5 x = 1 → False := by
  intro x hx hx4 hs
  obtain ⟨e1, e2, e3⟩ := hx
  dsimp [sum5] at e1 e2 e3 hs
  simp only [h0, h1, h2, h3, hx4] at e1 e2 e3
  have hx0 : x 0 = 2 - x 1 - x 2 - x 3 := by omega
  rw [hx0] at e1 e2 e3
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb4
  have i1 : sx * (v 4).1 = 2 * (m1 * (x 1 + x 2 - 1)) - x 1 := by
    rcases hsx with rfl | rfl <;> grind
  have i2 : sy * (v 4).2.1 = -(2 * (m2 * (x 2 + x 3 - 1)) - x 2) := by
    rcases hsy with rfl | rfl <;> grind
  have i3 : sz * (v 4).2.2 = 2 * (m3 * (x 3 + x 1 - 1)) - x 3 := by
    rcases hsz with rfl | rfl <;> grind
  apply dio3 (α := x 1) (β := x 2) (γ := x 3) hm1 hm2 hm3
  · rcases hsx with rfl | rfl <;> omega
  · rcases hsx with rfl | rfl <;> omega
  · rcases hsy with rfl | rfl <;> omega
  · rcases hsy with rfl | rfl <;> omega
  · rcases hsz with rfl | rfl <;> omega
  · rcases hsz with rfl | rfl <;> omega

/-- (H5) for a negative chiral tetrahedron. -/
theorem minus_H5 {m1 m2 m3 sx sy sz : Int} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hsz : sz = 1 ∨ sz = -1)
    {v : Fin 5 → Int × Int × Int}
    (h0 : v 0 = (-sx * m1, sy * m2, -sz * m3)) (h1 : v 1 = (sx * (m1 - 1), -sy * m2, -sz * m3))
    (h2 : v 2 = (-sx * m1, -sy * (m2 - 1), sz * m3)) (h3 : v 3 = (sx * m1, sy * m2, sz * (m3 - 1)))
    (hb4 : InBox3 m1 m2 m3 (v 4).1 (v 4).2.1 (v 4).2.2) :
    ∀ x : Fin 5 → Int, ZeroSum5_3D v x → x 4 = -1 → sum5 x = 1 → False := by
  intro x hx hx4 hs
  obtain ⟨e1, e2, e3⟩ := hx
  dsimp [sum5] at e1 e2 e3 hs
  simp only [h0, h1, h2, h3, hx4] at e1 e2 e3
  have hx0 : x 0 = 2 - x 1 - x 2 - x 3 := by omega
  rw [hx0] at e1 e2 e3
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb4
  have i1 : sx * (v 4).1 = 2 * (m1 * (x 1 + x 3 - 1)) - x 1 := by
    rcases hsx with rfl | rfl <;> grind
  have i2 : sy * (v 4).2.1 = -(2 * (m2 * (x 2 + x 1 - 1)) - x 2) := by
    rcases hsy with rfl | rfl <;> grind
  have i3 : sz * (v 4).2.2 = 2 * (m3 * (x 3 + x 2 - 1)) - x 3 := by
    rcases hsz with rfl | rfl <;> grind
  apply dio3 (m2 := m3) (m3 := m2) (α := x 1) (β := x 3) (γ := x 2) hm1 hm3 hm2
  · rcases hsx with rfl | rfl <;> omega
  · rcases hsx with rfl | rfl <;> omega
  · rcases hsz with rfl | rfl <;> omega
  · rcases hsz with rfl | rfl <;> omega
  · rcases hsy with rfl | rfl <;> omega
  · rcases hsy with rfl | rfl <;> omega

/-- (H4): with `v₀,…,v₃` a chiral ceiling tuple and `v₄` outside it, every minimal zero-sum that
    misses one of `v₀,…,v₃` has length at most `C - 2`. -/
theorem chiral_H4 {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {vC vX vY vZ : Int × Int × Int}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j) (hnz : ∀ i, v i ≠ (0, 0, 0))
    (ht : ChiralCeilTuple m1 m2 m3 vC vX vY vZ)
    (h0 : v 0 = vC) (h1 : v 1 = vX) (h2 : v 2 = vY) (h3 : v 3 = vZ) :
    ∀ b : Fin 5 → Int, (∀ i, 0 ≤ b i) → 0 < sum5 b → ZeroSum5_3D v b → Minimal5_3D v b →
      (b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0 ∨ b 3 = 0) → sum5 b ≤ Ceiling3D m1 m2 m3 - 2 := by
  intro b hbnn hbpos hzb hminb hzero
  have hm2' : 2 ≤ m2 := by omega
  have hm3' : 2 ≤ m3 := by omega
  have main : ∀ p : Fin 5, p ≠ 4 → b p = 0 → ∀ u1 u2 : Fin 5, u1 ≠ p → u2 ≠ p → u1 ≠ u2 →
      u1 ≠ 4 → u2 ≠ 4 → sum5 b ≤ Ceiling3D m1 m2 m3 - 2 := by
    intro p hp4 hbp u1 u2 hu1 hu2 hu12 hu14 hu24
    obtain ⟨hle, hlock, hgap⟩ := sub_minimal_5_3d_gap hm1 hm2 hm3 hb hinj hnz hbnn hbpos hzb hminb hbp
    by_cases hc : sum5 b ≤ Ceiling3D m1 m2 m3 - 2
    · exact hc
    · exfalso
      obtain ⟨wC, wX, wY, wZ, ht', hmem⟩ := hlock (hgap (by omega))
      have memT : ∀ u : Fin 5, u ≠ 4 → v u = vC ∨ v u = vX ∨ v u = vY ∨ v u = vZ := by
        intro u hu
        rcases fin5_elim u with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3))
        · exact absurd rfl hu
      obtain ⟨eC, eX, eY, eZ⟩ := two_chiral_sharing_two_eq hm1 hm2' hm3' (hinj u1 u2 hu12) ht ht'
        (memT u1 hu14) (hmem u1 hu1) (memT u2 hu24) (hmem u2 hu2)
      have h4 := hmem 4 (Ne.symm hp4)
      rw [← eC, ← eX, ← eY, ← eZ, ← h0, ← h1, ← h2, ← h3] at h4
      rcases h4 with h | h | h | h
      · exact hinj 4 0 (by decide) h
      · exact hinj 4 1 (by decide) h
      · exact hinj 4 2 (by decide) h
      · exact hinj 4 3 (by decide) h
  rcases hzero with h | h | h | h
  · exact main 0 (by decide) h 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact main 1 (by decide) h 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact main 2 (by decide) h 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact main 3 (by decide) h 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Part 5: Normalised gap theorem and the decomposition step -/

theorem sign3_cases {sx sy sz : Int} (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1)
    (hsz : sz = 1 ∨ sz = -1) : -(sx * sy * sz) = 1 ∨ -(sx * sy * sz) = -1 := by
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl <;> decide

/-- Normalised form: `v₀,…,v₃` is a chiral ceiling tuple in canonical order, `r` its circuit. -/
theorem normalized_gap {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {a r ur : Fin 5 → Int} {vC vX vY vZ : Int × Int × Int}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j) (hnz : ∀ i, v i ≠ (0, 0, 0))
    (ha : ∀ i, 0 < a i) (hza : ZeroSum5_3D v a) (hmin : Minimal5_3D v a)
    (hr4 : r 4 = 0) (hzr : ZeroSum5_3D v r) (hrs : sum5 r = Ceiling3D m1 m2 m3)
    (hbez : sum5 (fun i => ur i * r i) = 1)
    (ht : ChiralCeilTuple m1 m2 m3 vC vX vY vZ)
    (h0 : v 0 = vC) (h1 : v 1 = vX) (h2 : v 2 = vY) (h3 : v 3 = vZ) :
    sum5 a ≤ Ceiling3D m1 m2 m3 - 2 := by
  have H4 := chiral_H4 hm1 hm2 hm3 hb hinj hnz ht h0 h1 h2 h3
  rcases ht with ⟨sx, sy, sz, hsx, hsy, hsz, eC, eX, eY, eZ⟩ |
                 ⟨sx, sy, sz, hsx, hsy, hsz, eC, eX, eY, eZ⟩
  · have hd := det3_chiralPlus_values (m1 := m1) (m2 := m2) (m3 := m3) hsx hsy hsz
    obtain ⟨d0, d1, d2, d3⟩ := hd
    obtain ⟨pX, pY, pZ, pC, hsum⟩ := chiralD_pos (m1 := m1) (m2 := m2) (m3 := m3)
      (by omega) (by omega) (by omega)
    have hε := sign3_cases hsx hsy hsz
    have hc0 : det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDC m1 m2 m3 := by
      rw [h1, h2, h3, eX, eY, eZ]; exact d0
    have hc1 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDX m1 m2 m3 := by
      rw [h0, h2, h3, eC, eY, eZ]; rw [d1]; exact (Int.neg_mul _ _).symm
    have hc2 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDY m1 m2 m3 := by
      rw [h0, h1, h3, eC, eX, eZ]; exact d2
    have hc3 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 = -(sx * sy * sz) * chiralDZ m1 m2 m3 := by
      rw [h0, h1, h2, eC, eX, eY]; rw [d3]; exact (Int.neg_mul _ _).symm
    have hdet012 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0 := by
      intro h; rw [h] at hc3
      rcases hε with e | e <;> rw [e] at hc3 <;> omega
    have H6 : ∀ b : Fin 5 → Int, (∀ i, 0 < b i) → ZeroSum5_3D v b → Minimal5_3D v b →
        sum5 b ≤ Ceiling3D m1 m2 m3 - 1 :=
      fun b hbp hzb hmb => rank3_min5_det012_lt_ceiling hm1 hm2 hm3 hb hinj hbp hzb hmb hdet012
    have H5 := plus_H5 (by omega) (by omega) (by omega) hsx hsy hsz (h0.trans eC) (h1.trans eX)
      (h2.trans eY) (h3.trans eZ) (hb 4)
    exact core_level hε hc0 hc1 hc2 hc3 pC pX pY pZ (by omega) hr4 hzr hrs hbez ha hza hmin
      H4 H5 H6
  · have hd := det3_chiralMinus_values (m1 := m1) (m2 := m2) (m3 := m3) hsx hsy hsz
    obtain ⟨d0, d1, d2, d3⟩ := hd
    obtain ⟨pX, pY, pZ, pC, hsum⟩ := chiralD_pos (m1 := m1) (m2 := m3) (m3 := m2)
      (by omega) (by omega) (by omega)
    have hceil : Ceiling3D m1 m3 m2 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; grind
    have hε := sign3_cases hsx hsy hsz
    have hc0 : det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDC m1 m3 m2 := by
      rw [h1, h2, h3, eX, eY, eZ]; exact d0
    have hc1 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDX m1 m3 m2 := by
      rw [h0, h2, h3, eC, eY, eZ]; rw [d1]; exact (Int.neg_mul _ _).symm
    have hc2 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = -(sx * sy * sz) * chiralDZ m1 m3 m2 := by
      rw [h0, h1, h3, eC, eX, eZ]; exact d2
    have hc3 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 = -(sx * sy * sz) * chiralDY m1 m3 m2 := by
      rw [h0, h1, h2, eC, eX, eY]; rw [d3]; exact (Int.neg_mul _ _).symm
    have hdet012 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0 := by
      intro h; rw [h] at hc3
      rcases hε with e | e <;> rw [e] at hc3 <;> omega
    have H6 : ∀ b : Fin 5 → Int, (∀ i, 0 < b i) → ZeroSum5_3D v b → Minimal5_3D v b →
        sum5 b ≤ Ceiling3D m1 m2 m3 - 1 :=
      fun b hbp hzb hmb => rank3_min5_det012_lt_ceiling hm1 hm2 hm3 hb hinj hbp hzb hmb hdet012
    have H5 := minus_H5 (by omega) (by omega) (by omega) hsx hsy hsz (h0.trans eC) (h1.trans eX)
      (h2.trans eY) (h3.trans eZ) (hb 4)
    exact core_level hε hc0 hc1 hc2 hc3 pC pX pZ pY (by omega) hr4 hzr hrs hbez ha hza hmin
      H4 H5 H6

/-- Two-ray decomposition of a full-support rank-3 five-term atom (with `det(v₀,v₁,v₂) ≠ 0`):
    `d·a = u·r + v·s` with `u + v ≤ d`, where `r, s` are minimal zero-sums of support at most four
    (vanishing at distinct indices `p ≠ q`) carrying Bézout coefficients. -/
theorem rank3_min5_det012_decomp
    {v : Fin 5 → Int × Int × Int} {a : Fin 5 → Int}
    (ha : ∀ i, 0 < a i)
    (hz : ZeroSum5_3D v a)
    (hmin : Minimal5_3D v a)
    (hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0) :
    (∀ i, v i ≠ (0, 0, 0)) ∧
    ∃ (p q : Fin 5) (r s ur us : Fin 5 → Int) (d u vv : Int),
      p ≠ q ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ r p = 0 ∧ s q = 0 ∧
      ZeroSum5_3D v r ∧ ZeroSum5_3D v s ∧ Minimal5_3D v r ∧ Minimal5_3D v s ∧
      sum5 (fun i => ur i * r i) = 1 ∧ sum5 (fun i => us i * s i) = 1 ∧
      0 < d ∧ 0 < u ∧ 0 < vv ∧ u + vv ≤ d ∧ (∀ i, d * a i = u * r i + vv * s i) := by
  have hnz : ∀ i, v i ≠ (0, 0, 0) := by
    intro i h0
    let b : Fin 5 → Int := fun t => if t = i then 1 else 0
    have hb_bnd : ∀ t, 0 ≤ b t ∧ b t ≤ a t := fun t => by
      dsimp [b]; by_cases ht : t = i
      · subst ht; have := ha t; simp; omega
      · have := ha t; simp [ht]; omega
    have hb_pos : 0 < sum5 b := by dsimp [b]; rw [sum5_ite1]; omega
    have hb_z : ZeroSum5_3D v b := by
      have ex : (v i).1 = 0 := by rw [h0]
      have ey : (v i).2.1 = 0 := by rw [h0]
      have ez : (v i).2.2 = 0 := by rw [h0]
      refine ⟨?_, ?_, ?_⟩
      · rw [sum5_eq_single (f := fun t => b t * (v t).1) (i := i) (fun t ht => by dsimp [b]; simp [ht]),
            show b i = 1 by dsimp [b]; simp, ex]; omega
      · rw [sum5_eq_single (f := fun t => b t * (v t).2.1) (i := i) (fun t ht => by dsimp [b]; simp [ht]),
            show b i = 1 by dsimp [b]; simp, ey]; omega
      · rw [sum5_eq_single (f := fun t => b t * (v t).2.2) (i := i) (fun t ht => by dsimp [b]; simp [ht]),
            show b i = 1 by dsimp [b]; simp, ez]; omega
    have heq := hmin b hb_bnd hb_pos hb_z
    -- Pick any j ≠ i: b j = 0 = a j contradicts ha j!
    by_cases hi0 : i = 0
    · have := heq 1; dsimp [b] at this; subst hi0; simp at this; have := ha 1; omega
    · have := heq 0; dsimp [b] at this; simp [Ne.symm hi0] at this; have := ha 0; omega
  -- Explicit second kernel vector w supported on {0, 1, 2, 3} with w 3 = -det3 ≠ 0, w 4 = 0!
  let w : Fin 5 → Int
    | ⟨0, _⟩ => det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨1, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨2, _⟩ => det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨3, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2
    | ⟨4, _⟩ => 0
  have hw4 : w 4 = 0 := rfl
  have hw3 : w 3 ≠ 0 := by dsimp [w]; omega
  have hzw : ZeroSum5_3D v w := by
    obtain ⟨cx, cy, cz⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2
                                     (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    refine ⟨?_, ?_, ?_⟩
    · dsimp [sum5, w]; omega
    · dsimp [sum5, w]; omega
    · dsimp [sum5, w]; omega
  have hne_ratio : ∃ i j : Fin 5, w i * a j ≠ w j * a i := by
    refine ⟨3, 4, ?_⟩
    rw [hw4, Int.zero_mul]
    intro h0
    rcases Int.mul_eq_zero.1 h0 with h | h
    · exact hw3 h
    · have := ha 4; omega
  obtain ⟨p, q, hpq, hlt_pq, hp_min, hq_max⟩ := min_max_ratio5_fin ha hne_ratio
  let y : Fin 5 → Int := fun i => a p * w i - w p * a i
  let z : Fin 5 → Int := fun i => w q * a i - a q * w i
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by dsimp [y]; have := hp_min i; grind
  have hz_nn : ∀ i, 0 ≤ z i := fun i => by dsimp [z]; have := hq_max i; grind
  have hyp : y p = 0 := by dsimp [y]; grind
  have hzq : z q = 0 := by dsimp [z]; grind
  have hyq : 0 < y q := by dsimp [y]; grind
  have hzp : 0 < z p := by dsimp [z]; grind
  have hy_pos : 0 < sum5 y := by
    have h0 := hy_nn 0; have h1 := hy_nn 1; have h2 := hy_nn 2; have h3 := hy_nn 3; have h4 := hy_nn 4
    dsimp [sum5]
    rcases fin5_elim q with rfl | rfl | rfl | rfl | rfl <;> omega
  have hz_pos : 0 < sum5 z := by
    have h0 := hz_nn 0; have h1 := hz_nn 1; have h2 := hz_nn 2; have h3 := hz_nn 3; have h4 := hz_nn 4
    dsimp [sum5]
    rcases fin5_elim p with rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨g1, r, u1, hg1, hr_nn, hy_eq, hbez_r⟩ := int_prim5 hy_nn hy_pos
  obtain ⟨g2, s, u2, hg2, hs_nn, hz_eq, hbez_s⟩ := int_prim5 hz_nn hz_pos
  have hrp : r p = 0 := by
    have := hy_eq p; rw [hyp] at this
    rcases Int.mul_eq_zero.1 this.symm with h | h <;> omega
  have hsq : s q = 0 := by
    have := hz_eq q; rw [hzq] at this
    rcases Int.mul_eq_zero.1 this.symm with h | h <;> omega
  have hrq : 0 < r q := Int.pos_of_mul_pos_right (show 0 < g1 * r q by rw [← hy_eq q]; exact hyq) hg1
  have hsp : 0 < s p := Int.pos_of_mul_pos_right (show 0 < g2 * s p by rw [← hz_eq p]; exact hzp) hg2
  have hzr : ZeroSum5_3D v r := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : g1 * sum5 (fun i => r i * (v i).1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g1 * (r i * (v i).1)) =
                   a p * sum5 (fun i => w i * (v i).1) - w p * sum5 (fun i => a i * (v i).1) := by
          dsimp [sum5]
          have e0 := hy_eq 0; have e1 := hy_eq 1; have e2 := hy_eq 2; have e3 := hy_eq 3; have e4 := hy_eq 4
          dsimp [y] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hzw.1, hz.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g1 * sum5 (fun i => r i * (v i).2.1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g1 * (r i * (v i).2.1)) =
                   a p * sum5 (fun i => w i * (v i).2.1) - w p * sum5 (fun i => a i * (v i).2.1) := by
          dsimp [sum5]
          have e0 := hy_eq 0; have e1 := hy_eq 1; have e2 := hy_eq 2; have e3 := hy_eq 3; have e4 := hy_eq 4
          dsimp [y] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hzw.2.1, hz.2.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g1 * sum5 (fun i => r i * (v i).2.2) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g1 * (r i * (v i).2.2)) =
                   a p * sum5 (fun i => w i * (v i).2.2) - w p * sum5 (fun i => a i * (v i).2.2) := by
          dsimp [sum5]
          have e0 := hy_eq 0; have e1 := hy_eq 1; have e2 := hy_eq 2; have e3 := hy_eq 3; have e4 := hy_eq 4
          dsimp [y] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hzw.2.2, hz.2.2]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
  have hzs : ZeroSum5_3D v s := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : g2 * sum5 (fun i => s i * (v i).1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g2 * (s i * (v i).1)) =
                   w q * sum5 (fun i => a i * (v i).1) - a q * sum5 (fun i => w i * (v i).1) := by
          dsimp [sum5]
          have e0 := hz_eq 0; have e1 := hz_eq 1; have e2 := hz_eq 2; have e3 := hz_eq 3; have e4 := hz_eq 4
          dsimp [z] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hz.1, hzw.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g2 * sum5 (fun i => s i * (v i).2.1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g2 * (s i * (v i).2.1)) =
                   w q * sum5 (fun i => a i * (v i).2.1) - a q * sum5 (fun i => w i * (v i).2.1) := by
          dsimp [sum5]
          have e0 := hz_eq 0; have e1 := hz_eq 1; have e2 := hz_eq 2; have e3 := hz_eq 3; have e4 := hz_eq 4
          dsimp [z] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hz.2.1, hzw.2.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g2 * sum5 (fun i => s i * (v i).2.2) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g2 * (s i * (v i).2.2)) =
                   w q * sum5 (fun i => a i * (v i).2.2) - a q * sum5 (fun i => w i * (v i).2.2) := by
          dsimp [sum5]
          have e0 := hz_eq 0; have e1 := hz_eq 1; have e2 := hz_eq 2; have e3 := hz_eq 3; have e4 := hz_eq 4
          dsimp [z] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hz.2.2, hzw.2.2]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
  -- Minimality of r and s via ker5_span_det012!
  have hmin_r : Minimal5_3D v r := by
    intro b hb_bnd hb_pos hzb
    have hbp : b p = 0 := by have := hb_bnd p; omega
    have hspan := ker5_span_det012 hdet hz hzw hzb hw4
    have hspan_p := hspan p; rw [hbp, Int.mul_zero] at hspan_p
    let M := (a 4 * w 3) * a p
    let B := (a 4 * b 3 - b 4 * a 3) * g1
    have hMne : M ≠ 0 := by
      dsimp [M]; intro h0
      rcases Int.mul_eq_zero.1 h0 with h1 | h1
      · rcases Int.mul_eq_zero.1 h1 with h2 | h2
        · have := ha 4; omega
        · exact hw3 h2
      · have := ha p; omega
    have hprop : ∀ i, M * b i = B * r i := fun i =>
      alg5_prop_zero (hspan i) hspan_p (hy_eq i)
    let t := sum5 (fun i => u1 i * b i)
    have hMt : M * t = B :=
      alg5_bez_step (hprop 0) (hprop 1) (hprop 2) (hprop 3) (hprop 4) hbez_r
    have hbt : ∀ i, b i = t * r i := fun i => by
      have h0 := alg_mul_eq_of_Mt (hprop i) hMt
      rcases Int.mul_eq_zero.1 h0 with h | h
      · exact False.elim (hMne h)
      · omega
    have hbq_eq : b q = t * r q := hbt q
    have hsum_eq : sum5 b = t * sum5 r := by
      rw [sum5_congr hbt, sum5_mul]
    have hsum_r_pos : 0 < sum5 r := Int.pos_of_mul_pos_right (show 0 < g1 * sum5 r by
      rw [← sum5_mul, sum5_congr (fun i => (hy_eq i).symm)]; exact hy_pos) hg1
    have ht_pos : 0 < t := Int.pos_of_mul_pos_left (show 0 < t * sum5 r by omega) hsum_r_pos
    have ht_le : t ≤ 1 := by
      by_cases h2 : 2 ≤ t
      · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ r q by omega)
        have := (hb_bnd q).2; omega
      · omega
    have ht1 : t = 1 := by omega
    intro i; rw [hbt i, ht1, Int.one_mul]
  have hmin_s : Minimal5_3D v s := by
    intro b hb_bnd hb_pos hzb
    have hbq : b q = 0 := by have := hb_bnd q; omega
    have hspan := ker5_span_det012 hdet hz hzw hzb hw4
    have hspan_q := hspan q; rw [hbq, Int.mul_zero] at hspan_q
    let M := (a 4 * w 3) * a q
    let B := -(a 4 * b 3 - b 4 * a 3) * g2
    have hMne : M ≠ 0 := by
      dsimp [M]; intro h0
      rcases Int.mul_eq_zero.1 h0 with h1 | h1
      · rcases Int.mul_eq_zero.1 h1 with h2 | h2
        · have := ha 4; omega
        · exact hw3 h2
      · have := ha q; omega
    have hprop : ∀ i, M * b i = B * s i := fun i => by
      have h3 : a q * w i - w q * a i = -(g2 * s i) := by have := hz_eq i; dsimp [z] at this; omega
      have h1 := hspan i
      dsimp [M, B]; clear hmin hmin_r; grind
    let t := sum5 (fun i => u2 i * b i)
    have hMt : M * t = B :=
      alg5_bez_step (hprop 0) (hprop 1) (hprop 2) (hprop 3) (hprop 4) hbez_s
    have hbt : ∀ i, b i = t * s i := fun i => by
      have h0 := alg_mul_eq_of_Mt (hprop i) hMt
      rcases Int.mul_eq_zero.1 h0 with h | h
      · exact False.elim (hMne h)
      · omega
    have hsum_eq : sum5 b = t * sum5 s := by
      rw [sum5_congr hbt, sum5_mul]
    have hsum_s_pos : 0 < sum5 s := Int.pos_of_mul_pos_right (show 0 < g2 * sum5 s by
      rw [← sum5_mul, sum5_congr (fun i => (hz_eq i).symm)]; exact hz_pos) hg2
    have ht_pos : 0 < t := Int.pos_of_mul_pos_left (show 0 < t * sum5 s by omega) hsum_s_pos
    have ht_le : t ≤ 1 := by
      by_cases h2 : 2 ≤ t
      · have hbp_eq : b p = t * s p := hbt p
        have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ s p by omega)
        have := (hb_bnd p).2; omega
      · omega
    have ht1 : t = 1 := by omega
    intro i; rw [hbt i, ht1, Int.one_mul]
  -- Primitive cone decomposition d * a = u * r + v' * s with u + v' ≤ d via int_cone_pigeonhole!
  let G := w q * a p - w p * a q
  let A1 := a q * g1
  let A2 := a p * g2
  have hG_pos : 0 < G := by dsimp [G]; omega
  have hA1_pos : 0 < A1 := Int.mul_pos (ha q) hg1
  have hA2_pos : 0 < A2 := Int.mul_pos (ha p) hg2
  obtain ⟨gd, d, u, vv, pd, pu, pv, hgd, hd, hu, hvv, hGeq, hA1eq, hA2eq, hbez_duv⟩ :=
    int_prim3 hG_pos hA1_pos hA2_pos
  have hdecomp : ∀ i, d * a i = u * r i + vv * s i := fun i => by
    have hstep := alg_decomp_step hGeq hA1eq hA2eq (hy_eq i) (hz_eq i)
    rcases Int.mul_eq_zero.1 hstep with h | h <;> omega
  have hcop_u : Int.gcd u d = 1 := by
    refine (int_gcd_eq_one_iff u d).2 ?_
    have hstep := alg5_coprime_step hbez_duv hbez_s
      (hdecomp 0) (hdecomp 1) (hdecomp 2) (hdecomp 3) (hdecomp 4)
    exact ⟨pu - pv * sum5 (fun i => u2 i * r i),
           pd + pv * sum5 (fun i => u2 i * a i), by dsimp [sum5]; omega⟩
  have hcop_v : Int.gcd vv d = 1 := by
    refine (int_gcd_eq_one_iff vv d).2 ?_
    have hbez_swap : pd * d + pv * vv + pu * u = 1 := by omega
    have hd_swap : ∀ i, d * a i = vv * s i + u * r i := fun i => by have := hdecomp i; omega
    have hstep := alg5_coprime_step hbez_swap hbez_r
      (hd_swap 0) (hd_swap 1) (hd_swap 2) (hd_swap 3) (hd_swap 4)
    exact ⟨pv - pu * sum5 (fun i => u1 i * s i),
           pd + pu * sum5 (fun i => u1 i * a i), by dsimp [sum5]; omega⟩
  have huv_le_d : u + vv ≤ d := by
    by_cases hgt : d < u + vv
    · exfalso
      have hd2 : 2 ≤ d := by
        by_cases hd1 : d = 1
        · subst hd1
          -- If d = 1, then a = u*r + vv*s with u ≥ 1, vv ≥ 1, so r ≤ a and r p = 0 < a p contradicts Minimal5_3D!
          have hr_le : ∀ i, 0 ≤ r i ∧ r i ≤ a i := fun i => by
            have e := hdecomp i; rw [Int.one_mul] at e
            have h1 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (hr_nn i)
            rw [Int.one_mul] at h1
            have h2 := Int.mul_nonneg (by omega : 0 ≤ vv) (hs_nn i)
            exact ⟨hr_nn i, by omega⟩
          have hsum_r_pos : 0 < sum5 r := Int.pos_of_mul_pos_right (show 0 < g1 * sum5 r by
            rw [← sum5_mul, sum5_congr (fun i => (hy_eq i).symm)]; exact hy_pos) hg1
          have heq := hmin r hr_le hsum_r_pos hzr p
          have := ha p; omega
        · omega
      have h_no_le : u < d ∧ vv < d := by
        constructor
        · by_cases hdu : d ≤ u
          · exfalso
            have hr_le : ∀ i, 0 ≤ r i ∧ r i ≤ a i := fun i => by
              have e := hdecomp i
              have h1 := Int.mul_le_mul_of_nonneg_right hdu (hr_nn i)
              have h2 := Int.mul_nonneg (by omega : 0 ≤ vv) (hs_nn i)
              have hle_mul : d * r i ≤ d * a i := by omega
              have hle : r i ≤ a i := by
                by_cases hlt : a i < r i
                · have := Int.mul_lt_mul_of_pos_left hlt hd; omega
                · omega
              exact ⟨hr_nn i, hle⟩
            have hsum_r_pos : 0 < sum5 r := Int.pos_of_mul_pos_right (show 0 < g1 * sum5 r by
              rw [← sum5_mul, sum5_congr (fun i => (hy_eq i).symm)]; exact hy_pos) hg1
            have heq := hmin r hr_le hsum_r_pos hzr p
            have := ha p; omega
          · omega
        · by_cases hdv : d ≤ vv
          · exfalso
            have hs_le : ∀ i, 0 ≤ s i ∧ s i ≤ a i := fun i => by
              have e := hdecomp i
              have h1 := Int.mul_le_mul_of_nonneg_right hdv (hs_nn i)
              have h2 := Int.mul_nonneg (by omega : 0 ≤ u) (hr_nn i)
              have hle_mul : d * s i ≤ d * a i := by omega
              have hle : s i ≤ a i := by
                by_cases hlt : a i < s i
                · have := Int.mul_lt_mul_of_pos_left hlt hd; omega
                · omega
              exact ⟨hs_nn i, hle⟩
            have hsum_s_pos : 0 < sum5 s := Int.pos_of_mul_pos_right (show 0 < g2 * sum5 s by
              rw [← sum5_mul, sum5_congr (fun i => (hz_eq i).symm)]; exact hz_pos) hg2
            have heq := hmin s hs_le hsum_s_pos hzs q
            have := ha q; omega
          · omega
      obtain ⟨k, qu, qv, u', v', _, _, hu'_pos, hu'_lt, hv'_pos, hv'_lt, hku, hkv⟩ :=
        int_cone_pigeonhole hd2 hu h_no_le.1 hvv h_no_le.2 hcop_u hcop_v hgt
      let b : Fin 5 → Int := fun i => k * a i - qu * r i - qv * s i
      have hdb : ∀ i, d * b i = u' * r i + v' * s i := fun i =>
        alg_cone_b_step (hdecomp i) hku hkv
      have hb_bnd : ∀ i, 0 ≤ b i ∧ b i ≤ a i := fun i => by
        have h1 := hdb i; have h2 := hdecomp i
        have hnn : 0 ≤ d * b i := by
          have p1 := Int.mul_nonneg (by omega : 0 ≤ u') (hr_nn i)
          have p2 := Int.mul_nonneg (by omega : 0 ≤ v') (hs_nn i)
          omega
        have hle_m : d * b i ≤ d * a i := by
          have p1 := Int.mul_le_mul_of_nonneg_right (show u' ≤ u by omega) (hr_nn i)
          have p2 := Int.mul_le_mul_of_nonneg_right (show v' ≤ vv by omega) (hs_nn i)
          omega
        constructor
        · by_cases hneg : b i < 0
          · have := Int.mul_neg_of_pos_of_neg hd hneg; omega
          · omega
        · by_cases hgt' : a i < b i
          · have := Int.mul_lt_mul_of_pos_left hgt' hd; omega
          · omega
      have hbp_pos : 0 < b p := by
        have h1 := hdb p; rw [hrp, Int.mul_zero, Int.zero_add] at h1
        have hpos' := Int.mul_pos hv'_pos hsp
        exact Int.pos_of_mul_pos_right (show 0 < d * b p by omega) hd
      have hbp_lt : b p < a p := by
        have h1 := hdb p; have h2 := hdecomp p
        rw [hrp, Int.mul_zero, Int.zero_add] at h1 h2
        have hlt' := Int.mul_lt_mul_of_pos_right hv'_lt hsp
        by_cases hge : a p ≤ b p
        · have := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ d); omega
        · omega
      have hb_pos : 0 < sum5 b := by
        have b0 := (hb_bnd 0).1; have b1 := (hb_bnd 1).1; have b2 := (hb_bnd 2).1
        have b3 := (hb_bnd 3).1; have b4 := (hb_bnd 4).1
        dsimp [sum5]
        rcases fin5_elim p with rfl | rfl | rfl | rfl | rfl <;> omega
      have hb_z : ZeroSum5_3D v b := by
        have step : ∀ (x : Fin 5 → Int),
            sum5 (fun i => r i * x i) = 0 → sum5 (fun i => s i * x i) = 0 →
            sum5 (fun i => b i * x i) = 0 := fun x hr0 hs0 => by
          have h1 : d * sum5 (fun i => b i * x i) = 0 := by
            rw [← sum5_mul]
            have hc : ∀ i, d * (b i * x i) = u' * (r i * x i) + v' * (s i * x i) := fun i => by
              have ei := hdb i
              have hL : d * (b i * x i) = (d * b i) * x i := (Int.mul_assoc d (b i) (x i)).symm
              rw [hL, ei, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
            rw [sum5_congr hc, sum5_add, sum5_mul, sum5_mul, hr0, hs0]; omega
          rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
        exact ⟨step (fun i => (v i).1) hzr.1 hzs.1,
               step (fun i => (v i).2.1) hzr.2.1 hzs.2.1,
               step (fun i => (v i).2.2) hzr.2.2 hzs.2.2⟩
      have heq := hmin b hb_bnd hb_pos hb_z p
      omega
    · omega
  exact ⟨hnz, p, q, r, s, u1, u2, d, u, vv, hpq, hr_nn, hs_nn, hrp, hsq, hzr, hzs, hmin_r, hmin_s,
    hbez_r, hbez_s, hd, hu, hvv, huv_le_d, hdecomp⟩

/-- Near-ceiling support-5 atoms contain a chiral ceiling circuit on four of their vectors. -/
theorem near_ceiling_chiral {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {a : Fin 5 → Int}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j)
    (ha : ∀ i, 0 < a i) (hz : ZeroSum5_3D v a) (hmin : Minimal5_3D v a)
    (hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0)
    (hL : Ceiling3D m1 m2 m3 - 1 ≤ sum5 a) :
    (∀ i, v i ≠ (0, 0, 0)) ∧
    ∃ (p : Fin 5) (r ur : Fin 5 → Int) (vC vX vY vZ : Int × Int × Int),
      r p = 0 ∧ (∀ i, 0 ≤ r i) ∧ ZeroSum5_3D v r ∧ sum5 r = Ceiling3D m1 m2 m3 ∧
      sum5 (fun i => ur i * r i) = 1 ∧ ChiralCeilTuple m1 m2 m3 vC vX vY vZ ∧
      ∀ i, i ≠ p → v i = vC ∨ v i = vX ∨ v i = vY ∨ v i = vZ := by
  obtain ⟨hnz, p, q, r, s, ur, us, d, u, vv, hpq, hr_nn, hs_nn, hrp, hsq, hzr, hzs, hmin_r, hmin_s,
    hbez_r, hbez_s, hd, hu, hvv, huv, hdec⟩ := rank3_min5_det012_decomp ha hz hmin hdet
  have pos_of_bez : ∀ x y : Fin 5 → Int, (∀ i, 0 ≤ x i) → sum5 (fun i => y i * x i) = 1 →
      0 < sum5 x := by
    intro x y hx hbz
    by_cases h : 0 < sum5 x
    · exact h
    · exfalso
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
      dsimp [sum5] at h hbz
      have e0 : x 0 = 0 := by omega
      have e1 : x 1 = 0 := by omega
      have e2 : x 2 = 0 := by omega
      have e3 : x 3 = 0 := by omega
      have e4 : x 4 = 0 := by omega
      rw [e0, e1, e2, e3, e4] at hbz; simp at hbz
  have hrpos := pos_of_bez r ur hr_nn hbez_r
  have hspos := pos_of_bez s us hs_nn hbez_s
  obtain ⟨_, lr, gr⟩ := sub_minimal_5_3d_gap hm1 hm2 hm3 hb hinj hnz hr_nn hrpos hzr hmin_r hrp
  obtain ⟨_, ls, gs⟩ := sub_minimal_5_3d_gap hm1 hm2 hm3 hb hinj hnz hs_nn hspos hzs hmin_s hsq
  refine ⟨hnz, ?_⟩
  by_cases hR : Ceiling3D m1 m2 m3 - 1 ≤ sum5 r
  · have hRC := gr hR
    obtain ⟨vC, vX, vY, vZ, ht, hmem⟩ := lr hRC
    exact ⟨p, r, ur, vC, vX, vY, vZ, hrp, hr_nn, hzr, hRC, hbez_r, ht, hmem⟩
  by_cases hS : Ceiling3D m1 m2 m3 - 1 ≤ sum5 s
  · have hSC := gs hS
    obtain ⟨vC, vX, vY, vZ, ht, hmem⟩ := ls hSC
    exact ⟨q, s, us, vC, vX, vY, vZ, hsq, hs_nn, hzs, hSC, hbez_s, ht, hmem⟩
  exfalso
  have hsum : d * sum5 a = u * sum5 r + vv * sum5 s := by
    have e0 := hdec 0; have e1 := hdec 1; have e2 := hdec 2; have e3 := hdec 3; have e4 := hdec 4
    dsimp [sum5]; grind
  have hC2 : 2 ≤ Ceiling3D m1 m2 m3 := by have := four_m3_gap hm1 hm2 hm3; omega
  have q1 : u * sum5 r ≤ u * (Ceiling3D m1 m2 m3 - 2) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have q2 : vv * sum5 s ≤ vv * (Ceiling3D m1 m2 m3 - 2) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have q3 : (u + vv) * (Ceiling3D m1 m2 m3 - 2) ≤ d * (Ceiling3D m1 m2 m3 - 2) :=
    Int.mul_le_mul_of_nonneg_right huv (by omega)
  have q4 : d * (Ceiling3D m1 m2 m3 - 1) ≤ d * sum5 a := Int.mul_le_mul_of_nonneg_left hL (by omega)
  have e1 : (u + vv) * (Ceiling3D m1 m2 m3 - 2) =
      u * (Ceiling3D m1 m2 m3 - 2) + vv * (Ceiling3D m1 m2 m3 - 2) := Int.add_mul _ _ _
  have e2 : d * (Ceiling3D m1 m2 m3 - 1) = d * (Ceiling3D m1 m2 m3 - 2) + d := by grind
  omega

/-! ## Part 6: Index normalisation and the unconditional closure theorem -/

/-- Data carried through index swaps. -/
def Bundle5 (m1 m2 m3 C L : Int) (v : Fin 5 → Int × Int × Int) (a r ur : Fin 5 → Int)
    (p : Fin 5) : Prop :=
  (∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2) ∧ (∀ i j, i ≠ j → v i ≠ v j) ∧
  (∀ i, v i ≠ (0, 0, 0)) ∧ (∀ i, 0 < a i) ∧ ZeroSum5_3D v a ∧ Minimal5_3D v a ∧ sum5 a = L ∧
  r p = 0 ∧ (∀ i, 0 ≤ r i) ∧ ZeroSum5_3D v r ∧ sum5 r = C ∧ sum5 (fun i => ur i * r i) = 1

theorem bundle_swap {m1 m2 m3 C L : Int} {v : Fin 5 → Int × Int × Int} {a r ur : Fin 5 → Int}
    {p : Fin 5} (i j : Fin 5) (hB : Bundle5 m1 m2 m3 C L v a r ur p) :
    Bundle5 m1 m2 m3 C L (fun t => v (swap5 i j t)) (fun t => a (swap5 i j t))
      (fun t => r (swap5 i j t)) (fun t => ur (swap5 i j t)) (swap5 i j p) := by
  obtain ⟨hb, hinj, hnz, ha, hz, hmin, hL, hrp, hr, hzr, hrs, hbez⟩ := hB
  refine ⟨fun t => hb _, fun t1 t2 hne => hinj _ _ (fun h => hne (swap5_inj h)), fun t => hnz _,
    fun t => ha _, zeroSum5_swap i j hz, minimal5_swap i j hmin, (sum5_swap i j a).trans hL,
    ?_, fun t => hr _, zeroSum5_swap i j hzr, (sum5_swap i j r).trans hrs,
    (sum5_swap i j (fun t => ur t * r t)).trans hbez⟩
  show r (swap5 i j (swap5 i j p)) = 0
  rw [swap5_invol]; exact hrp

theorem swap_ne4 {k i t : Fin 5} (hk : k ≠ 4) (hi : i ≠ 4) (ht : t ≠ 4) : swap5 k i t ≠ 4 := by
  intro h
  have : swap5 k i (swap5 k i t) = swap5 k i 4 := by rw [h]
  rw [swap5_invol, swap5_other (Ne.symm hk) (Ne.symm hi)] at this
  exact ht this

theorem swap_fix4 {k i : Fin 5} (hk : k ≠ 4) (hi : i ≠ 4) : swap5 k i 4 = 4 :=
  swap5_other (Ne.symm hk) (Ne.symm hi)

/-- One normalisation step: move a vector from index `i` to index `k` (both `≠ 4`). -/
theorem bundle_step {m1 m2 m3 C L : Int} {v : Fin 5 → Int × Int × Int} {a r ur : Fin 5 → Int}
    {vC vX vY vZ : Int × Int × Int} (k i : Fin 5) (hk : k ≠ 4) (hi : i ≠ 4)
    (hB : Bundle5 m1 m2 m3 C L v a r ur 4)
    (hmem : ∀ t, t ≠ 4 → v t = vC ∨ v t = vX ∨ v t = vY ∨ v t = vZ) :
    Bundle5 m1 m2 m3 C L (fun t => v (swap5 k i t)) (fun t => a (swap5 k i t))
      (fun t => r (swap5 k i t)) (fun t => ur (swap5 k i t)) 4 ∧
    (∀ t, t ≠ 4 → v (swap5 k i t) = vC ∨ v (swap5 k i t) = vX ∨ v (swap5 k i t) = vY ∨
      v (swap5 k i t) = vZ) ∧
    v (swap5 k i k) = v i ∧ (∀ t, t ≠ k → t ≠ i → v (swap5 k i t) = v t) := by
  have h := bundle_swap k i hB
  rw [swap_fix4 hk hi] at h
  refine ⟨h, fun t ht => hmem _ (swap_ne4 hk hi ht), by rw [(swap5_self k i).1], ?_⟩
  intro t h1 h2; rw [swap5_other h1 h2]

theorem reindex {m1 m2 m3 C L : Int} {v : Fin 5 → Int × Int × Int} {a r ur : Fin 5 → Int}
    {p : Fin 5} {vC vX vY vZ : Int × Int × Int}
    (hB : Bundle5 m1 m2 m3 C L v a r ur p)
    (hmem : ∀ i, i ≠ p → v i = vC ∨ v i = vX ∨ v i = vY ∨ v i = vZ) :
    ∃ (v' : Fin 5 → Int × Int × Int) (a' r' ur' : Fin 5 → Int),
      Bundle5 m1 m2 m3 C L v' a' r' ur' 4 ∧ v' 0 = vC ∧ v' 1 = vX ∧ v' 2 = vY ∧ v' 3 = vZ := by
  -- Step 0: move the extra vector to index 4.
  have hB0 := bundle_swap p 4 hB
  rw [(swap5_self p 4).1] at hB0
  have hmem0 : ∀ t, t ≠ 4 → v (swap5 p 4 t) = vC ∨ v (swap5 p 4 t) = vX ∨
      v (swap5 p 4 t) = vY ∨ v (swap5 p 4 t) = vZ := by
    intro t ht; apply hmem
    intro h; apply ht
    have : swap5 p 4 (swap5 p 4 t) = swap5 p 4 p := by rw [h]
    rw [swap5_invol, (swap5_self p 4).1] at this; exact this
  generalize hw0 : (fun t => v (swap5 p 4 t)) = w0 at hB0 hmem0
  generalize (fun t => a (swap5 p 4 t)) = a0 at hB0
  generalize (fun t => r (swap5 p 4 t)) = r0 at hB0
  generalize (fun t => ur (swap5 p 4 t)) = u0 at hB0
  have hmem0' : ∀ t, t ≠ 4 → w0 t = vC ∨ w0 t = vX ∨ w0 t = vY ∨ w0 t = vZ := by
    intro t ht; rw [← hw0]; exact hmem0 t ht
  clear hmem0 hw0
  have hinj0 := hB0.2.1
  -- Step 1: `vC` to index 0.
  have ex0 : ∃ i, i ≠ 4 ∧ w0 i = vC := by
    by_cases h : ∃ i, i ≠ 4 ∧ w0 i = vC
    · exact h
    · exfalso
      have m : ∀ t, t ≠ 4 → w0 t = vX ∨ w0 t = vY ∨ w0 t = vZ := by
        intro t ht
        rcases hmem0' t ht with e | e
        · exact absurd ⟨t, ht, e⟩ h
        · exact e
      exact pigeonhole_4_in_3 (hinj0 0 1 (by decide)) (hinj0 0 2 (by decide)) (hinj0 0 3 (by decide))
        (hinj0 1 2 (by decide)) (hinj0 1 3 (by decide)) (hinj0 2 3 (by decide))
        (m 0 (by decide)) (m 1 (by decide)) (m 2 (by decide)) (m 3 (by decide))
  obtain ⟨i0, hi0, hwi0⟩ := ex0
  obtain ⟨hB1, hmem1, hk1, _⟩ := bundle_step (vC := vC) (vX := vX) (vY := vY) (vZ := vZ)
    0 i0 (by decide) hi0 hB0 hmem0'
  generalize hw1 : (fun t => w0 (swap5 0 i0 t)) = w1 at hB1
  generalize (fun t => a0 (swap5 0 i0 t)) = a1 at hB1
  generalize (fun t => r0 (swap5 0 i0 t)) = r1 at hB1
  generalize (fun t => u0 (swap5 0 i0 t)) = u1 at hB1
  have hm1 : ∀ t, t ≠ 4 → w1 t = vC ∨ w1 t = vX ∨ w1 t = vY ∨ w1 t = vZ := by
    intro t ht; rw [← hw1]; exact hmem1 t ht
  have h10 : w1 0 = vC := by rw [← hw1]; exact hk1.trans hwi0
  clear hmem1 hk1 hw1
  have hinj1 := hB1.2.1
  -- Step 2: `vX` to index 1.
  have notC1 : ∀ t, t ≠ 4 → t ≠ 0 → w1 t = vX ∨ w1 t = vY ∨ w1 t = vZ := by
    intro t ht ht0
    rcases hm1 t ht with e | e
    · exact absurd (e.trans h10.symm) (hinj1 t 0 ht0)
    · exact e
  have ex1 : ∃ i, i ≠ 4 ∧ i ≠ 0 ∧ w1 i = vX := by
    by_cases h : ∃ i, i ≠ 4 ∧ i ≠ 0 ∧ w1 i = vX
    · exact h
    · exfalso
      have m : ∀ t, t ≠ 4 → t ≠ 0 → w1 t = vY ∨ w1 t = vZ := by
        intro t ht ht0
        rcases notC1 t ht ht0 with e | e
        · exact absurd ⟨t, ht, ht0, e⟩ h
        · exact e
      exact pigeonhole_3_in_2 (hinj1 1 2 (by decide)) (hinj1 1 3 (by decide)) (hinj1 2 3 (by decide))
        (m 1 (by decide) (by decide)) (m 2 (by decide) (by decide)) (m 3 (by decide) (by decide))
  obtain ⟨i1, hi1, hi10, hwi1⟩ := ex1
  obtain ⟨hB2, hmem2, hk2, hfix2⟩ := bundle_step (vC := vC) (vX := vX) (vY := vY) (vZ := vZ)
    1 i1 (by decide) hi1 hB1 hm1
  have h20' := hfix2 0 (by decide) (Ne.symm hi10)
  generalize hw2 : (fun t => w1 (swap5 1 i1 t)) = w2 at hB2
  generalize (fun t => a1 (swap5 1 i1 t)) = a2 at hB2
  generalize (fun t => r1 (swap5 1 i1 t)) = r2 at hB2
  generalize (fun t => u1 (swap5 1 i1 t)) = u2 at hB2
  have hm2 : ∀ t, t ≠ 4 → w2 t = vC ∨ w2 t = vX ∨ w2 t = vY ∨ w2 t = vZ := by
    intro t ht; rw [← hw2]; exact hmem2 t ht
  have h20 : w2 0 = vC := by rw [← hw2]; exact h20'.trans h10
  have h21 : w2 1 = vX := by rw [← hw2]; exact hk2.trans hwi1
  clear hmem2 hk2 hfix2 h20' hw2
  have hinj2 := hB2.2.1
  -- Step 3: `vY` to index 2.
  have notCX : ∀ t, t ≠ 4 → t ≠ 0 → t ≠ 1 → w2 t = vY ∨ w2 t = vZ := by
    intro t ht ht0 ht1
    rcases hm2 t ht with e | e | e
    · exact absurd (e.trans h20.symm) (hinj2 t 0 ht0)
    · exact absurd (e.trans h21.symm) (hinj2 t 1 ht1)
    · exact e
  have ex2 : ∃ i, i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 1 ∧ w2 i = vY := by
    by_cases h : ∃ i, i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 1 ∧ w2 i = vY
    · exact h
    · exfalso
      have m : ∀ t, t ≠ 4 → t ≠ 0 → t ≠ 1 → w2 t = vZ := by
        intro t ht ht0 ht1
        rcases notCX t ht ht0 ht1 with e | e
        · exact absurd ⟨t, ht, ht0, ht1, e⟩ h
        · exact e
      exact hinj2 2 3 (by decide)
        ((m 2 (by decide) (by decide) (by decide)).trans (m 3 (by decide) (by decide) (by decide)).symm)
  obtain ⟨i2, hi2, hi20, hi21, hwi2⟩ := ex2
  obtain ⟨hB3, hmem3, hk3, hfix3⟩ := bundle_step (vC := vC) (vX := vX) (vY := vY) (vZ := vZ)
    2 i2 (by decide) hi2 hB2 hm2
  have h30' := hfix3 0 (by decide) (Ne.symm hi20)
  have h31' := hfix3 1 (by decide) (Ne.symm hi21)
  generalize hw3 : (fun t => w2 (swap5 2 i2 t)) = w3 at hB3
  generalize (fun t => a2 (swap5 2 i2 t)) = a3 at hB3
  generalize (fun t => r2 (swap5 2 i2 t)) = r3 at hB3
  generalize (fun t => u2 (swap5 2 i2 t)) = u3 at hB3
  have hm3 : ∀ t, t ≠ 4 → w3 t = vC ∨ w3 t = vX ∨ w3 t = vY ∨ w3 t = vZ := by
    intro t ht; rw [← hw3]; exact hmem3 t ht
  have h30 : w3 0 = vC := by rw [← hw3]; exact h30'.trans h20
  have h31 : w3 1 = vX := by rw [← hw3]; exact h31'.trans h21
  have h32 : w3 2 = vY := by rw [← hw3]; exact hk3.trans hwi2
  have hinj3 := hB3.2.1
  have h33 : w3 3 = vZ := by
    rcases hm3 3 (by decide) with e | e | e | e
    · exact absurd (e.trans h30.symm) (hinj3 3 0 (by decide))
    · exact absurd (e.trans h31.symm) (hinj3 3 1 (by decide))
    · exact absurd (e.trans h32.symm) (hinj3 3 2 (by decide))
    · exact e
  exact ⟨w3, a3, r3, u3, hB3, h30, h31, h32, h33⟩

/-- **Main Theorem A (support-5 gap closure).**  For every box `2 ≤ m₁ ≤ m₂ ≤ m₃`, every minimal
    zero-sum sequence of full rank with exactly five distinct support vectors in
    `[-m₁,m₁]×[-m₂,m₂]×[-m₃,m₃]` has length at most `Ceiling3D m₁ m₂ m₃ - 2`. -/
theorem box3d_rank3_support5_le_ceiling_sub_two {m1 m2 m3 L : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (h5 : MinZeroSum5_3D_Rank3 m1 m2 m3 L) :
    L ≤ Ceiling3D m1 m2 m3 - 2 := by
  rcases h5 with ⟨v, a, hb, hinj, ha, hLeq, hz, hmin, i, j, k, hdet⟩
  have hij : i ≠ j := by
    intro h; subst h; apply hdet; dsimp [det3]; grind
  have hik : i ≠ k := by
    intro h; subst h; apply hdet; dsimp [det3]; grind
  have hjk : j ≠ k := by
    intro h; subst h; apply hdet; dsimp [det3]; grind
  let v1 := fun t => v (swap5 0 i t)
  let a1 := fun t => a (swap5 0 i t)
  let j1 := swap5 0 i j
  let k1 := swap5 0 i k
  have hv1_0 : v1 0 = v i := by dsimp [v1]; rw [(swap5_self 0 i).1]
  have hv1_j1 : v1 j1 = v j := by dsimp [v1, j1]; rw [swap5_invol]
  have hv1_k1 : v1 k1 = v k := by dsimp [v1, k1]; rw [swap5_invol]
  have hj1_ne0 : j1 ≠ 0 := by
    intro h; exact hij (swap5_inj (h.trans (swap5_self 0 i).2.symm)).symm
  have hk1_ne0 : k1 ≠ 0 := by
    intro h; exact hik (swap5_inj (h.trans (swap5_self 0 i).2.symm)).symm
  have hj1k1 : j1 ≠ k1 := fun h => hjk (swap5_inj h)
  let v2 := fun t => v1 (swap5 1 j1 t)
  let a2 := fun t => a1 (swap5 1 j1 t)
  let k2 := swap5 1 j1 k1
  have hv2_0 : v2 0 = v i := by
    dsimp only [v2]; rw [swap5_other (by decide) hj1_ne0.symm]; exact hv1_0
  have hv2_1 : v2 1 = v j := by
    dsimp only [v2]; rw [(swap5_self 1 j1).1]; exact hv1_j1
  have hv2_k2 : v2 k2 = v k := by
    dsimp only [v2, k2]; rw [swap5_invol]; exact hv1_k1
  have hk2_ne0 : k2 ≠ 0 := by
    by_cases h1 : k1 = 1
    · dsimp only [k2]; rw [h1, (swap5_self 1 j1).1]; exact hj1_ne0
    · by_cases h2 : k1 = j1
      · exact False.elim (hj1k1 h2.symm)
      · dsimp only [k2]; rw [swap5_other h1 h2]; exact hk1_ne0
  have hk2_ne1 : k2 ≠ 1 := by
    intro h
    have := swap5_inj (h.trans (swap5_self 1 j1).2.symm)
    exact hj1k1 this.symm
  let v3 := fun t => v2 (swap5 2 k2 t)
  let a3 := fun t => a2 (swap5 2 k2 t)
  have hv3_0 : v3 0 = v i := by
    dsimp only [v3]; rw [swap5_other (by decide) hk2_ne0.symm]; exact hv2_0
  have hv3_1 : v3 1 = v j := by
    dsimp only [v3]; rw [swap5_other (by decide) hk2_ne1.symm]; exact hv2_1
  have hv3_2 : v3 2 = v k := by
    dsimp only [v3]; rw [(swap5_self 2 k2).1]; exact hv2_k2
  have hdet3 : det3 (v3 0).1 (v3 0).2.1 (v3 0).2.2 (v3 1).1 (v3 1).2.1 (v3 1).2.2
                    (v3 2).1 (v3 2).2.1 (v3 2).2.2 ≠ 0 := by
    rw [hv3_0, hv3_1, hv3_2]; exact hdet
  have hsum_eq : sum5 a3 = sum5 a := by
    have e3 : sum5 a3 = sum5 a2 := sum5_swap 2 k2 a2
    have e2 : sum5 a2 = sum5 a1 := sum5_swap 1 j1 a1
    have e1 : sum5 a1 = sum5 a := sum5_swap 0 i a
    omega
  have hb3 : ∀ t, InBox3 m1 m2 m3 (v3 t).1 (v3 t).2.1 (v3 t).2.2 := fun t => hb _
  have hinj3 : ∀ t1 t2, t1 ≠ t2 → v3 t1 ≠ v3 t2 := fun t1 t2 hne =>
    hinj _ _ (fun h => hne (swap5_inj (swap5_inj (swap5_inj h))))
  have ha3 : ∀ t, 0 < a3 t := fun t => ha _
  have hz3 : ZeroSum5_3D v3 a3 := zeroSum5_swap 2 k2 (zeroSum5_swap 1 j1 (zeroSum5_swap 0 i hz))
  have hmin3 : Minimal5_3D v3 a3 :=
    minimal5_swap 2 k2 (minimal5_swap 1 j1 (minimal5_swap 0 i hmin))
  by_cases hc : L ≤ Ceiling3D m1 m2 m3 - 2
  · exact hc
  exfalso
  obtain ⟨hnz, p, r, ur, vC, vX, vY, vZ, hrp, hr, hzr, hrs, hbez, ht, hmem⟩ :=
    near_ceiling_chiral hm1 hm2 hm3 hb3 hinj3 ha3 hz3 hmin3 hdet3 (by omega)
  have hB : Bundle5 m1 m2 m3 (Ceiling3D m1 m2 m3) L v3 a3 r ur p :=
    ⟨hb3, hinj3, hnz, ha3, hz3, hmin3, by omega, hrp, hr, hzr, hrs, hbez⟩
  obtain ⟨v', a', r', ur', hB', h0, h1, h2, h3⟩ := reindex hB hmem
  obtain ⟨hb', hinj', hnz', ha', hz', hmin', hL', hrp', _, hzr', hrs', hbez'⟩ := hB'
  have := normalized_gap hm1 hm2 hm3 hb' hinj' hnz' ha' hz' hmin' hrp' hzr' hrs' hbez' ht h0 h1 h2 h3
  omega

/-- **Main Theorem B (exact rank-3 support-5 value).**  On every box attaining the ceiling,
    the maximal length of a full-rank support-5 minimal zero-sum is exactly `Ceiling3D - 2`. -/
theorem box3d_rank3_support5_exact {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hatt : Box3DAttainsCeiling m1 m2 m3) :
    MinZeroSum5_3D_Rank3 m1 m2 m3 (Ceiling3D m1 m2 m3 - 2) ∧
    ∀ L, MinZeroSum5_3D_Rank3 m1 m2 m3 L → L ≤ Ceiling3D m1 m2 m3 - 2 :=
  ⟨box3d_rank3_support5_exists_ceiling_sub_two hm1 hm2 hm3 hatt,
   fun _ h => box3d_rank3_support5_le_ceiling_sub_two hm1 hm2 hm3 h⟩

end Box3DSupport5GapClosure
