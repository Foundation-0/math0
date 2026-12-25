import Init
import Box3DSecondOrderGap

/-!
# Support-four second-order gap and the obstructed cube law

* `box3d_davenport4_second_order_gap`: in every box `2 ≤ m₁ ≤ m₂ ≤ m₃`, a support-four minimal
  zero-sum of length at least `C₃ - 1` has length exactly `C₃`.
* `cube3d_davenport4_le_ceiling_sub_two`: on the cube `[-m,m]³` every support-four minimal
  zero-sum has length at most `C₃(m,m,m) - 2`.
* Two explicit infinite families give the lower bounds
  `D⁽⁴⁾([-m,m]³) ≥ C₃ - 2m(2m-1)` for every `m ≥ 2` and
  `D⁽⁴⁾([-m,m]³) ≥ C₃ - (2m-1)²` for every odd `m ≥ 3`.
-/

namespace Box3DCubeLaw
open DavenportSupport4And3DBox
open DavenportSupport4And3DBox.Part2_2D
open DavenportSupport4And3DBox.Part3_2D_Support4
open Box3DDavenportSpectrum
open Box3DSupport5Collapse
open Box3DSecondOrderGap

/-! ## Part 1: The second-order gap for support four -/

/-- Second-order gap: no support-four minimal zero-sum has length `C₃ - 1`. -/
theorem box3d_davenport4_second_order_gap {m1 m2 m3 L : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (h4 : MinZeroSum4_3D m1 m2 m3 L) (hL : Ceiling3D m1 m2 m3 - 1 ≤ L) :
    L = Ceiling3D m1 m2 m3 := by
  rcases h4 with ⟨x1, y1, z1, x2, y2, z2, x3, y3, z3, x4, y4, z4, a1, a2, a3, a4,
    hb1, hb2, hb3, hb4, hne12, hne13, hne14, hne23, hne24, hne34,
    ha1, ha2, ha3, ha4, hLeq, hz, hmin⟩
  rw [hLeq] at hL ⊢
  by_cases hdet : det3 x1 y1 z1 x2 y2 z2 x3 y3 z3 = 0
  · have hle := rank_le2_3d_min4_gap hm1 hm2 hm3 hb1 hb2 hb3 hb4
      hne12 hne13 hne14 hne23 hne24 hne34 ha1 ha2 ha3 ha4 hz hmin hdet
    omega
  · exact rank3_3d_min4_gap hm1 hm2 hm3 hb1 hb2 hb3 hb4 ha1 ha2 ha3 ha4 hz hmin hdet hL

/-- On every box that does not attain the ceiling, `D⁽⁴⁾ ≤ C₃ - 2`. -/
theorem box3d_davenport4_nonattaining_le_sub_two {m1 m2 m3 L : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hnot : ¬ Box3DAttainsCeiling m1 m2 m3) (h4 : MinZeroSum4_3D m1 m2 m3 L) :
    L ≤ Ceiling3D m1 m2 m3 - 2 := by
  have hle := box3d_davenport4_le_ceiling hm1 hm2 hm3 h4
  by_cases hc : L ≤ Ceiling3D m1 m2 m3 - 2
  · exact hc
  · exfalso
    have heq := box3d_davenport4_second_order_gap hm1 hm2 hm3 h4 (by omega)
    rw [heq] at h4
    exact hnot ((box3d_davenport4_ceiling_iff hm1 hm2 hm3).1 h4)

/-- Cube upper bound: `D⁽⁴⁾([-m,m]³) ≤ C₃(m,m,m) - 2`. -/
theorem cube3d_davenport4_le_ceiling_sub_two {m L : Int} (hm : 2 ≤ m)
    (h4 : MinZeroSum4_3D m m m L) : L ≤ Ceiling3D m m m - 2 := by
  have hle := (cube3d_never_attains_ceiling hm).2 L h4
  by_cases hc : L ≤ Ceiling3D m m m - 2
  · exact hc
  · exfalso
    have heq := box3d_davenport4_second_order_gap hm (Int.le_refl m) (Int.le_refl m) h4 (by omega)
    omega

/-! ## Part 2: Minimality from cofactors and a Bézout identity -/

/-- Arithmetic core: a nonnegative vector proportional to a primitive positive vector and
    bounded by it is either zero or equal to it. -/
theorem prop_to_eq {a1 a2 a3 a4 b1 b2 b3 b4 p1 p2 p3 p4 : Int}
    (ha1 : 0 < a1) (ha4 : 0 < a4)
    (hbez : p1 * a1 + p2 * a2 + p3 * a3 + p4 * a4 = 1)
    (hp1 : a1 * b4 = a4 * b1) (hp2 : a2 * b4 = a4 * b2) (hp3 : a3 * b4 = a4 * b3)
    (h2 : b1 ≤ a1) (h4 : b2 ≤ a2) (h6 : b3 ≤ a3) (h8 : b4 ≤ a4)
    (hpos : 0 < b1 + b2 + b3 + b4) :
    b1 = a1 ∧ b2 = a2 ∧ b3 = a3 ∧ b4 = a4 := by
  have hk4 : b4 = (p1 * b1 + p2 * b2 + p3 * b3 + p4 * b4) * a4 := by
    have e : b4 = b4 * (p1 * a1 + p2 * a2 + p3 * a3 + p4 * a4) := by rw [hbez]; omega
    grind
  generalize hk : p1 * b1 + p2 * b2 + p3 * b3 + p4 * b4 = k at hk4
  have hk1 : b1 = k * a1 := by
    rcases Int.mul_eq_zero.1 (show a4 * (b1 - k * a1) = 0 by grind) with h | h <;> omega
  have hk2 : b2 = k * a2 := by
    rcases Int.mul_eq_zero.1 (show a4 * (b2 - k * a2) = 0 by grind) with h | h <;> omega
  have hk3 : b3 = k * a3 := by
    rcases Int.mul_eq_zero.1 (show a4 * (b3 - k * a3) = 0 by grind) with h | h <;> omega
  have hksum : b1 + b2 + b3 + b4 = k * (a1 + a2 + a3 + a4) := by
    rw [hk1, hk2, hk3, hk4, Int.mul_add, Int.mul_add, Int.mul_add]
  have hk_pos : 0 < k :=
    Int.pos_of_mul_pos_left (show 0 < k * (a1 + a2 + a3 + a4) by omega) (by omega)
  have hk_le : k ≤ 1 := by
    by_cases h2' : 2 ≤ k
    · have := Int.mul_le_mul_of_nonneg_right h2' (show 0 ≤ a1 by omega); omega
    · omega
  have hkeq : k = 1 := by omega
  rw [hkeq, Int.one_mul] at hk1 hk2 hk3 hk4
  exact ⟨hk1, hk2, hk3, hk4⟩

/-- If the Cramer cofactors of four vectors are exactly `(a₁,a₂,a₃,a₄)` and these admit a Bézout
    identity, then `a` is a minimal zero-sum on the four vectors. -/
theorem minimal4_of_cof {x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 p1 p2 p3 p4 : Int}
    (ha1 : 0 < a1) (ha4 : 0 < a4)
    (hD1 : det3 x2 y2 z2 x3 y3 z3 x4 y4 z4 = a1) (hD2 : -det3 x1 y1 z1 x3 y3 z3 x4 y4 z4 = a2)
    (hD3 : det3 x1 y1 z1 x2 y2 z2 x4 y4 z4 = a3) (hD4 : -det3 x1 y1 z1 x2 y2 z2 x3 y3 z3 = a4)
    (hbez : p1 * a1 + p2 * a2 + p3 * a3 + p4 * a4 = 1) :
    ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 ∧
    Minimal4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 := by
  obtain ⟨cx, cy, cz, _⟩ := cramer4_3d x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4
  rw [hD1, hD2, hD3, hD4] at cx cy cz
  refine ⟨⟨cx, cy, cz⟩, ?_⟩
  intro b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hpos hzb
  obtain ⟨hp1, hp2, hp3⟩ := cramer4_3d_prop hzb
  rw [hD1, hD4] at hp1
  rw [hD2, hD4] at hp2
  rw [hD3, hD4] at hp3
  exact prop_to_eq ha1 ha4 hbez hp1 hp2 hp3 h2 h4 h6 h8 hpos

/-! ## Part 3: Two explicit cube families -/

/-- Universal cube family (every `m ≥ 2`):
    `(-m, m-1, -(m-1)), (-(m-1), -m, m), (m, -(m-1), -m), (m, m, m)` with coefficients
    `m(4m²-2m+1), m(2m-1)², 2m(2m²-2m+1), (2m-1)(2m²-2m+1)`, of total length
    `16m³ - 16m² + 8m - 1 = C₃(m,m,m) - 2m(2m-1)`. -/
theorem cube3d_family_all {m : Int} (hm : 2 ≤ m) :
    MinZeroSum4_3D m m m (Ceiling3D m m m - 2 * m * (2 * m - 1)) := by
  have hq : 0 < 2 * m * m - 2 * m + 1 := by
    have := Int.mul_le_mul_of_nonneg_right hm (show 0 ≤ m by omega)
    have e : 2 * m * m = 2 * (m * m) := by grind
    omega
  have hP : 0 < 4 * m * m - 2 * m + 1 := by
    have := Int.mul_le_mul_of_nonneg_right hm (show 0 ≤ m by omega)
    have e : 4 * m * m = 4 * (m * m) := by grind
    omega
  have ha1 : 0 < m * (4 * m * m - 2 * m + 1) := Int.mul_pos (by omega) hP
  have ha2 : 0 < m * ((2 * m - 1) * (2 * m - 1)) :=
    Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
  have ha3 : 0 < 2 * m * (2 * m * m - 2 * m + 1) := Int.mul_pos (by omega) hq
  have ha4 : 0 < (2 * m - 1) * (2 * m * m - 2 * m + 1) := Int.mul_pos (by omega) hq
  obtain ⟨hz, hmin⟩ := minimal4_of_cof (x1 := -m) (y1 := m - 1) (z1 := -(m - 1))
    (x2 := -(m - 1)) (y2 := -m) (z2 := m) (x3 := m) (y3 := -(m - 1)) (z3 := -m)
    (x4 := m) (y4 := m) (z4 := m)
    (a2 := m * ((2 * m - 1) * (2 * m - 1))) (a3 := 2 * m * (2 * m * m - 2 * m + 1))
    (p1 := 12 * m * m - 14 * m + 6) (p2 := 0) (p3 := 0) (p4 := -12 * m * m + 2 * m - 1)
    ha1 ha4 (by dsimp [det3]; grind) (by dsimp [det3]; grind) (by dsimp [det3]; grind)
    (by dsimp [det3]; grind) (by grind)
  refine ⟨-m, m - 1, -(m - 1), -(m - 1), -m, m, m, -(m - 1), -m, m, m, m,
    _, _, _, _,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ha1, ha2, ha3, ha4, ?_, hz, hmin⟩
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · dsimp [Ceiling3D]; grind

/-- Odd cube family (`m = 2k + 1 ≥ 3`):
    `(-m, -(m-2), -m), (-(m-1), m, m), (m, -m, m-1), (m, m, -m)` with coefficients
    `m(4m²-2m+1), 2m(2m²-2m+1), 2m(2m²-m+1), 4m³-8m²+5m-2`, of total length
    `16m³ - 16m² + 10m - 2 = C₃(m,m,m) - (2m-1)²`. -/
theorem cube3d_family_odd {m k : Int} (hk : 1 ≤ k) (hmk : m = 2 * k + 1) :
    MinZeroSum4_3D m m m (Ceiling3D m m m - (2 * m - 1) * (2 * m - 1)) := by
  have hm : 3 ≤ m := by omega
  have hq : 0 < 2 * m * m - 2 * m + 1 := by
    have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (show 0 ≤ m by omega)
    have e : 2 * m * m = 2 * (m * m) := by grind
    omega
  have hq' : 0 < 2 * m * m - m + 1 := by
    have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (show 0 ≤ m by omega)
    have e : 2 * m * m = 2 * (m * m) := by grind
    omega
  have hP : 0 < 4 * m * m - 2 * m + 1 := by
    have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m by omega) (show 0 ≤ m by omega)
    have e : 4 * m * m = 4 * (m * m) := by grind
    omega
  have ha1 : 0 < m * (4 * m * m - 2 * m + 1) := Int.mul_pos (by omega) hP
  have ha2 : 0 < 2 * m * (2 * m * m - 2 * m + 1) := Int.mul_pos (by omega) hq
  have ha3 : 0 < 2 * m * (2 * m * m - m + 1) := Int.mul_pos (by omega) hq'
  have ha4 : 0 < m * (4 * m * m - 8 * m + 5) - 2 := by
    have h1 : 1 ≤ 4 * m * m - 8 * m + 5 := by
      have := Int.mul_le_mul_of_nonneg_right (show 3 ≤ m by omega) (show 0 ≤ m by omega)
      have e : 4 * m * m = 4 * (m * m) := by grind
      omega
    have := Int.mul_le_mul (show 3 ≤ m by omega) h1 (by omega) (by omega)
    omega
  obtain ⟨hz, hmin⟩ := minimal4_of_cof (x1 := -m) (y1 := -(m - 2)) (z1 := -m)
    (x2 := -(m - 1)) (y2 := m) (z2 := m) (x3 := m) (y3 := -m) (z3 := m - 1)
    (x4 := m) (y4 := m) (z4 := -m)
    (a2 := 2 * m * (2 * m * m - 2 * m + 1)) (a3 := 2 * m * (2 * m * m - m + 1))
    (p1 := k * (4 * m * m - 8 * m + 5) - 1) (p2 := 0) (p3 := 1 - k * (4 * m * m - 8 * m + 5))
    (p4 := k)
    ha1 ha4 (by dsimp [det3]; grind) (by dsimp [det3]; grind) (by dsimp [det3]; grind)
    (by dsimp [det3]; grind) (by subst hmk; grind)
  refine ⟨-m, -(m - 2), -m, -(m - 1), m, m, m, -m, m - 1, m, m, -m,
    _, _, _, _,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ha1, ha2, ha3, ha4, ?_, hz, hmin⟩
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · intro h; simp only [Prod.mk.injEq] at h; omega
  · dsimp [Ceiling3D]; grind

/-- **Main Theorem C (cube sandwich).**  For every `m ≥ 2` the support-four Davenport constant of
    the cube satisfies `C₃ - 2m(2m-1) ≤ D⁽⁴⁾([-m,m]³) ≤ C₃ - 2`, and for odd `m ≥ 3` also
    `C₃ - (2m-1)² ≤ D⁽⁴⁾([-m,m]³)`, where `C₃ = C₃(m,m,m) = 16m³ - 12m² + 6m - 1`. -/
theorem cube3d_davenport4_sandwich {m : Int} (hm : 2 ≤ m) :
    MinZeroSum4_3D m m m (Ceiling3D m m m - 2 * m * (2 * m - 1)) ∧
    (∀ k, 1 ≤ k → m = 2 * k + 1 →
      MinZeroSum4_3D m m m (Ceiling3D m m m - (2 * m - 1) * (2 * m - 1))) ∧
    (∀ L, MinZeroSum4_3D m m m L → L ≤ Ceiling3D m m m - 2) :=
  ⟨cube3d_family_all hm, fun _ hk hmk => cube3d_family_odd hk hmk,
   fun _ h => cube3d_davenport4_le_ceiling_sub_two hm h⟩

/-- Closed forms of the two cube families. -/
theorem cube3d_family_closed_forms (m : Int) :
    Ceiling3D m m m = 16 * m * m * m - 12 * m * m + 6 * m - 1 ∧
    Ceiling3D m m m - 2 * m * (2 * m - 1) = 16 * m * m * m - 16 * m * m + 8 * m - 1 ∧
    Ceiling3D m m m - (2 * m - 1) * (2 * m - 1) = 16 * m * m * m - 16 * m * m + 10 * m - 2 := by
  dsimp [Ceiling3D]; exact ⟨by grind, by grind, by grind⟩

end Box3DCubeLaw
