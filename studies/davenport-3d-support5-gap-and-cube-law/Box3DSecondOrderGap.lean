import Init
import Box3DSupport5Collapse

/-!
# Second-order gap for support-four circuits in a three-dimensional box

For `2 ≤ m₁ ≤ m₂ ≤ m₃` let `C₃ = 8m₁m₂m₃ + (2m₁-1)(2m₂-1)(2m₃-1)`.  The base study proves that
every support-four minimal zero-sum in `[-m₁,m₁]×[-m₂,m₂]×[-m₃,m₃]` has length at most `C₃`.  This
module sharpens that ceiling by one step: a length of at least `C₃ - 1` forces length exactly `C₃`
(and then a chiral ceiling tetrahedron).  Rank-one, rank-two and support-at-most-three circuits stay
at or below `C₃ - 2`.

Main statements: `vol6_shifted_gap`, `rank_le2_3d_min4_gap`, `rank3_3d_min4_gap`,
`sub_minimal_4_3d_gap`, `sub_minimal_5_3d_gap`.
-/

namespace Box3DSecondOrderGap
open DavenportSupport4And3DBox
open DavenportSupport4And3DBox.Part2_2D
open DavenportSupport4And3DBox.Part3_2D_Support4
open Box3DDavenportSpectrum
open Box3DSupport5Collapse

theorem tri_alpha_ne {m2 m3 y1 z1 y2 z2 y3 z3 y4 z4 : Int}
    (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hy1l : -m2 ≤ y1) (hy1r : y1 ≤ m2) (hz1l : -m3 ≤ z1) (hz1r : z1 ≤ m3)
    (hy2l : -m2 ≤ y2) (hy2r : y2 ≤ m2) (hz2l : -m3 ≤ z2) (hz2r : z2 ≤ m3)
    (hy3l : -m2 ≤ y3) (hy3r : y3 ≤ m2) (hz3l : -m3 ≤ z3) (hz3r : z3 ≤ m3)
    (hy4l : -m2 ≤ y4) (hy4r : y4 ≤ m2) (hz4l : -m3 ≤ z4) (hz4r : z4 ≤ m3)
    (h1 : (y1 - y2 = 2 * m2 - 1 ∧ z4 - z3 = 2 * m3 - 1) ∨
          (y1 - y2 = -(2 * m2 - 1) ∧ z4 - z3 = -(2 * m3 - 1)))
    (h2 : (z1 - z2 = 2 * m3 ∧ y4 - y3 = -(2 * m2)) ∨
          (z1 - z2 = -(2 * m3) ∧ y4 - y3 = 2 * m2))
    (htri : -((y3 - y1) * (z4 - z1) - (z3 - z1) * (y4 - y1)) = 4 * m2 * m3 - 1) : False := by
  have hP2 : 2 * m3 ≤ m2 * m3 := Int.mul_le_mul_of_nonneg_right hm2 (by omega)
  have hP3 : m2 * 2 ≤ m2 * m3 := Int.mul_le_mul_of_nonneg_left hm3 (by omega)
  rcases h1 with ⟨hy12, hz43⟩ | ⟨hy12, hz43⟩ <;> rcases h2 with ⟨hz12, hy43⟩ | ⟨hz12, hy43⟩
  all_goals
    have ez4 : z4 = z3 + (z4 - z3) := by omega
    rw [ez4, hz43] at htri
    have ey4 : y4 = y3 + (y4 - y3) := by omega
    rw [ey4, hy43] at htri
    have hz1v : z1 = m3 ∨ z1 = -m3 := by omega
    have hy3v : y3 = m2 ∨ y3 = -m2 := by omega
    have hy1v : y1 = m2 ∨ y1 = m2 - 1 ∨ y1 = -m2 ∨ y1 = -(m2 - 1) := by omega
    have hz3v : z3 = m3 ∨ z3 = m3 - 1 ∨ z3 = -m3 ∨ z3 = -(m3 - 1) := by omega
    rcases hz1v with e1 | e1 <;> rcases hy3v with e2 | e2 <;>
    rcases hy1v with e3 | e3 | e3 | e3 <;> rcases hz3v with e4 | e4 | e4 | e4 <;>
    (rw [e1, e2, e3, e4] at htri; first | omega | grind)

theorem tri_beta_ne {m2 m3 y1 z1 y2 z2 y3 z3 y4 z4 : Int}
    (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hy1l : -m2 ≤ y1) (hy1r : y1 ≤ m2) (hz1l : -m3 ≤ z1) (hz1r : z1 ≤ m3)
    (hy2l : -m2 ≤ y2) (hy2r : y2 ≤ m2) (hz2l : -m3 ≤ z2) (hz2r : z2 ≤ m3)
    (hy3l : -m2 ≤ y3) (hy3r : y3 ≤ m2) (hz3l : -m3 ≤ z3) (hz3r : z3 ≤ m3)
    (hy4l : -m2 ≤ y4) (hy4r : y4 ≤ m2) (hz4l : -m3 ≤ z4) (hz4r : z4 ≤ m3)
    (h1 : (y1 - y2 = 2 * m2 ∧ z4 - z3 = 2 * m3) ∨
          (y1 - y2 = -(2 * m2) ∧ z4 - z3 = -(2 * m3)))
    (h2 : (z1 - z2 = 2 * m3 - 1 ∧ y4 - y3 = -(2 * m2 - 1)) ∨
          (z1 - z2 = -(2 * m3 - 1) ∧ y4 - y3 = 2 * m2 - 1))
    (htri : -((y3 - y1) * (z4 - z1) - (z3 - z1) * (y4 - y1)) = 4 * m2 * m3 - 1) : False := by
  have hP2 : 2 * m3 ≤ m2 * m3 := Int.mul_le_mul_of_nonneg_right hm2 (by omega)
  have hP3 : m2 * 2 ≤ m2 * m3 := Int.mul_le_mul_of_nonneg_left hm3 (by omega)
  rcases h1 with ⟨hy12, hz43⟩ | ⟨hy12, hz43⟩ <;> rcases h2 with ⟨hz12, hy43⟩ | ⟨hz12, hy43⟩
  all_goals
    have ez4 : z4 = z3 + (z4 - z3) := by omega
    rw [ez4, hz43] at htri
    have ey4 : y4 = y3 + (y4 - y3) := by omega
    rw [ey4, hy43] at htri
    have hy1v : y1 = m2 ∨ y1 = -m2 := by omega
    have hz3v : z3 = m3 ∨ z3 = -m3 := by omega
    have hz1v : z1 = m3 ∨ z1 = m3 - 1 ∨ z1 = -m3 ∨ z1 = -(m3 - 1) := by omega
    have hy3v : y3 = m2 ∨ y3 = m2 - 1 ∨ y3 = -m2 ∨ y3 = -(m2 - 1) := by omega
    rcases hy1v with e1 | e1 <;> rcases hz3v with e2 | e2 <;>
    rcases hz1v with e3 | e3 | e3 | e3 <;> rcases hy3v with e4 | e4 | e4 | e4 <;>
    (rw [e1, e2, e3, e4] at htri; first | omega | grind)

theorem small_prod_zero {k c : Int} (hk : 0 ≤ k) (hc : 2 ≤ c) (h : k * c ≤ 1) : k * c = 0 := by
  by_cases h0 : k = 0
  · rw [h0, Int.zero_mul]
  · have : 1 * c ≤ k * c := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

theorem vol6_shifted_22_gap {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int}
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4)
    (hx1l : -(m1 - 1) ≤ x1) (hx1r : x1 ≤ m1 - 1)
    (hy_sh : (-(m2 - 1) ≤ y1 ∧ y1 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y2 ∧ y2 ≤ m2 - 1) ∨
             (-(m2 - 1) ≤ y3 ∧ y3 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y4 ∧ y4 ≤ m2 - 1))
    (hz_sh : (-(m3 - 1) ≤ z1 ∧ z1 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z2 ∧ z2 ≤ m3 - 1) ∨
             (-(m3 - 1) ≤ z3 ∧ z3 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z4 ∧ z4 ≤ m3 - 1))
    (hc1 : 0 ≤ triDet y2 z2 y3 z3 y4 z4)
    (hc2 : 0 ≤ -triDet y1 z1 y3 z3 y4 z4)
    (hc3 : triDet y1 z1 y2 z2 y4 z4 ≤ 0)
    (hc4 : -triDet y1 z1 y2 z2 y3 z3 ≤ 0) :
    (Ceiling3D m1 m2 m3 - 1 ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 →
      vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3) ∧
    (vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ -(Ceiling3D m1 m2 m3 - 1) →
      vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) := by
  rcases hb1 with ⟨hx1l0, hx1r0, hy1l, hy1r, hz1l, hz1r⟩
  rcases hb2 with ⟨hx2l, hx2r, hy2l, hy2r, hz2l, hz2r⟩
  rcases hb3 with ⟨hx3l, hx3r, hy3l, hy3r, hz3l, hz3r⟩
  rcases hb4 with ⟨hx4l, hx4r, hy4l, hy4r, hz4l, hz4r⟩
  let c1 := triDet y2 z2 y3 z3 y4 z4
  let c2 := -triDet y1 z1 y3 z3 y4 z4
  let c3 := triDet y1 z1 y2 z2 y4 z4
  let c4 := -triDet y1 z1 y2 z2 y3 z3
  obtain ⟨hvol, hcsum, hc12, _, _⟩ := vol6_cofactor_expansion x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4
  change vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(x1 * c1 + x2 * c2 + x3 * c3 + x4 * c4) at hvol
  change c1 + c2 + c3 + c4 = 0 at hcsum
  change c1 + c2 = (y1 - y2) * (z4 - z3) - (z1 - z2) * (y4 - y3) at hc12
  have t2 := triDet_bound_and_eq (by omega) (by omega) hy1l hy1r hz1l hz1r hy3l hy3r hz3l hz3r hy4l hy4r hz4l hz4r
  have t3 := triDet_bound_and_eq (by omega) (by omega) hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r hy4l hy4r hz4l hz4r
  have t4 := triDet_bound_and_eq (by omega) (by omega) hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r hy3l hy3r hz3l hz3r
  have hc2_le : c2 ≤ 4 * m2 * m3 := by omega
  have hc3_le : -c3 ≤ 4 * m2 * m3 := by omega
  have hc4_le : -c4 ≤ 4 * m2 * m3 := by omega
  have hy_pair : (-(2 * m2 - 1) ≤ y1 - y2 ∧ y1 - y2 ≤ 2 * m2 - 1) ∨
                 (-(2 * m2 - 1) ≤ y4 - y3 ∧ y4 - y3 ≤ 2 * m2 - 1) := by
    rcases hy_sh with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · left; omega
    · left; omega
    · right; omega
    · right; omega
  have hz_pair : (-(2 * m3 - 1) ≤ z4 - z3 ∧ z4 - z3 ≤ 2 * m3 - 1) ∨
                 (-(2 * m3 - 1) ≤ z1 - z2 ∧ z1 - z2 ≤ 2 * m3 - 1) := by
    rcases hz_sh with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · right; omega
    · right; omega
    · left; omega
    · left; omega
  let B12 := (2 * m2 - 1) * (2 * m3 - 1) + 4 * m2 * m3
  have hc12_bound : c1 + c2 ≤ B12 := by
    rcases hy_pair with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hz_pair with ⟨hb1', hb2'⟩ | ⟨hb1', hb2'⟩
    · have p1 := abs_mul_le ha1 ha2 hb1' hb2'
      have p2 := abs_mul_le (a := z1 - z2) (b := y4 - y3) (A := 2 * m3) (B := 2 * m2)
        (by omega) (by omega) (by omega) (by omega)
      dsimp [B12]; grind
    · have p1 := abs_mul_le (A := 2 * m2 - 1) (B := 2 * m3) ha1 ha2 (by omega) (by omega) (b := z4 - z3)
      have p2 := abs_mul_le (A := 2 * m3 - 1) (B := 2 * m2) hb1' hb2' (by omega) (by omega) (b := y4 - y3)
      dsimp [B12]; grind
    · have p1 := abs_mul_le (A := 2 * m2) (B := 2 * m3 - 1) (by omega) (by omega) hb1' hb2' (a := y1 - y2)
      have p2 := abs_mul_le (A := 2 * m3) (B := 2 * m2 - 1) (by omega) (by omega) ha1 ha2 (a := z1 - z2)
      dsimp [B12]; grind
    · have p1 := abs_mul_le (a := y1 - y2) (b := z4 - z3) (A := 2 * m2) (B := 2 * m3)
        (by omega) (by omega) (by omega) (by omega)
      have p2 := abs_mul_le hb1' hb2' ha1 ha2
      dsimp [B12]; grind
  have hceil_id : (2 * m1 - 1) * B12 + 4 * m2 * m3 = Ceiling3D m1 m2 m3 := by
    dsimp [B12, Ceiling3D]; grind
  have hU : (m1 - 1) * c1 + m1 * c2 + m1 * (-c3) + m1 * (-c4) = (2 * m1 - 1) * (c1 + c2) + c2 := by
    grind
  have h9 : 9 ≤ (2 * m2 - 1) * (2 * m3 - 1) := by
    have := Int.mul_le_mul (show (3 : Int) ≤ 2 * m2 - 1 by omega) (show (3 : Int) ≤ 2 * m3 - 1 by omega)
      (by omega) (by omega)
    omega
  -- Core consequence of |vol6| ≥ C - 1: c1 + c2 = B12, c2 ≥ 4 m2 m3 - 1, and the lock.
  have core : Ceiling3D m1 m2 m3 - 1 ≤ (2 * m1 - 1) * (c1 + c2) + c2 →
      c1 + c2 = B12 ∧ c2 = 4 * m2 * m3 := by
    intro hU1
    have hd0 : 0 ≤ B12 - (c1 + c2) := by omega
    have hmul3 : 3 * (B12 - (c1 + c2)) ≤ (2 * m1 - 1) * (B12 - (c1 + c2)) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hd0
    have hdist : (2 * m1 - 1) * (B12 - (c1 + c2)) = (2 * m1 - 1) * B12 - (2 * m1 - 1) * (c1 + c2) :=
      Int.mul_sub _ _ _
    have hc12_eq : c1 + c2 = B12 := by omega
    refine ⟨hc12_eq, ?_⟩
    have hc2_ge : 4 * m2 * m3 - 1 ≤ c2 := by
      have : (2 * m1 - 1) * (c1 + c2) = (2 * m1 - 1) * B12 := by rw [hc12_eq]
      omega
    by_cases hc2e : c2 = 4 * m2 * m3
    · exact hc2e
    · exfalso
      have hc2m : c2 = 4 * m2 * m3 - 1 := by omega
      have htri : -((y3 - y1) * (z4 - z1) - (z3 - z1) * (y4 - y1)) = 4 * m2 * m3 - 1 := by
        have : c2 = -((y3 - y1) * (z4 - z1) - (z3 - z1) * (y4 - y1)) := by dsimp [c2, triDet]
        omega
      rcases hy_pair with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hz_pair with ⟨hb1', hb2'⟩ | ⟨hb1', hb2'⟩
      · have p1 := abs_mul_le ha1 ha2 hb1' hb2'
        have p2 := abs_mul_le (a := z1 - z2) (b := y4 - y3) (A := 2 * m3) (B := 2 * m2)
          (by omega) (by omega) (by omega) (by omega)
        have h4eq : 2 * m3 * (2 * m2) = 4 * m2 * m3 := by grind
        have e1 : (y1 - y2) * (z4 - z3) = (2 * m2 - 1) * (2 * m3 - 1) := by dsimp [B12] at hc12_eq; omega
        have e2 : (z1 - z2) * (y4 - y3) = -(2 * m3 * (2 * m2)) := by dsimp [B12] at hc12_eq; omega
        have h1 := abs_mul_eq_pos (by omega) (by omega) ha1 ha2 hb1' hb2' e1
        have h2 := abs_mul_eq_neg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e2
        exact tri_alpha_ne hm2 hm3 hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r hy3l hy3r hz3l hz3r
          hy4l hy4r hz4l hz4r h1 h2 htri
      · have p1 := abs_mul_le (A := 2 * m2 - 1) (B := 2 * m3) ha1 ha2 (by omega) (by omega) (b := z4 - z3)
        have p2 := abs_mul_le (A := 2 * m3 - 1) (B := 2 * m2) hb1' hb2' (by omega) (by omega) (b := y4 - y3)
        dsimp [B12] at hc12_eq; grind
      · have p1 := abs_mul_le (A := 2 * m2) (B := 2 * m3 - 1) (by omega) (by omega) hb1' hb2' (a := y1 - y2)
        have p2 := abs_mul_le (A := 2 * m3) (B := 2 * m2 - 1) (by omega) (by omega) ha1 ha2 (a := z1 - z2)
        dsimp [B12] at hc12_eq; grind
      · have p1 := abs_mul_le (a := y1 - y2) (b := z4 - z3) (A := 2 * m2) (B := 2 * m3)
          (by omega) (by omega) (by omega) (by omega)
        have p2 := abs_mul_le hb1' hb2' ha1 ha2
        have h4eq : 2 * m2 * (2 * m3) = 4 * m2 * m3 := by grind
        have hcomm : (2 * m3 - 1) * (2 * m2 - 1) = (2 * m2 - 1) * (2 * m3 - 1) := Int.mul_comm _ _
        have e1 : (y1 - y2) * (z4 - z3) = 2 * m2 * (2 * m3) := by dsimp [B12] at hc12_eq; omega
        have e2 : (z1 - z2) * (y4 - y3) = -((2 * m3 - 1) * (2 * m2 - 1)) := by dsimp [B12] at hc12_eq; omega
        have h1 := abs_mul_eq_pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e1
        have h2 := abs_mul_eq_neg (by omega) (by omega) hb1' hb2' ha1 ha2 e2
        exact tri_beta_ne hm2 hm3 hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r hy3l hy3r hz3l hz3r
          hy4l hy4r hz4l hz4r h1 h2 htri
  constructor
  · intro hV
    have k1 : 0 ≤ (x1 + (m1 - 1)) * c1 := Int.mul_nonneg (by omega) hc1
    have k2 : 0 ≤ (x2 + m1) * c2 := Int.mul_nonneg (by omega) hc2
    have k3 : 0 ≤ (m1 - x3) * (-c3) := Int.mul_nonneg (by omega) (by omega)
    have k4 : 0 ≤ (m1 - x4) * (-c4) := Int.mul_nonneg (by omega) (by omega)
    have hXs : vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 =
        ((2 * m1 - 1) * (c1 + c2) + c2) -
        ((x1 + (m1 - 1)) * c1 + (x2 + m1) * c2 + (m1 - x3) * (-c3) + (m1 - x4) * (-c4)) := by
      rw [hvol, ← hU]; grind
    obtain ⟨he12, he2⟩ := core (by omega)
    have hUC : (2 * m1 - 1) * (c1 + c2) + c2 = Ceiling3D m1 m2 m3 := by rw [he12]; omega
    have z1' := small_prod_zero (show 0 ≤ x1 + (m1 - 1) by omega) (show 2 ≤ c1 by dsimp [B12] at he12; omega) (by omega)
    have z2' := small_prod_zero (show 0 ≤ x2 + m1 by omega) (show 2 ≤ c2 by
      have := Int.mul_le_mul (show (2:Int) ≤ m2 by omega) (show (2:Int) ≤ m3 by omega) (by omega) (by omega)
      have h4 : 4 * m2 * m3 = 4 * (m2 * m3) := by grind
      omega) (by omega)
    have z3' := small_prod_zero (show 0 ≤ m1 - x3 by omega) (show 2 ≤ -c3 by dsimp [B12] at he12; omega) (by omega)
    have z4' := small_prod_zero (show 0 ≤ m1 - x4 by omega) (show 2 ≤ -c4 by dsimp [B12] at he12; omega) (by omega)
    omega
  · intro hV
    have k1 : 0 ≤ ((m1 - 1) - x1) * c1 := Int.mul_nonneg (by omega) hc1
    have k2 : 0 ≤ (m1 - x2) * c2 := Int.mul_nonneg (by omega) hc2
    have k3 : 0 ≤ (x3 + m1) * (-c3) := Int.mul_nonneg (by omega) (by omega)
    have k4 : 0 ≤ (x4 + m1) * (-c4) := Int.mul_nonneg (by omega) (by omega)
    have hXs : -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 =
        ((2 * m1 - 1) * (c1 + c2) + c2) -
        (((m1 - 1) - x1) * c1 + (m1 - x2) * c2 + (x3 + m1) * (-c3) + (x4 + m1) * (-c4)) := by
      rw [hvol, ← hU]; grind
    obtain ⟨he12, he2⟩ := core (by omega)
    have hUC : (2 * m1 - 1) * (c1 + c2) + c2 = Ceiling3D m1 m2 m3 := by rw [he12]; omega
    have z1' := small_prod_zero (show 0 ≤ (m1 - 1) - x1 by omega) (show 2 ≤ c1 by dsimp [B12] at he12; omega) (by omega)
    have z2' := small_prod_zero (show 0 ≤ m1 - x2 by omega) (show 2 ≤ c2 by
      have := Int.mul_le_mul (show (2:Int) ≤ m2 by omega) (show (2:Int) ≤ m3 by omega) (by omega) (by omega)
      have h4 : 4 * m2 * m3 = 4 * (m2 * m3) := by grind
      omega) (by omega)
    have z3' := small_prod_zero (show 0 ≤ x3 + m1 by omega) (show 2 ≤ -c3 by dsimp [B12] at he12; omega) (by omega)
    have z4' := small_prod_zero (show 0 ≤ x4 + m1 by omega) (show 2 ≤ -c4 by dsimp [B12] at he12; omega) (by omega)
    omega

theorem vol6_shifted_x1_gap {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int}
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4)
    (hx1l : -(m1 - 1) ≤ x1) (hx1r : x1 ≤ m1 - 1)
    (hy_sh : (-(m2 - 1) ≤ y1 ∧ y1 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y2 ∧ y2 ≤ m2 - 1) ∨
             (-(m2 - 1) ≤ y3 ∧ y3 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y4 ∧ y4 ≤ m2 - 1))
    (hz_sh : (-(m3 - 1) ≤ z1 ∧ z1 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z2 ∧ z2 ≤ m3 - 1) ∨
             (-(m3 - 1) ≤ z3 ∧ z3 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z4 ∧ z4 ≤ m3 - 1)) :
    (Ceiling3D m1 m2 m3 - 1 ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3) ∧
      (vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ -(Ceiling3D m1 m2 m3 - 1) → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) := by
  rcases hb1 with ⟨hx1l0, hx1r0, hy1l, hy1r, hz1l, hz1r⟩
  rcases hb2 with ⟨hx2l, hx2r, hy2l, hy2r, hz2l, hz2r⟩
  rcases hb3 with ⟨hx3l, hx3r, hy3l, hy3r, hz3l, hz3r⟩
  rcases hb4 with ⟨hx4l, hx4r, hy4l, hy4r, hz4l, hz4r⟩
  have hb1 : InBox3 m1 m2 m3 x1 y1 z1 := ⟨hx1l0, hx1r0, hy1l, hy1r, hz1l, hz1r⟩
  have hb2 : InBox3 m1 m2 m3 x2 y2 z2 := ⟨hx2l, hx2r, hy2l, hy2r, hz2l, hz2r⟩
  have hb3 : InBox3 m1 m2 m3 x3 y3 z3 := ⟨hx3l, hx3r, hy3l, hy3r, hz3l, hz3r⟩
  have hb4 : InBox3 m1 m2 m3 x4 y4 z4 := ⟨hx4l, hx4r, hy4l, hy4r, hz4l, hz4r⟩
  let c1 := triDet y2 z2 y3 z3 y4 z4
  let c2 := -triDet y1 z1 y3 z3 y4 z4
  let c3 := triDet y1 z1 y2 z2 y4 z4
  let c4 := -triDet y1 z1 y2 z2 y3 z3
  obtain ⟨hvol, hcsum, _, _, _⟩ := vol6_cofactor_expansion x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4
  change vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(x1 * c1 + x2 * c2 + x3 * c3 + x4 * c4) at hvol
  change c1 + c2 + c3 + c4 = 0 at hcsum
  have t1 := triDet_bound_and_eq (by omega) (by omega) hy2l hy2r hz2l hz2r hy3l hy3r hz3l hz3r hy4l hy4r hz4l hz4r
  have t2 := triDet_bound_and_eq (by omega) (by omega) hy1l hy1r hz1l hz1r hy3l hy3r hz3l hz3r hy4l hy4r hz4l hz4r
  have t3 := triDet_bound_and_eq (by omega) (by omega) hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r hy4l hy4r hz4l hz4r
  have t4 := triDet_bound_and_eq (by omega) (by omega) hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r hy3l hy3r hz3l hz3r
  have h8lt : 8 * m1 * m2 * m3 + 2 ≤ Ceiling3D m1 m2 m3 := by
    dsimp [Ceiling3D]
    have p1 := Int.mul_le_mul (show (3:Int) ≤ 2 * m1 - 1 by omega) (show (3:Int) ≤ 2 * m2 - 1 by omega) (by omega) (by omega)
    have p2 := Int.mul_le_mul p1 (show (3:Int) ≤ 2 * m3 - 1 by omega) (by omega) (by omega)
    omega
  -- Helper for 3+1 and 4+0 splits: any bound |x1*c1+x2*c2+x3*c3+x4*c4| ≤ 8*m1*m2*m3 closes immediately!
  have close8 : (-(8 * m1 * m2 * m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
                 vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ 8 * m1 * m2 * m3) →
      (Ceiling3D m1 m2 m3 - 1 ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3) ∧
      (vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ -(Ceiling3D m1 m2 m3 - 1) → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) := by
    intro ⟨hl, hu⟩; exact ⟨fun hh => by omega, fun hh => by omega⟩
  have hbound31 : ∀ (B : Int), B ≤ 4 * m2 * m3 →
      (-(m1 * (2 * B)) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
       vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ m1 * (2 * B)) →
      -(8 * m1 * m2 * m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
      vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ 8 * m1 * m2 * m3 := by
    intro B hB ⟨hl, hu⟩
    have h8b : 8 * m2 * m3 = 2 * (4 * m2 * m3) := by grind
    have hm' := Int.mul_le_mul_of_nonneg_left (show 2 * B ≤ 8 * m2 * m3 by omega) (show 0 ≤ m1 by omega)
    have h8 : m1 * (8 * m2 * m3) = 8 * m1 * m2 * m3 := by grind
    omega
  -- Helper: negate all z_i to flip all c_i signs
  have flip_z : (c1 ≤ 0 ∧ c2 ≤ 0 ∧ 0 ≤ c3 ∧ 0 ≤ c4) →
      (Ceiling3D m1 m2 m3 - 1 ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3) ∧
      (vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ -(Ceiling3D m1 m2 m3 - 1) → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) := by
    rintro ⟨s1, s2, s3, s4⟩
    have hv_neg : vol6 x1 y1 (-z1) x2 y2 (-z2) x3 y3 (-z3) x4 y4 (-z4) =
                  -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have hc1' : 0 ≤ triDet y2 (-z2) y3 (-z3) y4 (-z4) := by dsimp [triDet] at s1 ⊢; grind
    have hc2' : 0 ≤ -triDet y1 (-z1) y3 (-z3) y4 (-z4) := by dsimp [triDet] at s2 ⊢; grind
    have hc3' : triDet y1 (-z1) y2 (-z2) y4 (-z4) ≤ 0 := by dsimp [triDet] at s3 ⊢; grind
    have hc4' : -triDet y1 (-z1) y2 (-z2) y3 (-z3) ≤ 0 := by dsimp [triDet] at s4 ⊢; grind
    have h := vol6_shifted_22_gap hm1 hm2 hm3
      ⟨hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, by omega, by omega⟩
      ⟨hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1, by omega, by omega⟩
      ⟨hb3.1, hb3.2.1, hb3.2.2.1, hb3.2.2.2.1, by omega, by omega⟩
      ⟨hb4.1, hb4.2.1, hb4.2.2.1, hb4.2.2.2.1, by omega, by omega⟩
      hx1l hx1r hy_sh
      (by rcases hz_sh with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
      hc1' hc2' hc3' hc4'
    rw [hv_neg] at h
    exact ⟨fun hh => by have := h.2 (by omega); omega, fun hh => by have := h.1 (by omega); omega⟩
  -- Helper: swap v2 <-> v3 (note: swaps c2, c3 AND negates ALL c_i! So c1≥0,c3≥0,c2≤0,c4≤0 -> negated c' has c1'≤0,c2'≤0,c3'≥0,c4'≥0)
  have swap23 : ∀ (hc1' : 0 ≤ c1) (hc3' : 0 ≤ c3) (hc2' : c2 ≤ 0) (hc4' : c4 ≤ 0),
      (Ceiling3D m1 m2 m3 - 1 ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3) ∧
      (vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ -(Ceiling3D m1 m2 m3 - 1) → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) := by
    intro s1 s3 s2 s4
    -- Swap v2 <-> v3 AND negate z -> preserves all signs!
    have hv_eq : vol6 x1 y1 (-z1) x3 y3 (-z3) x2 y2 (-z2) x4 y4 (-z4) =
                 vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have p1 : 0 ≤ triDet y3 (-z3) y2 (-z2) y4 (-z4) := by dsimp [triDet] at s1 ⊢; grind
    have p2 : 0 ≤ -triDet y1 (-z1) y2 (-z2) y4 (-z4) := by dsimp [triDet] at s3 ⊢; grind
    have p3 : triDet y1 (-z1) y3 (-z3) y4 (-z4) ≤ 0 := by dsimp [triDet] at s2 ⊢; grind
    have p4 : -triDet y1 (-z1) y3 (-z3) y2 (-z2) ≤ 0 := by dsimp [triDet] at s4 ⊢; grind
    have h := vol6_shifted_22_gap hm1 hm2 hm3
      ⟨hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, by omega, by omega⟩
      ⟨hb3.1, hb3.2.1, hb3.2.2.1, hb3.2.2.2.1, by omega, by omega⟩
      ⟨hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1, by omega, by omega⟩
      ⟨hb4.1, hb4.2.1, hb4.2.2.1, hb4.2.2.2.1, by omega, by omega⟩
      hx1l hx1r
      (by rcases hy_sh with a | a | a | a
          · exact Or.inl a
          · exact Or.inr (Or.inr (Or.inl a))
          · exact Or.inr (Or.inl a)
          · exact Or.inr (Or.inr (Or.inr a)))
      (by rcases hz_sh with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
      p1 p2 p3 p4
    rw [hv_eq] at h
    exact h
  have swap24 : ∀ (hc1' : 0 ≤ c1) (hc4' : 0 ≤ c4) (hc2' : c2 ≤ 0) (hc3' : c3 ≤ 0),
      (Ceiling3D m1 m2 m3 - 1 ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3) ∧
      (vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ -(Ceiling3D m1 m2 m3 - 1) → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) := by
    intro s1 s4 s2 s3
    have hv_eq : vol6 x1 y1 (-z1) x4 y4 (-z4) x3 y3 (-z3) x2 y2 (-z2) =
                 vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have p1 : 0 ≤ triDet y4 (-z4) y3 (-z3) y2 (-z2) := by dsimp [triDet] at s1 ⊢; grind
    have p2 : 0 ≤ -triDet y1 (-z1) y3 (-z3) y2 (-z2) := by dsimp [triDet] at s4 ⊢; grind
    have p3 : triDet y1 (-z1) y4 (-z4) y2 (-z2) ≤ 0 := by dsimp [triDet] at s3 ⊢; grind
    have p4 : -triDet y1 (-z1) y4 (-z4) y3 (-z3) ≤ 0 := by dsimp [triDet] at s2 ⊢; grind
    have h := vol6_shifted_22_gap hm1 hm2 hm3
      ⟨hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1, by omega, by omega⟩
      ⟨hb4.1, hb4.2.1, hb4.2.2.1, hb4.2.2.2.1, by omega, by omega⟩
      ⟨hb3.1, hb3.2.1, hb3.2.2.1, hb3.2.2.2.1, by omega, by omega⟩
      ⟨hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1, by omega, by omega⟩
      hx1l hx1r
      (by rcases hy_sh with a | a | a | a
          · exact Or.inl a
          · exact Or.inr (Or.inr (Or.inr a))
          · exact Or.inr (Or.inr (Or.inl a))
          · exact Or.inr (Or.inl a))
      (by rcases hz_sh with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩))
      p1 p2 p3 p4
    rw [hv_eq] at h
    exact h
  -- Helper for 3+1 sign splits: |x1*c1+x2*c2+x3*c3+x4*c4| ≤ m1*(|c1|+|c2|+|c3|+|c4|)
  have x_abs : ∀ (x c : Int), -m1 ≤ x → x ≤ m1 →
      (0 ≤ c → -(m1 * c) ≤ x * c ∧ x * c ≤ m1 * c) ∧
      (c ≤ 0 → -(m1 * (-c)) ≤ x * c ∧ x * c ≤ m1 * (-c)) := by
    intro x c hl hr
    constructor
    · intro hc; have p1 := Int.mul_le_mul_of_nonneg_right hr hc; have p2 := Int.mul_le_mul_of_nonneg_right hl hc; grind
    · intro hc; have p1 := Int.mul_le_mul_of_nonneg_right hr (show 0 ≤ -c by omega)
      have p2 := Int.mul_le_mul_of_nonneg_right hl (show 0 ≤ -c by omega); grind
  have b1 := x_abs x1 c1 hb1.1 hb1.2.1
  have b2 := x_abs x2 c2 hb2.1 hb2.2.1
  have b3 := x_abs x3 c3 hb3.1 hb3.2.1
  have b4 := x_abs x4 c4 hb4.1 hb4.2.1
  by_cases s1 : 0 ≤ c1 <;> by_cases s2 : 0 ≤ c2 <;> by_cases s3 : 0 ≤ c3 <;> by_cases s4 : 0 ≤ c4
  · -- all ≥ 0 => all 0
    apply close8; have : c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by omega
    have h0 : vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = 0 := by grind
    have hpos : 0 < m1 * m2 * m3 := Int.mul_pos (Int.mul_pos (show 0 < m1 by omega) (show 0 < m2 by omega)) (show 0 < m3 by omega)
    have h8p : 8 * m1 * m2 * m3 = 8 * (m1 * m2 * m3) := by grind
    omega
  · -- c4 < 0, others ≥ 0 (3+1)
    apply close8; apply hbound31 (-c4) (by omega)
    have := b1.1 s1; have := b2.1 s2; have := b3.1 s3; have := b4.2 (by omega)
    have hd : m1 * c1 + m1 * c2 + m1 * c3 + m1 * (-c4) = m1 * (2 * (-c4)) := by grind
    omega
  · -- c3 < 0, others ≥ 0 (3+1)
    apply close8; apply hbound31 (-c3) (by omega)
    have := b1.1 s1; have := b2.1 s2; have := b3.2 (by omega); have := b4.1 s4
    have hd : m1 * c1 + m1 * c2 + m1 * (-c3) + m1 * c4 = m1 * (2 * (-c3)) := by grind
    omega
  · -- c1≥0, c2≥0, c3<0, c4<0 (2+2)
    exact vol6_shifted_22_gap hm1 hm2 hm3 hb1 hb2 hb3 hb4 hx1l hx1r hy_sh hz_sh s1 s2 (by omega) (by omega)
  · -- c2 < 0, others ≥ 0 (3+1)
    apply close8; apply hbound31 (-c2) (by omega)
    have := b1.1 s1; have := b2.2 (by omega); have := b3.1 s3; have := b4.1 s4
    have hd : m1 * c1 + m1 * (-c2) + m1 * c3 + m1 * c4 = m1 * (2 * (-c2)) := by grind
    omega
  · -- c1≥0, c3≥0, c2<0, c4<0 (2+2 via swap23)
    exact swap23 s1 s3 (by omega) (by omega)
  · -- c1≥0, c4≥0, c2<0, c3<0 (2+2 via swap24)
    exact swap24 s1 s4 (by omega) (by omega)
  · -- c1 ≥ 0, others < 0 (3+1)
    apply close8; apply hbound31 c1 (by omega)
    have := b1.1 s1; have := b2.2 (by omega); have := b3.2 (by omega); have := b4.2 (by omega)
    have hd : m1 * c1 + m1 * (-c2) + m1 * (-c3) + m1 * (-c4) = m1 * (2 * c1) := by grind
    omega
  · -- c1 < 0, others ≥ 0 (3+1)
    apply close8; apply hbound31 (-c1) (by omega)
    have := b1.2 (by omega); have := b2.1 s2; have := b3.1 s3; have := b4.1 s4
    have hd : m1 * (-c1) + m1 * c2 + m1 * c3 + m1 * c4 = m1 * (2 * (-c1)) := by grind
    omega
  · -- c1<0, c4<0, c2≥0, c3≥0 (2+2 via swap24 + flip_z)
    have hv_eq : vol6 x1 y1 z1 x4 y4 z4 x3 y3 z3 x2 y2 z2 =
                 -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have p1 : 0 ≤ triDet y4 z4 y3 z3 y2 z2 := by dsimp [triDet] at s1 ⊢; grind
    have p2 : 0 ≤ -triDet y1 z1 y3 z3 y2 z2 := by dsimp [triDet] at s4 ⊢; grind
    have p3 : triDet y1 z1 y4 z4 y2 z2 ≤ 0 := by dsimp [triDet] at s3 ⊢; grind
    have p4 : -triDet y1 z1 y4 z4 y3 z3 ≤ 0 := by dsimp [triDet] at s2 ⊢; grind
    have h := vol6_shifted_22_gap hm1 hm2 hm3 hb1 hb4 hb3 hb2 hx1l hx1r
      (by rcases hy_sh with a | a | a | a
          · exact Or.inl a
          · exact Or.inr (Or.inr (Or.inr a))
          · exact Or.inr (Or.inr (Or.inl a))
          · exact Or.inr (Or.inl a))
      (by rcases hz_sh with a | a | a | a
          · exact Or.inl a
          · exact Or.inr (Or.inr (Or.inr a))
          · exact Or.inr (Or.inr (Or.inl a))
          · exact Or.inr (Or.inl a))
      p1 p2 p3 p4
    rw [hv_eq] at h
    exact ⟨fun hh => by have := h.2 (by omega); omega, fun hh => by have := h.1 (by omega); omega⟩
  · -- c1<0, c3<0, c2≥0, c4≥0 (2+2 via swap23 without flip_z)
    have hv_eq : vol6 x1 y1 z1 x3 y3 z3 x2 y2 z2 x4 y4 z4 =
                 -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have p1 : 0 ≤ triDet y3 z3 y2 z2 y4 z4 := by dsimp [triDet] at s1 ⊢; grind
    have p2 : 0 ≤ -triDet y1 z1 y2 z2 y4 z4 := by dsimp [triDet] at s3 ⊢; grind
    have p3 : triDet y1 z1 y3 z3 y4 z4 ≤ 0 := by dsimp [triDet] at s2 ⊢; grind
    have p4 : -triDet y1 z1 y3 z3 y2 z2 ≤ 0 := by dsimp [triDet] at s4 ⊢; grind
    have h := vol6_shifted_22_gap hm1 hm2 hm3 hb1 hb3 hb2 hb4 hx1l hx1r
      (by rcases hy_sh with a | a | a | a
          · exact Or.inl a
          · exact Or.inr (Or.inr (Or.inl a))
          · exact Or.inr (Or.inl a)
          · exact Or.inr (Or.inr (Or.inr a)))
      (by rcases hz_sh with a | a | a | a
          · exact Or.inl a
          · exact Or.inr (Or.inr (Or.inl a))
          · exact Or.inr (Or.inl a)
          · exact Or.inr (Or.inr (Or.inr a)))
      p1 p2 p3 p4
    rw [hv_eq] at h
    exact ⟨fun hh => by have := h.2 (by omega); omega, fun hh => by have := h.1 (by omega); omega⟩
  · -- c2 ≥ 0, others < 0 (3+1)
    apply close8; apply hbound31 c2 (by omega)
    have := b1.2 (by omega); have := b2.1 s2; have := b3.2 (by omega); have := b4.2 (by omega)
    have hd : m1 * (-c1) + m1 * c2 + m1 * (-c3) + m1 * (-c4) = m1 * (2 * c2) := by grind
    omega
  · -- c1<0, c2<0, c3≥0, c4≥0 (2+2 via flip_z)
    exact flip_z ⟨by omega, by omega, s3, s4⟩
  · -- c3 ≥ 0, others < 0 (3+1)
    apply close8; apply hbound31 c3 (by omega)
    have := b1.2 (by omega); have := b2.2 (by omega); have := b3.1 s3; have := b4.2 (by omega)
    have hd : m1 * (-c1) + m1 * (-c2) + m1 * c3 + m1 * (-c4) = m1 * (2 * c3) := by grind
    omega
  · -- c4 ≥ 0, others < 0 (3+1)
    apply close8; apply hbound31 c4 (by omega)
    have := b1.2 (by omega); have := b2.2 (by omega); have := b3.2 (by omega); have := b4.1 s4
    have hd : m1 * (-c1) + m1 * (-c2) + m1 * (-c3) + m1 * c4 = m1 * (2 * c4) := by grind
    omega
  · -- all < 0: impossible since sum = 0
    omega

/-- Full shifted ceiling theorem (any vertex may hold the x-shift). -/
theorem vol6_shifted_gap {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int}
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4)
    (hx_sh : (-(m1 - 1) ≤ x1 ∧ x1 ≤ m1 - 1) ∨ (-(m1 - 1) ≤ x2 ∧ x2 ≤ m1 - 1) ∨
             (-(m1 - 1) ≤ x3 ∧ x3 ≤ m1 - 1) ∨ (-(m1 - 1) ≤ x4 ∧ x4 ≤ m1 - 1))
    (hy_sh : (-(m2 - 1) ≤ y1 ∧ y1 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y2 ∧ y2 ≤ m2 - 1) ∨
             (-(m2 - 1) ≤ y3 ∧ y3 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y4 ∧ y4 ≤ m2 - 1))
    (hz_sh : (-(m3 - 1) ≤ z1 ∧ z1 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z2 ∧ z2 ≤ m3 - 1) ∨
             (-(m3 - 1) ≤ z3 ∧ z3 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z4 ∧ z4 ≤ m3 - 1)) :
    (Ceiling3D m1 m2 m3 - 1 ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3) ∧
      (vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ -(Ceiling3D m1 m2 m3 - 1) → vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) := by
  rcases hx_sh with ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact vol6_shifted_x1_gap hm1 hm2 hm3 hb1 hb2 hb3 hb4 hl hr hy_sh hz_sh
  · have hv : vol6 x2 y2 z2 x1 y1 z1 x3 y3 z3 x4 y4 z4 =
              -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have h := vol6_shifted_x1_gap hm1 hm2 hm3 hb2 hb1 hb3 hb4 hl hr
      (by rcases hy_sh with a | a | a | a; exact Or.inr (Or.inl a); exact Or.inl a; exact Or.inr (Or.inr (Or.inl a)); exact Or.inr (Or.inr (Or.inr a)))
      (by rcases hz_sh with a | a | a | a; exact Or.inr (Or.inl a); exact Or.inl a; exact Or.inr (Or.inr (Or.inl a)); exact Or.inr (Or.inr (Or.inr a)))
    rw [hv] at h
    exact ⟨fun hh => by have := h.2 (by omega); omega, fun hh => by have := h.1 (by omega); omega⟩
  · have hv : vol6 x3 y3 z3 x2 y2 z2 x1 y1 z1 x4 y4 z4 =
              -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have h := vol6_shifted_x1_gap hm1 hm2 hm3 hb3 hb2 hb1 hb4 hl hr
      (by rcases hy_sh with a | a | a | a; exact Or.inr (Or.inr (Or.inl a)); exact Or.inr (Or.inl a); exact Or.inl a; exact Or.inr (Or.inr (Or.inr a)))
      (by rcases hz_sh with a | a | a | a; exact Or.inr (Or.inr (Or.inl a)); exact Or.inr (Or.inl a); exact Or.inl a; exact Or.inr (Or.inr (Or.inr a)))
    rw [hv] at h
    exact ⟨fun hh => by have := h.2 (by omega); omega, fun hh => by have := h.1 (by omega); omega⟩
  · have hv : vol6 x4 y4 z4 x2 y2 z2 x3 y3 z3 x1 y1 z1 =
              -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have h := vol6_shifted_x1_gap hm1 hm2 hm3 hb4 hb2 hb3 hb1 hl hr
      (by rcases hy_sh with a | a | a | a; exact Or.inr (Or.inr (Or.inr a)); exact Or.inr (Or.inl a); exact Or.inr (Or.inr (Or.inl a)); exact Or.inl a)
      (by rcases hz_sh with a | a | a | a; exact Or.inr (Or.inr (Or.inr a)); exact Or.inr (Or.inl a); exact Or.inr (Or.inr (Or.inl a)); exact Or.inl a)
    rw [hv] at h
    exact ⟨fun hh => by have := h.2 (by omega); omega, fun hh => by have := h.1 (by omega); omega⟩



theorem four_m2m3_gap {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3) :
    4 * m2 * m3 + 2 ≤ Ceiling3D m1 m2 m3 := by
  dsimp [Ceiling3D]
  have hm23 : 0 ≤ m2 * m3 := Int.mul_nonneg (by omega) (by omega)
  have p1 : 2 * m2 ≤ m1 * m2 := Int.mul_le_mul_of_nonneg_right hm1 (by omega)
  have p2 : 2 * m2 * m3 ≤ m1 * m2 * m3 := Int.mul_le_mul_of_nonneg_right p1 (by omega)
  have q1 := Int.mul_le_mul (show (3:Int) ≤ 2 * m1 - 1 by omega) (show (3:Int) ≤ 2 * m2 - 1 by omega) (by omega) (by omega)
  have q2 := Int.mul_le_mul q1 (show (3:Int) ≤ 2 * m3 - 1 by omega) (by omega) (by omega)
  have h8 : 8 * m1 * m2 * m3 = 8 * (m1 * m2 * m3) := by grind
  have h2 : 2 * m2 * m3 = 2 * (m2 * m3) := by grind
  have h4 : 4 * m2 * m3 = 4 * (m2 * m3) := by grind
  omega

theorem four_m3_gap {m1 m2 m3 : Int} (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3) :
    4 * m3 + 2 ≤ Ceiling3D m1 m2 m3 := by
  have h4 := four_m2m3_gap hm1 hm2 hm3
  have p : 2 * m3 ≤ m2 * m3 := Int.mul_le_mul_of_nonneg_right (show 2 ≤ m2 by omega) (by omega)
  have h4' : 4 * m2 * m3 = 4 * (m2 * m3) := by grind
  omega

theorem min2_3d_gap {m1 m2 m3 x1 y1 z1 x2 y2 z2 a1 a2 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (ha1 : 0 < a1) (ha2 : 0 < a2)
    (hz : a1 * x1 + a2 * x2 = 0 ∧ a1 * y1 + a2 * y2 = 0 ∧ a1 * z1 + a2 * z2 = 0)
    (hmin : ∀ b1 b2 : Int, 0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 < b1 + b2 →
      b1 * x1 + b2 * x2 = 0 → b1 * y1 + b2 * y2 = 0 → b1 * z1 + b2 * z2 = 0 →
      b1 = a1 ∧ b2 = a2) :
    a1 + a2 ≤ Ceiling3D m1 m2 m3 - 2 := by
  rcases hb1 with ⟨bx1l, bx1r, by1l, by1r, bz1l, bz1r⟩
  rcases hb2 with ⟨bx2l, bx2r, by2l, by2r, bz2l, bz2r⟩
  have hlt := four_m3_gap hm1 hm2 hm3
  have hg1 : Int.gcd a1 a2 = 1 := by
    let g := Int.gcd a1 a2
    obtain ⟨c1, hc1⟩ := Int.gcd_dvd_left a1 a2
    obtain ⟨c2, hc2⟩ := Int.gcd_dvd_right a1 a2
    have hc1' : a1 = (g : Int) * c1 := hc1
    have hc2' : a2 = (g : Int) * c2 := hc2
    have hg_pos : 0 < (g : Int) := by
      have hne : g ≠ 0 := by intro h0; rw [h0] at hc1'; omega
      dsimp [g]; omega
    have hc1_pos : 0 < c1 := Int.pos_of_mul_pos_right (show 0 < (g : Int) * c1 by omega) hg_pos
    have hc2_pos : 0 < c2 := Int.pos_of_mul_pos_right (show 0 < (g : Int) * c2 by omega) hg_pos
    have hc1_le : c1 ≤ a1 := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (g : Int) by omega) (show 0 ≤ c1 by omega); omega
    have hc2_le : c2 ≤ a2 := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ (g : Int) by omega) (show 0 ≤ c2 by omega); omega
    have hzx : c1 * x1 + c2 * x2 = 0 := by
      rcases Int.mul_eq_zero.1 (show (g : Int) * (c1 * x1 + c2 * x2) = 0 by clear hmin; grind) with h | h <;> omega
    have hzy : c1 * y1 + c2 * y2 = 0 := by
      rcases Int.mul_eq_zero.1 (show (g : Int) * (c1 * y1 + c2 * y2) = 0 by clear hmin; grind) with h | h <;> omega
    have hzz : c1 * z1 + c2 * z2 = 0 := by
      rcases Int.mul_eq_zero.1 (show (g : Int) * (c1 * z1 + c2 * z2) = 0 by clear hmin; grind) with h | h <;> omega
    have heq := hmin c1 c2 (by omega) hc1_le (by omega) hc2_le (by omega) hzx hzy hzz
    have : (g : Int) * c1 = 1 * c1 := by omega
    have : ((g : Int) - 1) * c1 = 0 := by clear hmin; grind
    rcases Int.mul_eq_zero.1 this with h | h <;> omega
  obtain ⟨u, v, huv⟩ := (int_gcd_eq_one_iff a1 a2).1 hg1
  have bound_coord : ∀ c1 c2 : Int, -m3 ≤ c1 → c1 ≤ m3 → -m3 ≤ c2 → c2 ≤ m3 → c1 ≠ 0 →
      a1 * c1 + a2 * c2 = 0 → a1 + a2 ≤ 2 * m3 := by
    intro c1 c2 hc1l hc1r hc2l hc2r hc1ne hsum
    have hc2ne : c2 ≠ 0 := by
      intro h0; rw [h0, Int.mul_zero] at hsum
      rcases Int.mul_eq_zero.1 (show a1 * c1 = 0 by omega) with h | h <;> omega
    have hd1 : a1 ∣ c2 := int_dvd_of_dvd_mul_coprime (a := a2) ⟨v, u, by omega⟩ ⟨-c1, by clear hmin; grind⟩
    have hd2 : a2 ∣ c1 := int_dvd_of_dvd_mul_coprime (a := a1) ⟨u, v, by omega⟩ ⟨-c2, by clear hmin; grind⟩
    have ha1_le : a1 ≤ m3 := by
      by_cases hp : 0 < c2
      · have := Int.le_of_dvd hp hd1; omega
      · have := Int.le_of_dvd (show 0 < -c2 by omega) (Int.dvd_neg.2 hd1); omega
    have ha2_le : a2 ≤ m3 := by
      by_cases hp : 0 < c1
      · have := Int.le_of_dvd hp hd2; omega
      · have := Int.le_of_dvd (show 0 < -c1 by omega) (Int.dvd_neg.2 hd2); omega
    omega
  have hnz1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0 := by
    by_cases hx : x1 = 0
    · by_cases hy : y1 = 0
      · by_cases hz' : z1 = 0
        · exfalso
          have := hmin 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp [hx]) (by simp [hy]) (by simp [hz'])
          omega
        · exact Or.inr (Or.inr hz')
      · exact Or.inr (Or.inl hy)
    · exact Or.inl hx
  rcases hnz1 with hx1 | hy1 | hz1
  · have := bound_coord x1 x2 (by omega) (by omega) (by omega) (by omega) hx1 hz.1; omega
  · have := bound_coord y1 y2 (by omega) (by omega) (by omega) (by omega) hy1 hz.2.1; omega
  · have := bound_coord z1 z2 (by omega) (by omega) (by omega) (by omega) hz1 hz.2.2; omega

theorem min3_3d_gap {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 a1 a2 a3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2) (hb3 : InBox3 m1 m2 m3 x3 y3 z3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hz : a1 * x1 + a2 * x2 + a3 * x3 = 0 ∧ a1 * y1 + a2 * y2 + a3 * y3 = 0 ∧ a1 * z1 + a2 * z2 + a3 * z3 = 0)
    (hmin : ∀ b1 b2 b3 : Int, 0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 → 0 < b1 + b2 + b3 →
      b1 * x1 + b2 * x2 + b3 * x3 = 0 → b1 * y1 + b2 * y2 + b3 * y3 = 0 → b1 * z1 + b2 * z2 + b3 * z3 = 0 →
      b1 = a1 ∧ b2 = a2 ∧ b3 = a3) :
    a1 + a2 + a3 ≤ Ceiling3D m1 m2 m3 - 2 := by
  have h4lt := four_m2m3_gap hm1 hm2 hm3
  have h2lt := four_m3_gap hm1 hm2 hm3
  by_cases hyz : y1 * z2 - z1 * y2 ≠ 0
  · have := min3_3d_proj_bound (by omega) hm3 hb1 hb2 hb3 ha1 ha2 ha3 hz hmin hyz; omega
  · by_cases hxz : x1 * z2 - z1 * x2 ≠ 0
    · have := min3_3d_proj_bound (m1 := m2) (m2 := m1) (m3 := m3) hm1 (by omega)
        ⟨hb1.2.2.1, hb1.2.2.2.1, hb1.1, hb1.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
        ⟨hb2.2.2.1, hb2.2.2.2.1, hb2.1, hb2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2⟩
        ⟨hb3.2.2.1, hb3.2.2.2.1, hb3.1, hb3.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2⟩
        ha1 ha2 ha3 ⟨hz.2.1, hz.1, hz.2.2⟩
        (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hby hbx hbz => hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx hby hbz) hxz
      have p : m1 * m3 ≤ m2 * m3 := Int.mul_le_mul_of_nonneg_right hm2 (by omega)
      have h4a : 4 * m1 * m3 = 4 * (m1 * m3) := by clear hmin; grind
      have h4b : 4 * m2 * m3 = 4 * (m2 * m3) := by clear hmin; grind
      omega
    · by_cases hxy : x1 * y2 - y1 * x2 ≠ 0
      · have := min3_3d_proj_bound (m1 := m3) (m2 := m1) (m3 := m2) hm1 hm2
          ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2, hb1.1, hb1.2.1, hb1.2.2.1, hb1.2.2.2.1⟩
          ⟨hb2.2.2.2.2.1, hb2.2.2.2.2.2, hb2.1, hb2.2.1, hb2.2.2.1, hb2.2.2.2.1⟩
          ⟨hb3.2.2.2.2.1, hb3.2.2.2.2.2, hb3.1, hb3.2.1, hb3.2.2.1, hb3.2.2.2.1⟩
          ha1 ha2 ha3 ⟨hz.2.2, hz.1, hz.2.1⟩
          (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbz hbx hby => hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx hby hbz) hxy
        have p1 : m1 * m2 ≤ m2 * m2 := Int.mul_le_mul_of_nonneg_right hm2 (by omega)
        have p2 : m2 * m2 ≤ m2 * m3 := Int.mul_le_mul_of_nonneg_left hm3 (by omega)
        have h4a : 4 * m1 * m2 = 4 * (m1 * m2) := by clear hmin; grind
        have h4b : 4 * m2 * m3 = 4 * (m2 * m3) := by clear hmin; grind
        omega
      · -- Rank 1 (collinear): apply min1D_bound!
        rcases hb1 with ⟨bx1l, bx1r, by1l, by1r, bz1l, bz1r⟩
        rcases hb2 with ⟨bx2l, bx2r, by2l, by2r, bz2l, bz2r⟩
        rcases hb3 with ⟨bx3l, bx3r, by3l, by3r, bz3l, bz3r⟩
        have e12 : y1 * z2 - z1 * y2 = 0 ∧ x1 * z2 - z1 * x2 = 0 ∧ x1 * y2 - y1 * x2 = 0 := by omega
        have e13 : y1 * z3 - z1 * y3 = 0 ∧ x1 * z3 - z1 * x3 = 0 ∧ x1 * y3 - y1 * x3 = 0 := by
          refine ⟨?_, ?_, ?_⟩
          · rcases Int.mul_eq_zero.1 (show a3 * (y1 * z3 - z1 * y3) = 0 by clear hmin; grind) with h | h <;> omega
          · rcases Int.mul_eq_zero.1 (show a3 * (x1 * z3 - z1 * x3) = 0 by clear hmin; grind) with h | h <;> omega
          · rcases Int.mul_eq_zero.1 (show a3 * (x1 * y3 - y1 * x3) = 0 by clear hmin; grind) with h | h <;> omega
        have hnz : ∀ (x y z : Int), (x, y, z) ≠ (0, 0, 0) → x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
          intro x y z hne
          by_cases hx : x = 0
          · by_cases hy : y = 0
            · by_cases hz' : z = 0
              · exact False.elim (hne (mk3_eq hx hy hz'))
              · exact Or.inr (Or.inr hz')
            · exact Or.inr (Or.inl hy)
          · exact Or.inl hx
        have hnz1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0 := hnz x1 y1 z1 (by
          intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
          have := hmin 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp [h1.1]) (by simp [h2.1]) (by simp [h2.2]); omega)
        have hnz2 : x2 ≠ 0 ∨ y2 ≠ 0 ∨ z2 ≠ 0 := hnz x2 y2 z2 (by
          intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
          have := hmin 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp [h1.1]) (by simp [h2.1]) (by simp [h2.2]); omega)
        have hnz3 : x3 ≠ 0 ∨ y3 ≠ 0 ∨ z3 ≠ 0 := hnz x3 y3 z3 (by
          intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
          have := hmin 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp [h1.1]) (by simp [h2.1]) (by simp [h2.2]); omega)
        rcases hnz1 with hx1 | hy1 | hz1
        · have hx2 : x2 ≠ 0 := by
            intro h0; rw [h0] at e12
            have hy2 : y2 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * y2 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            have hz2 : z2 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * z2 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            rcases hnz2 with h | h | h <;> contradiction
          have hx3 : x3 ≠ 0 := by
            intro h0; rw [h0] at e13
            have hy3 : y3 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * y3 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            have hz3 : z3 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * z3 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            rcases hnz3 with h | h | h <;> contradiction
          have h1d := min1D_bound (M := m3) (by omega) (by omega) hx1 (by omega) (by omega) hx2
            (by omega) (by omega) hx3 ha1 ha2 ha3 hz.1
            (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx => by
              have hby : b1 * y1 + b2 * y2 + b3 * y3 = 0 := by
                rcases Int.mul_eq_zero.1 (show x1 * (b1 * y1 + b2 * y2 + b3 * y3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hx1 h)
                · exact h
              have hbz : b1 * z1 + b2 * z2 + b3 * z3 = 0 := by
                rcases Int.mul_eq_zero.1 (show x1 * (b1 * z1 + b2 * z2 + b3 * z3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hx1 h)
                · exact h
              exact hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx hby hbz)
          omega
        · have hy2 : y2 ≠ 0 := by
            intro h0; rw [h0] at e12
            have hx2 : x2 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * x2 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            have hz2 : z2 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * z2 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            rcases hnz2 with h | h | h <;> contradiction
          have hy3 : y3 ≠ 0 := by
            intro h0; rw [h0] at e13
            have hx3 : x3 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * x3 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            have hz3 : z3 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * z3 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            rcases hnz3 with h | h | h <;> contradiction
          have h1d := min1D_bound (M := m3) (by omega) (by omega) hy1 (by omega) (by omega) hy2
            (by omega) (by omega) hy3 ha1 ha2 ha3 hz.2.1
            (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hby => by
              have hbx : b1 * x1 + b2 * x2 + b3 * x3 = 0 := by
                rcases Int.mul_eq_zero.1 (show y1 * (b1 * x1 + b2 * x2 + b3 * x3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hy1 h)
                · exact h
              have hbz : b1 * z1 + b2 * z2 + b3 * z3 = 0 := by
                rcases Int.mul_eq_zero.1 (show y1 * (b1 * z1 + b2 * z2 + b3 * z3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hy1 h)
                · exact h
              exact hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx hby hbz)
          omega
        · have hz2 : z2 ≠ 0 := by
            intro h0; rw [h0] at e12
            have hx2 : x2 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * x2 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            have hy2 : y2 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * y2 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            rcases hnz2 with h | h | h <;> contradiction
          have hz3 : z3 ≠ 0 := by
            intro h0; rw [h0] at e13
            have hx3 : x3 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * x3 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            have hy3 : y3 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * y3 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            rcases hnz3 with h | h | h <;> contradiction
          have h1d := min1D_bound (M := m3) (by omega) (by omega) hz1 (by omega) (by omega) hz2
            (by omega) (by omega) hz3 ha1 ha2 ha3 hz.2.2
            (fun b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbz => by
              have hbx : b1 * x1 + b2 * x2 + b3 * x3 = 0 := by
                rcases Int.mul_eq_zero.1 (show z1 * (b1 * x1 + b2 * x2 + b3 * x3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hz1 h)
                · exact h
              have hby : b1 * y1 + b2 * y2 + b3 * y3 = 0 := by
                rcases Int.mul_eq_zero.1 (show z1 * (b1 * y1 + b2 * y2 + b3 * y3) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hz1 h)
                · exact h
              exact hmin b1 b2 b3 h1 h2 h3 h4 h5 h6 hp hbx hby hbz)
          omega


theorem proj_yz_gap {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int}
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4)
    (hne12 : (x1, y1, z1) ≠ (x2, y2, z2)) (hne13 : (x1, y1, z1) ≠ (x3, y3, z3)) (hne14 : (x1, y1, z1) ≠ (x4, y4, z4))
    (hne23 : (x2, y2, z2) ≠ (x3, y3, z3)) (hne24 : (x2, y2, z2) ≠ (x4, y4, z4)) (hne34 : (x3, y3, z3) ≠ (x4, y4, z4))
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hz : ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hmin : Minimal4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hdet3 : det3 x1 y1 z1 x2 y2 z2 x3 y3 z3 = 0)
    (hdet4 : det3 x1 y1 z1 x2 y2 z2 x4 y4 z4 = 0)
    (hyz : y1 * z2 - z1 * y2 ≠ 0) :
    a1 + a2 + a3 + a4 ≤ Ceiling3D m1 m2 m3 - 2 := by
  let d := y1 * z2 - z1 * y2
  let cy := x1 * z2 - z1 * x2
  let cz := y1 * x2 - x1 * y2
  have hlin1 : d * x1 = cy * y1 + cz * z1 := by dsimp [d, cy, cz]; clear hmin; grind
  have hlin2 : d * x2 = cy * y2 + cz * z2 := by dsimp [d, cy, cz]; clear hmin; grind
  have hlin3 : d * x3 = cy * y3 + cz * z3 := by dsimp [d, cy, cz, det3] at hdet3 ⊢; clear hmin; grind
  have hlin4 : d * x4 = cy * y4 + cz * z4 := by dsimp [d, cy, cz, det3] at hdet4 ⊢; clear hmin; grind
  have inj : ∀ (xa ya za xb yb zb : Int),
      d * xa = cy * ya + cz * za → d * xb = cy * yb + cz * zb →
      (xa, ya, za) ≠ (xb, yb, zb) → (ya, za) ≠ (yb, zb) := by
    intro xa ya za xb yb zb ha hb hne heq
    have hy : ya = yb := congrArg Prod.fst heq
    have hz' : za = zb := congrArg Prod.snd heq
    have hx : xa = xb := by
      have h0 : d * (xa - xb) = 0 := by rw [Int.mul_sub, ha, hb, hy, hz']; omega
      rcases Int.mul_eq_zero.1 h0 with h | h
      · exact False.elim (hyz h)
      · omega
    exact hne (mk3_eq hx hy hz')
  have h2d : MinZeroSum4_2D m2 m3 (a1 + a2 + a3 + a4) := by
    refine ⟨y1, z1, y2, z2, y3, z3, y4, z4, a1, a2, a3, a4,
      ⟨hb1.2.2.1, hb1.2.2.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩,
      ⟨hb2.2.2.1, hb2.2.2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2⟩,
      ⟨hb3.2.2.1, hb3.2.2.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2⟩,
      ⟨hb4.2.2.1, hb4.2.2.2.1, hb4.2.2.2.2.1, hb4.2.2.2.2.2⟩,
      inj _ _ _ _ _ _ hlin1 hlin2 hne12, inj _ _ _ _ _ _ hlin1 hlin3 hne13,
      inj _ _ _ _ _ _ hlin1 hlin4 hne14, inj _ _ _ _ _ _ hlin2 hlin3 hne23,
      inj _ _ _ _ _ _ hlin2 hlin4 hne24, inj _ _ _ _ _ _ hlin3 hlin4 hne34,
      ha1, ha2, ha3, ha4, rfl, ⟨hz.2.1, hz.2.2⟩, ?_⟩
    intro b1 b2 b3 b4 h1l h1r h2l h2r h3l h3r h4l h4r hp ⟨hby, hbz⟩
    have hbx : b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4 = 0 := by
      have h0 : d * (b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4) = 0 := by
        have h1 : d * (b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4) =
          b1 * (d * x1) + b2 * (d * x2) + b3 * (d * x3) + b4 * (d * x4) := by clear hmin; grind
        rw [h1, hlin1, hlin2, hlin3, hlin4]
        clear hmin; grind
      rcases Int.mul_eq_zero.1 h0 with h | h
      · exact False.elim (hyz h)
      · exact h
    exact hmin b1 b2 b3 b4 h1l h1r h2l h2r h3l h3r h4l h4r hp ⟨hbx, hby, hbz⟩
  have hle := minZeroSum4_2d_le_4mn_sub_2 hm2 hm3 h2d
  have hceil : 4 * m2 * m3 < Ceiling3D m1 m2 m3 := by
    dsimp [Ceiling3D]
    have p1 := Int.mul_pos (show 0 < m2 by omega) (show 0 < m3 by omega)
    have p2 := Int.mul_le_mul_of_nonneg_right hm1 (show 0 ≤ m2 * m3 by omega)
    have p3 := Int.mul_pos (Int.mul_pos (show 0 < 2 * m1 - 1 by omega) (show 0 < 2 * m2 - 1 by omega)) (show 0 < 2 * m3 - 1 by omega)
    have h8 : 8 * m1 * m2 * m3 = 8 * (m1 * (m2 * m3)) := by clear hmin; grind
    have h4 : 4 * m2 * m3 = 4 * (m2 * m3) := by clear hmin; grind
    omega
  omega

theorem rank_le2_3d_min4_gap {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4)
    (hne12 : (x1, y1, z1) ≠ (x2, y2, z2)) (hne13 : (x1, y1, z1) ≠ (x3, y3, z3)) (hne14 : (x1, y1, z1) ≠ (x4, y4, z4))
    (hne23 : (x2, y2, z2) ≠ (x3, y3, z3)) (hne24 : (x2, y2, z2) ≠ (x4, y4, z4)) (hne34 : (x3, y3, z3) ≠ (x4, y4, z4))
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hz : ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hmin : Minimal4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hdet : det3 x1 y1 z1 x2 y2 z2 x3 y3 z3 = 0) :
    a1 + a2 + a3 + a4 ≤ Ceiling3D m1 m2 m3 - 2 := by
  obtain ⟨hp1, hp2, hp3⟩ := cramer4_3d_prop hz
  have hdet4 : det3 x1 y1 z1 x2 y2 z2 x4 y4 z4 = 0 := by
    rw [hdet] at hp3; simp at hp3
    rcases Int.mul_eq_zero.1 hp3 with h | h <;> omega
  -- Helper: given ANY pair (v1, v_j) with nonzero cross-product in one of (y,z), (x,z), (x,y), close!
  have close_pair12 : (y1 * z2 - z1 * y2 ≠ 0 ∨ x1 * z2 - z1 * x2 ≠ 0 ∨ x1 * y2 - y1 * x2 ≠ 0) →
      a1 + a2 + a3 + a4 ≤ Ceiling3D m1 m2 m3 - 2 := by
    rintro (hyz | hxz | hxy)
    · exact proj_yz_gap hm1 (by omega) (by omega) hb1 hb2 hb3 hb4 hne12 hne13 hne14 hne23 hne24 hne34
        ha1 ha2 ha3 ha4 hz hmin hdet hdet4 hyz
    · -- Swap x <-> y in Box3 and call proj_yz_gap!
      have hceil_eq : Ceiling3D m2 m1 m3 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; clear hmin; grind
      rw [← hceil_eq]
      exact proj_yz_gap (by omega) hm1 (by omega)
        ⟨hb1.2.2.1, hb1.2.2.2.1, hb1.1, hb1.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
        ⟨hb2.2.2.1, hb2.2.2.2.1, hb2.1, hb2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2⟩
        ⟨hb3.2.2.1, hb3.2.2.2.1, hb3.1, hb3.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2⟩
        ⟨hb4.2.2.1, hb4.2.2.2.1, hb4.1, hb4.2.1, hb4.2.2.2.2.1, hb4.2.2.2.2.2⟩
        (by intro h; apply hne12; cases h; rfl) (by intro h; apply hne13; cases h; rfl)
        (by intro h; apply hne14; cases h; rfl) (by intro h; apply hne23; cases h; rfl)
        (by intro h; apply hne24; cases h; rfl) (by intro h; apply hne34; cases h; rfl)
        ha1 ha2 ha3 ha4 ⟨hz.2.1, hz.1, hz.2.2⟩
        (fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hy, hx, hz'⟩ =>
          hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy, hz'⟩)
        (by dsimp [det3] at hdet ⊢; clear hmin; grind)
        (by dsimp [det3] at hdet4 ⊢; clear hmin; grind) hxz
    · -- Swap x <-> z in Box3 and call proj_yz_gap!
      have hceil_eq : Ceiling3D m3 m2 m1 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; clear hmin; grind
      rw [← hceil_eq]
      exact proj_yz_gap (by omega) (by omega) hm1
        ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2, hb1.2.2.1, hb1.2.2.2.1, hb1.1, hb1.2.1⟩
        ⟨hb2.2.2.2.2.1, hb2.2.2.2.2.2, hb2.2.2.1, hb2.2.2.2.1, hb2.1, hb2.2.1⟩
        ⟨hb3.2.2.2.2.1, hb3.2.2.2.2.2, hb3.2.2.1, hb3.2.2.2.1, hb3.1, hb3.2.1⟩
        ⟨hb4.2.2.2.2.1, hb4.2.2.2.2.2, hb4.2.2.1, hb4.2.2.2.1, hb4.1, hb4.2.1⟩
        (by intro h; apply hne12; cases h; rfl) (by intro h; apply hne13; cases h; rfl)
        (by intro h; apply hne14; cases h; rfl) (by intro h; apply hne23; cases h; rfl)
        (by intro h; apply hne24; cases h; rfl) (by intro h; apply hne34; cases h; rfl)
        ha1 ha2 ha3 ha4 ⟨hz.2.2, hz.2.1, hz.1⟩
        (fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hz', hy, hx⟩ =>
          hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy, hz'⟩)
        (by dsimp [det3] at hdet ⊢; clear hmin; grind)
        (by dsimp [det3] at hdet4 ⊢; clear hmin; grind) (by intro h0; exact hxy (by omega))
  by_cases c12 : y1 * z2 - z1 * y2 ≠ 0 ∨ x1 * z2 - z1 * x2 ≠ 0 ∨ x1 * y2 - y1 * x2 ≠ 0
  · exact close_pair12 c12
  · have hdet134 : det3 x1 y1 z1 x3 y3 z3 x4 y4 z4 = 0 := by
      rw [hdet] at hp2; simp at hp2
      rcases Int.mul_eq_zero.1 hp2 with h | h <;> omega
    by_cases c13 : y1 * z3 - z1 * y3 ≠ 0 ∨ x1 * z3 - z1 * x3 ≠ 0 ∨ x1 * y3 - y1 * x3 ≠ 0
    · -- Swap v2 <-> v3
      have hz' : ZeroSum4_3D x1 y1 z1 x3 y3 z3 x2 y2 z2 x4 y4 z4 a1 a3 a2 a4 :=
        ⟨by obtain ⟨hx, _, _⟩ := hz; omega, by obtain ⟨_, hy, _⟩ := hz; omega, by obtain ⟨_, _, hz'⟩ := hz; omega⟩
      have hm' : Minimal4_3D x1 y1 z1 x3 y3 z3 x2 y2 z2 x4 y4 z4 a1 a3 a2 a4 :=
        fun b1 b3 b2 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy, hz'⟩ => by
          have m := hmin b1 b2 b3 b4 h1 h2 h5 h6 h3 h4 h7 h8 (by omega) ⟨by omega, by omega, by omega⟩
          exact ⟨m.1, m.2.2.1, m.2.1, m.2.2.2⟩
      have hdet' : det3 x1 y1 z1 x3 y3 z3 x2 y2 z2 = 0 := by dsimp [det3] at hdet ⊢; clear hmin; grind
      rcases c13 with hyz | hxz | hxy
      · have h := proj_yz_gap hm1 (by omega) (by omega) hb1 hb3 hb2 hb4
          hne13 hne12 hne14 hne23.symm hne34 hne24 ha1 ha3 ha2 ha4 hz' hm' hdet' hdet134 hyz
        omega
      · have hceil_eq : Ceiling3D m2 m1 m3 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; clear hmin; grind
        have h := proj_yz_gap (by omega) hm1 (by omega)
          ⟨hb1.2.2.1, hb1.2.2.2.1, hb1.1, hb1.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
          ⟨hb3.2.2.1, hb3.2.2.2.1, hb3.1, hb3.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2⟩
          ⟨hb2.2.2.1, hb2.2.2.2.1, hb2.1, hb2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2⟩
          ⟨hb4.2.2.1, hb4.2.2.2.1, hb4.1, hb4.2.1, hb4.2.2.2.2.1, hb4.2.2.2.2.2⟩
          (by intro h; apply hne13; cases h; rfl) (by intro h; apply hne12; cases h; rfl)
          (by intro h; apply hne14; cases h; rfl) (by intro h; apply hne23.symm; cases h; rfl)
          (by intro h; apply hne34; cases h; rfl) (by intro h; apply hne24; cases h; rfl)
          ha1 ha3 ha2 ha4 ⟨hz'.2.1, hz'.1, hz'.2.2⟩
          (fun b1 b3 b2 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hy, hx, hz''⟩ =>
            hm' b1 b3 b2 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy, hz''⟩)
          (by dsimp [det3] at hdet' ⊢; clear hmin; grind)
          (by dsimp [det3] at hdet134 ⊢; clear hmin; grind) hxz
        omega
      · have hceil_eq : Ceiling3D m3 m2 m1 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; clear hmin; grind
        have h := proj_yz_gap (by omega) (by omega) hm1
          ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2, hb1.2.2.1, hb1.2.2.2.1, hb1.1, hb1.2.1⟩
          ⟨hb3.2.2.2.2.1, hb3.2.2.2.2.2, hb3.2.2.1, hb3.2.2.2.1, hb3.1, hb3.2.1⟩
          ⟨hb2.2.2.2.2.1, hb2.2.2.2.2.2, hb2.2.2.1, hb2.2.2.2.1, hb2.1, hb2.2.1⟩
          ⟨hb4.2.2.2.2.1, hb4.2.2.2.2.2, hb4.2.2.1, hb4.2.2.2.1, hb4.1, hb4.2.1⟩
          (by intro h; apply hne13; cases h; rfl) (by intro h; apply hne12; cases h; rfl)
          (by intro h; apply hne14; cases h; rfl) (by intro h; apply hne23.symm; cases h; rfl)
          (by intro h; apply hne34; cases h; rfl) (by intro h; apply hne24; cases h; rfl)
          ha1 ha3 ha2 ha4 ⟨hz'.2.2, hz'.2.1, hz'.1⟩
          (fun b1 b3 b2 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hz'', hy, hx⟩ =>
            hm' b1 b3 b2 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy, hz''⟩)
          (by dsimp [det3] at hdet' ⊢; clear hmin; grind)
          (by dsimp [det3] at hdet134 ⊢; clear hmin; grind) (by intro h0; exact hxy (by omega))
        omega
    · by_cases c14 : y1 * z4 - z1 * y4 ≠ 0 ∨ x1 * z4 - z1 * x4 ≠ 0 ∨ x1 * y4 - y1 * x4 ≠ 0
      · -- Swap v2 <-> v4
        have hz' : ZeroSum4_3D x1 y1 z1 x4 y4 z4 x3 y3 z3 x2 y2 z2 a1 a4 a3 a2 :=
          ⟨by obtain ⟨hx, _, _⟩ := hz; omega, by obtain ⟨_, hy, _⟩ := hz; omega, by obtain ⟨_, _, hz'⟩ := hz; omega⟩
        have hm' : Minimal4_3D x1 y1 z1 x4 y4 z4 x3 y3 z3 x2 y2 z2 a1 a4 a3 a2 :=
          fun b1 b4 b3 b2 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy, hz'⟩ => by
            have m := hmin b1 b2 b3 b4 h1 h2 h7 h8 h5 h6 h3 h4 (by omega) ⟨by omega, by omega, by omega⟩
            exact ⟨m.1, m.2.2.2, m.2.2.1, m.2.1⟩
        have hdet' : det3 x1 y1 z1 x4 y4 z4 x3 y3 z3 = 0 := by dsimp [det3] at hdet134 ⊢; clear hmin; grind
        have hdet4' : det3 x1 y1 z1 x4 y4 z4 x2 y2 z2 = 0 := by dsimp [det3] at hdet4 ⊢; clear hmin; grind
        rcases c14 with hyz | hxz | hxy
        · have h := proj_yz_gap hm1 (by omega) (by omega) hb1 hb4 hb3 hb2
            hne14 hne13 hne12 hne34.symm hne24.symm hne23.symm ha1 ha4 ha3 ha2 hz' hm' hdet' hdet4' hyz
          omega
        · have hceil_eq : Ceiling3D m2 m1 m3 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; clear hmin; grind
          have h := proj_yz_gap (by omega) hm1 (by omega)
            ⟨hb1.2.2.1, hb1.2.2.2.1, hb1.1, hb1.2.1, hb1.2.2.2.2.1, hb1.2.2.2.2.2⟩
            ⟨hb4.2.2.1, hb4.2.2.2.1, hb4.1, hb4.2.1, hb4.2.2.2.2.1, hb4.2.2.2.2.2⟩
            ⟨hb3.2.2.1, hb3.2.2.2.1, hb3.1, hb3.2.1, hb3.2.2.2.2.1, hb3.2.2.2.2.2⟩
            ⟨hb2.2.2.1, hb2.2.2.2.1, hb2.1, hb2.2.1, hb2.2.2.2.2.1, hb2.2.2.2.2.2⟩
            (by intro h; apply hne14; cases h; rfl) (by intro h; apply hne13; cases h; rfl)
            (by intro h; apply hne12; cases h; rfl) (by intro h; apply hne34.symm; cases h; rfl)
            (by intro h; apply hne24.symm; cases h; rfl) (by intro h; apply hne23.symm; cases h; rfl)
            ha1 ha4 ha3 ha2 ⟨hz'.2.1, hz'.1, hz'.2.2⟩
            (fun b1 b4 b3 b2 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hy, hx, hz''⟩ =>
              hm' b1 b4 b3 b2 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy, hz''⟩)
            (by dsimp [det3] at hdet' ⊢; clear hmin; grind)
            (by dsimp [det3] at hdet4' ⊢; clear hmin; grind) hxz
          omega
        · have hceil_eq : Ceiling3D m3 m2 m1 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; clear hmin; grind
          have h := proj_yz_gap (by omega) (by omega) hm1
            ⟨hb1.2.2.2.2.1, hb1.2.2.2.2.2, hb1.2.2.1, hb1.2.2.2.1, hb1.1, hb1.2.1⟩
            ⟨hb4.2.2.2.2.1, hb4.2.2.2.2.2, hb4.2.2.1, hb4.2.2.2.1, hb4.1, hb4.2.1⟩
            ⟨hb3.2.2.2.2.1, hb3.2.2.2.2.2, hb3.2.2.1, hb3.2.2.2.1, hb3.1, hb3.2.1⟩
            ⟨hb2.2.2.2.2.1, hb2.2.2.2.2.2, hb2.2.2.1, hb2.2.2.2.1, hb2.1, hb2.2.1⟩
            (by intro h; apply hne14; cases h; rfl) (by intro h; apply hne13; cases h; rfl)
            (by intro h; apply hne12; cases h; rfl) (by intro h; apply hne34.symm; cases h; rfl)
            (by intro h; apply hne24.symm; cases h; rfl) (by intro h; apply hne23.symm; cases h; rfl)
            ha1 ha4 ha3 ha2 ⟨hz'.2.2, hz'.2.1, hz'.1⟩
            (fun b1 b4 b3 b2 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hz'', hy, hx⟩ =>
              hm' b1 b4 b3 b2 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy, hz''⟩)
            (by dsimp [det3] at hdet' ⊢; clear hmin; grind)
            (by dsimp [det3] at hdet4' ⊢; clear hmin; grind) (by intro h0; exact hxy (by omega))
          omega
      · -- Rank 1: all 9 cross products of (v1, v2), (v1, v3), (v1, v4) vanish!
        rcases hb1 with ⟨bx1l, bx1r, by1l, by1r, bz1l, bz1r⟩
        rcases hb2 with ⟨bx2l, bx2r, by2l, by2r, bz2l, bz2r⟩
        rcases hb3 with ⟨bx3l, bx3r, by3l, by3r, bz3l, bz3r⟩
        rcases hb4 with ⟨bx4l, bx4r, by4l, by4r, bz4l, bz4r⟩
        have e12 : y1 * z2 - z1 * y2 = 0 ∧ x1 * z2 - z1 * x2 = 0 ∧ x1 * y2 - y1 * x2 = 0 := by omega
        have e13 : y1 * z3 - z1 * y3 = 0 ∧ x1 * z3 - z1 * x3 = 0 ∧ x1 * y3 - y1 * x3 = 0 := by omega
        have e14 : y1 * z4 - z1 * y4 = 0 ∧ x1 * z4 - z1 * x4 = 0 ∧ x1 * y4 - y1 * x4 = 0 := by omega
        have hnz : ∀ (x y z : Int), (x, y, z) ≠ (0, 0, 0) → x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
          intro x y z hne
          by_cases hx : x = 0
          · by_cases hy : y = 0
            · by_cases hz' : z = 0
              · exact False.elim (hne (mk3_eq hx hy hz'))
              · exact Or.inr (Or.inr hz')
            · exact Or.inr (Or.inl hy)
          · exact Or.inl hx
        have hnz1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0 := hnz x1 y1 z1 (by
          intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
          have := hmin 1 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) ⟨by simp [h1.1], by simp [h2.1], by simp [h2.2]⟩; omega)
        have hnz2 : x2 ≠ 0 ∨ y2 ≠ 0 ∨ z2 ≠ 0 := hnz x2 y2 z2 (by
          intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
          have := hmin 0 1 0 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) ⟨by simp [h1.1], by simp [h2.1], by simp [h2.2]⟩; omega)
        have hnz3 : x3 ≠ 0 ∨ y3 ≠ 0 ∨ z3 ≠ 0 := hnz x3 y3 z3 (by
          intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
          have := hmin 0 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) ⟨by simp [h1.1], by simp [h2.1], by simp [h2.2]⟩; omega)
        have hnz4 : x4 ≠ 0 ∨ y4 ≠ 0 ∨ z4 ≠ 0 := hnz x4 y4 z4 (by
          intro h; have h1 := Prod.mk.inj h; have h2 := Prod.mk.inj h1.2
          have := hmin 0 0 0 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) ⟨by simp [h1.1], by simp [h2.1], by simp [h2.2]⟩; omega)
        have h6m3 : 6 * m3 - 2 < Ceiling3D m1 m2 m3 := by
          dsimp [Ceiling3D]
          have p1 : 2 * 2 ≤ m1 * m2 := Int.mul_le_mul hm1 (show 2 ≤ m2 by omega) (by omega) (by omega)
          have p2 : 4 * m3 ≤ m1 * m2 * m3 := Int.mul_le_mul_of_nonneg_right p1 (by omega)
          have p3 := Int.mul_pos (Int.mul_pos (show 0 < 2 * m1 - 1 by omega) (show 0 < 2 * m2 - 1 by omega)) (show 0 < 2 * m3 - 1 by omega)
          have h8 : 8 * m1 * m2 * m3 = 8 * (m1 * m2 * m3) := by clear hmin; grind
          omega
        rcases hnz1 with hx1 | hy1 | hz1
        · have hx2 : x2 ≠ 0 := by
            intro h0; rw [h0] at e12
            have hy2 : y2 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * y2 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            have hz2 : z2 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * z2 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            rcases hnz2 with h | h | h <;> contradiction
          have hx3 : x3 ≠ 0 := by
            intro h0; rw [h0] at e13
            have hy3 : y3 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * y3 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            have hz3 : z3 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * z3 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            rcases hnz3 with h | h | h <;> contradiction
          have hx4 : x4 ≠ 0 := by
            intro h0; rw [h0] at e14
            have hy4 : y4 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * y4 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            have hz4 : z4 = 0 := by rcases Int.mul_eq_zero.1 (show x1 * z4 = 0 by omega) with h | h; exact False.elim (hx1 h); exact h
            rcases hnz4 with h | h | h <;> contradiction
          have h1d := min1D_4_bound (M := m3) (by omega) (by omega) hx1 (by omega) (by omega) hx2
            (by omega) (by omega) hx3 (by omega) (by omega) hx4 ha1 ha2 ha3 ha4 hz.1
            (fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp hbx => by
              have hby : b1 * y1 + b2 * y2 + b3 * y3 + b4 * y4 = 0 := by
                rcases Int.mul_eq_zero.1 (show x1 * (b1 * y1 + b2 * y2 + b3 * y3 + b4 * y4) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hx1 h)
                · exact h
              have hbz : b1 * z1 + b2 * z2 + b3 * z3 + b4 * z4 = 0 := by
                rcases Int.mul_eq_zero.1 (show x1 * (b1 * z1 + b2 * z2 + b3 * z3 + b4 * z4) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hx1 h)
                · exact h
              exact hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hbx, hby, hbz⟩)
          omega
        · have hy2 : y2 ≠ 0 := by
            intro h0; rw [h0] at e12
            have hx2 : x2 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * x2 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            have hz2 : z2 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * z2 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            rcases hnz2 with h | h | h <;> contradiction
          have hy3 : y3 ≠ 0 := by
            intro h0; rw [h0] at e13
            have hx3 : x3 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * x3 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            have hz3 : z3 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * z3 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            rcases hnz3 with h | h | h <;> contradiction
          have hy4 : y4 ≠ 0 := by
            intro h0; rw [h0] at e14
            have hx4 : x4 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * x4 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            have hz4 : z4 = 0 := by rcases Int.mul_eq_zero.1 (show y1 * z4 = 0 by omega) with h | h; exact False.elim (hy1 h); exact h
            rcases hnz4 with h | h | h <;> contradiction
          have h1d := min1D_4_bound (M := m3) (by omega) (by omega) hy1 (by omega) (by omega) hy2
            (by omega) (by omega) hy3 (by omega) (by omega) hy4 ha1 ha2 ha3 ha4 hz.2.1
            (fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp hby => by
              have hbx : b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4 = 0 := by
                rcases Int.mul_eq_zero.1 (show y1 * (b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hy1 h)
                · exact h
              have hbz : b1 * z1 + b2 * z2 + b3 * z3 + b4 * z4 = 0 := by
                rcases Int.mul_eq_zero.1 (show y1 * (b1 * z1 + b2 * z2 + b3 * z3 + b4 * z4) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hy1 h)
                · exact h
              exact hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hbx, hby, hbz⟩)
          omega
        · have hz2 : z2 ≠ 0 := by
            intro h0; rw [h0] at e12
            have hx2 : x2 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * x2 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            have hy2 : y2 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * y2 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            rcases hnz2 with h | h | h <;> contradiction
          have hz3 : z3 ≠ 0 := by
            intro h0; rw [h0] at e13
            have hx3 : x3 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * x3 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            have hy3 : y3 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * y3 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            rcases hnz3 with h | h | h <;> contradiction
          have hz4 : z4 ≠ 0 := by
            intro h0; rw [h0] at e14
            have hx4 : x4 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * x4 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            have hy4 : y4 = 0 := by rcases Int.mul_eq_zero.1 (show z1 * y4 = 0 by omega) with h | h; exact False.elim (hz1 h); exact h
            rcases hnz4 with h | h | h <;> contradiction
          have h1d := min1D_4_bound (M := m3) (by omega) (by omega) hz1 (by omega) (by omega) hz2
            (by omega) (by omega) hz3 (by omega) (by omega) hz4 ha1 ha2 ha3 ha4 hz.2.2
            (fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp hbz => by
              have hbx : b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4 = 0 := by
                rcases Int.mul_eq_zero.1 (show z1 * (b1 * x1 + b2 * x2 + b3 * x3 + b4 * x4) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hz1 h)
                · exact h
              have hby : b1 * y1 + b2 * y2 + b3 * y3 + b4 * y4 = 0 := by
                rcases Int.mul_eq_zero.1 (show z1 * (b1 * y1 + b2 * y2 + b3 * y3 + b4 * y4) = 0 by clear hmin; grind) with h | h
                · exact False.elim (hz1 h)
                · exact h
              exact hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hbx, hby, hbz⟩)
          omega


theorem rank3_3d_min4_gap {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hz : ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hmin : Minimal4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hdet : det3 x1 y1 z1 x2 y2 z2 x3 y3 z3 ≠ 0) :
    Ceiling3D m1 m2 m3 - 1 ≤ a1 + a2 + a3 + a4 → a1 + a2 + a3 + a4 = Ceiling3D m1 m2 m3 := by
  intro hge
  obtain ⟨p1, p2, p3, p4, hbez⟩ := minimal4_3d_bezout ha1 ha2 ha3 ha4 hz hmin
  let D1 := det3 x2 y2 z2 x3 y3 z3 x4 y4 z4
  let D2 := -det3 x1 y1 z1 x3 y3 z3 x4 y4 z4
  let D3 := det3 x1 y1 z1 x2 y2 z2 x4 y4 z4
  let D4 := -det3 x1 y1 z1 x2 y2 z2 x3 y3 z3
  obtain ⟨hp1, hp2, hp3⟩ := cramer4_3d_prop hz
  change D1 * a4 = D4 * a1 at hp1
  change D2 * a4 = D4 * a2 at hp2
  change D3 * a4 = D4 * a3 at hp3
  let g := p1 * D1 + p2 * D2 + p3 * D3 + p4 * D4
  have hD4 : D4 = g * a4 := by
    have h1 : D4 = D4 * (p1 * a1 + p2 * a2 + p3 * a3 + p4 * a4) := by rw [hbez]; omega
    dsimp [g]; clear hmin; grind
  have hD1 : D1 = g * a1 := by
    rcases Int.mul_eq_zero.1 (show a4 * (D1 - g * a1) = 0 by clear hmin; grind) with h | h <;> omega
  have hD2 : D2 = g * a2 := by
    rcases Int.mul_eq_zero.1 (show a4 * (D2 - g * a2) = 0 by clear hmin; grind) with h | h <;> omega
  have hD3 : D3 = g * a3 := by
    rcases Int.mul_eq_zero.1 (show a4 * (D3 - g * a3) = 0 by clear hmin; grind) with h | h <;> omega
  have hvol_eq : vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = g * (a1 + a2 + a3 + a4) := by
    have hsum : D1 + D2 + D3 + D4 = vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := (cramer4_3d _ _ _ _ _ _ _ _ _ _ _ _).2.2.2
    clear hmin; grind
  have hgne : g ≠ 0 := by intro h0; rw [h0] at hD4; simp at hD4; dsimp [D4] at hD4; omega
  have h8lt : 8 * m1 * m2 * m3 + 2 ≤ Ceiling3D m1 m2 m3 := by
    dsimp [Ceiling3D]
    have p1 := Int.mul_le_mul (show (3:Int) ≤ 2 * m1 - 1 by omega) (show (3:Int) ≤ 2 * m2 - 1 by omega) (by omega) (by omega)
    have p2 := Int.mul_le_mul p1 (show (3:Int) ≤ 2 * m3 - 1 by omega) (by omega) (by omega)
    omega
  by_cases hg1 : g = 1 ∨ g = -1
  · -- g = ±1: must have at least one non-extreme x, y, and z!
    have hx_sh : (-(m1 - 1) ≤ x1 ∧ x1 ≤ m1 - 1) ∨ (-(m1 - 1) ≤ x2 ∧ x2 ≤ m1 - 1) ∨
                 (-(m1 - 1) ≤ x3 ∧ x3 ≤ m1 - 1) ∨ (-(m1 - 1) ≤ x4 ∧ x4 ≤ m1 - 1) := by
      by_cases h1 : -(m1 - 1) ≤ x1 ∧ x1 ≤ m1 - 1
      · exact Or.inl h1
      · by_cases h2 : -(m1 - 1) ≤ x2 ∧ x2 ≤ m1 - 1
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : -(m1 - 1) ≤ x3 ∧ x3 ≤ m1 - 1
          · exact Or.inr (Or.inr (Or.inl h3))
          · by_cases h4 : -(m1 - 1) ≤ x4 ∧ x4 ≤ m1 - 1
            · exact Or.inr (Or.inr (Or.inr h4))
            · exfalso
              have e1 : m1 ∣ x1 := by rcases hb1 with ⟨a, b, _⟩; by_cases h : x1 = m1; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              have e2 : m1 ∣ x2 := by rcases hb2 with ⟨a, b, _⟩; by_cases h : x2 = m1; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              have e3 : m1 ∣ x3 := by rcases hb3 with ⟨a, b, _⟩; by_cases h : x3 = m1; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              have e4 : m1 ∣ x4 := by rcases hb4 with ⟨a, b, _⟩; by_cases h : x4 = m1; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              rcases e1 with ⟨k1, hk1⟩; rcases e2 with ⟨k2, hk2⟩; rcases e3 with ⟨k3, hk3⟩; rcases e4 with ⟨k4, hk4⟩
              have hd_det : ∀ (a b c ya za yb zb yc zc : Int),
                  m1 ∣ det3 (m1 * a) ya za (m1 * b) yb zb (m1 * c) yc zc := by
                intro a b c ya za yb zb yc zc
                refine ⟨a * (yb * zc - zb * yc) - ya * (b * zc - zb * c) + za * (b * yc - yb * c), ?_⟩
                dsimp [det3]; clear hmin; grind
              have hd1 : m1 ∣ D1 := by dsimp [D1]; rw [hk2, hk3, hk4]; exact hd_det ..
              have hd2 : m1 ∣ D2 := by dsimp [D2]; rw [hk1, hk3, hk4]; exact Int.dvd_neg.2 (hd_det ..)
              have hd3 : m1 ∣ D3 := by dsimp [D3]; rw [hk1, hk2, hk4]; exact hd_det ..
              have hd4 : m1 ∣ D4 := by dsimp [D4]; rw [hk1, hk2, hk3]; exact Int.dvd_neg.2 (hd_det ..)
              rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩; rcases hd3 with ⟨q3, hq3⟩; rcases hd4 with ⟨q4, hq4⟩
              have hdg : m1 ∣ g := ⟨p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4, by dsimp [g]; clear hmin; grind⟩
              have hd1' : m1 ∣ 1 := by
                rcases hg1 with h1 | h1
                · rw [h1] at hdg; exact hdg
                · rw [h1] at hdg; exact Int.dvd_neg.1 hdg
              have := Int.le_of_dvd (by omega) hd1'; omega
    have hy_sh : (-(m2 - 1) ≤ y1 ∧ y1 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y2 ∧ y2 ≤ m2 - 1) ∨
                 (-(m2 - 1) ≤ y3 ∧ y3 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y4 ∧ y4 ≤ m2 - 1) := by
      by_cases h1 : -(m2 - 1) ≤ y1 ∧ y1 ≤ m2 - 1
      · exact Or.inl h1
      · by_cases h2 : -(m2 - 1) ≤ y2 ∧ y2 ≤ m2 - 1
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : -(m2 - 1) ≤ y3 ∧ y3 ≤ m2 - 1
          · exact Or.inr (Or.inr (Or.inl h3))
          · by_cases h4 : -(m2 - 1) ≤ y4 ∧ y4 ≤ m2 - 1
            · exact Or.inr (Or.inr (Or.inr h4))
            · exfalso
              have e1 : m2 ∣ y1 := by rcases hb1 with ⟨_, _, a, b, _⟩; by_cases h : y1 = m2; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              have e2 : m2 ∣ y2 := by rcases hb2 with ⟨_, _, a, b, _⟩; by_cases h : y2 = m2; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              have e3 : m2 ∣ y3 := by rcases hb3 with ⟨_, _, a, b, _⟩; by_cases h : y3 = m2; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              have e4 : m2 ∣ y4 := by rcases hb4 with ⟨_, _, a, b, _⟩; by_cases h : y4 = m2; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              rcases e1 with ⟨k1, hk1⟩; rcases e2 with ⟨k2, hk2⟩; rcases e3 with ⟨k3, hk3⟩; rcases e4 with ⟨k4, hk4⟩
              have hd_det : ∀ (xa a za xb b zb xc c zc : Int),
                  m2 ∣ det3 xa (m2 * a) za xb (m2 * b) zb xc (m2 * c) zc := by
                intro xa a za xb b zb xc c zc
                refine ⟨xa * (b * zc - zb * c) - a * (xb * zc - zb * xc) + za * (xb * c - b * xc), ?_⟩
                dsimp [det3]; clear hmin; grind
              have hd1 : m2 ∣ D1 := by dsimp [D1]; rw [hk2, hk3, hk4]; exact hd_det ..
              have hd2 : m2 ∣ D2 := by dsimp [D2]; rw [hk1, hk3, hk4]; exact Int.dvd_neg.2 (hd_det ..)
              have hd3 : m2 ∣ D3 := by dsimp [D3]; rw [hk1, hk2, hk4]; exact hd_det ..
              have hd4 : m2 ∣ D4 := by dsimp [D4]; rw [hk1, hk2, hk3]; exact Int.dvd_neg.2 (hd_det ..)
              rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩; rcases hd3 with ⟨q3, hq3⟩; rcases hd4 with ⟨q4, hq4⟩
              have hdg : m2 ∣ g := ⟨p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4, by dsimp [g]; clear hmin; grind⟩
              have hd1' : m2 ∣ 1 := by
                rcases hg1 with h1 | h1
                · rw [h1] at hdg; exact hdg
                · rw [h1] at hdg; exact Int.dvd_neg.1 hdg
              have := Int.le_of_dvd (by omega) hd1'; omega
    have hz_sh : (-(m3 - 1) ≤ z1 ∧ z1 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z2 ∧ z2 ≤ m3 - 1) ∨
                 (-(m3 - 1) ≤ z3 ∧ z3 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z4 ∧ z4 ≤ m3 - 1) := by
      by_cases h1 : -(m3 - 1) ≤ z1 ∧ z1 ≤ m3 - 1
      · exact Or.inl h1
      · by_cases h2 : -(m3 - 1) ≤ z2 ∧ z2 ≤ m3 - 1
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : -(m3 - 1) ≤ z3 ∧ z3 ≤ m3 - 1
          · exact Or.inr (Or.inr (Or.inl h3))
          · by_cases h4 : -(m3 - 1) ≤ z4 ∧ z4 ≤ m3 - 1
            · exact Or.inr (Or.inr (Or.inr h4))
            · exfalso
              have e1 : m3 ∣ z1 := by rcases hb1 with ⟨_, _, _, _, a, b⟩; by_cases h : z1 = m3; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              have e2 : m3 ∣ z2 := by rcases hb2 with ⟨_, _, _, _, a, b⟩; by_cases h : z2 = m3; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              have e3 : m3 ∣ z3 := by rcases hb3 with ⟨_, _, _, _, a, b⟩; by_cases h : z3 = m3; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              have e4 : m3 ∣ z4 := by rcases hb4 with ⟨_, _, _, _, a, b⟩; by_cases h : z4 = m3; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩
              rcases e1 with ⟨k1, hk1⟩; rcases e2 with ⟨k2, hk2⟩; rcases e3 with ⟨k3, hk3⟩; rcases e4 with ⟨k4, hk4⟩
              have hd_det : ∀ (xa ya a xb yb b xc yc c : Int),
                  m3 ∣ det3 xa ya (m3 * a) xb yb (m3 * b) xc yc (m3 * c) := by
                intro xa ya a xb yb b xc yc c
                refine ⟨xa * (yb * c - b * yc) - ya * (xb * c - b * xc) + a * (xb * yc - yb * xc), ?_⟩
                dsimp [det3]; clear hmin; grind
              have hd1 : m3 ∣ D1 := by dsimp [D1]; rw [hk2, hk3, hk4]; exact hd_det ..
              have hd2 : m3 ∣ D2 := by dsimp [D2]; rw [hk1, hk3, hk4]; exact Int.dvd_neg.2 (hd_det ..)
              have hd3 : m3 ∣ D3 := by dsimp [D3]; rw [hk1, hk2, hk4]; exact hd_det ..
              have hd4 : m3 ∣ D4 := by dsimp [D4]; rw [hk1, hk2, hk3]; exact Int.dvd_neg.2 (hd_det ..)
              rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩; rcases hd3 with ⟨q3, hq3⟩; rcases hd4 with ⟨q4, hq4⟩
              have hdg : m3 ∣ g := ⟨p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4, by dsimp [g]; clear hmin; grind⟩
              have hd1' : m3 ∣ 1 := by
                rcases hg1 with h1 | h1
                · rw [h1] at hdg; exact hdg
                · rw [h1] at hdg; exact Int.dvd_neg.1 hdg
              have := Int.le_of_dvd (by omega) hd1'; omega
    have hgap := vol6_shifted_gap hm1 (by omega) (by omega) hb1 hb2 hb3 hb4 hx_sh hy_sh hz_sh
    rcases hg1 with h1 | h1
    · rw [h1, Int.one_mul] at hvol_eq
      have := hgap.1 (by omega); omega
    · rw [h1] at hvol_eq
      have : (-1 : Int) * (a1 + a2 + a3 + a4) = -(a1 + a2 + a3 + a4) := by omega
      have := hgap.2 (by omega); omega
  · -- |g| ≥ 2: vol6 ≤ 16*m1*m2*m3 implies L ≤ 8*m1*m2*m3 < Ceiling3D!
    obtain ⟨hvl, hvu⟩ := vol6_abs_le_16M (by omega) (by omega) (by omega) hb1 hb2 hb3 hb4
    have hle8 : a1 + a2 + a3 + a4 ≤ 8 * m1 * m2 * m3 := by
      have h16 : 16 * m1 * m2 * m3 = 2 * (8 * m1 * m2 * m3) := by clear hmin; grind
      by_cases hgpos : 2 ≤ g
      · have := Int.mul_le_mul_of_nonneg_right hgpos (show 0 ≤ a1 + a2 + a3 + a4 by omega); omega
      · have hgneg : 2 ≤ -g := by omega
        have := Int.mul_le_mul_of_nonneg_right hgneg (show 0 ≤ a1 + a2 + a3 + a4 by omega)
        have : (-g) * (a1 + a2 + a3 + a4) = -(g * (a1 + a2 + a3 + a4)) := Int.neg_mul g _
        omega
    omega


theorem sub_minimal_4_3d_gap {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {r : Fin 5 → Int}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j)
    (hnz : ∀ i, v i ≠ (0, 0, 0))
    (hr : ∀ i, 0 ≤ r i) (hpos : 0 < sum5 r)
    (hz : ZeroSum5_3D v r) (hmin : Minimal5_3D v r)
    (hr4 : r 4 = 0) :
    sum5 r ≤ Ceiling3D m1 m2 m3 ∧
    (sum5 r = Ceiling3D m1 m2 m3 →
      IsChiralCeilSet m1 m2 m3 (v 0) (v 1) (v 2) (v 3)) ∧
    (Ceiling3D m1 m2 m3 - 1 ≤ sum5 r → sum5 r = Ceiling3D m1 m2 m3) := by
  have h0 := hr 0; have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
  have sup1 : ∀ i : Fin 5, 0 < r i → (∀ t, t ≠ i → r t = 0) → False := by
    intro i hri hother
    have hx : r i * (v i).1 = 0 := by
      have := sum5_eq_single (f := fun t => r t * (v t).1) (i := i)
        (fun t ht => by rw [hother t ht, Int.zero_mul])
      have := hz.1; omega
    have hy : r i * (v i).2.1 = 0 := by
      have := sum5_eq_single (f := fun t => r t * (v t).2.1) (i := i)
        (fun t ht => by rw [hother t ht, Int.zero_mul])
      have := hz.2.1; omega
    have hz' : r i * (v i).2.2 = 0 := by
      have := sum5_eq_single (f := fun t => r t * (v t).2.2) (i := i)
        (fun t ht => by rw [hother t ht, Int.zero_mul])
      have := hz.2.2; omega
    have ex : (v i).1 = 0 := by rcases Int.mul_eq_zero.1 hx with h | h <;> omega
    have ey : (v i).2.1 = 0 := by rcases Int.mul_eq_zero.1 hy with h | h <;> omega
    have ez : (v i).2.2 = 0 := by rcases Int.mul_eq_zero.1 hz' with h | h <;> omega
    exact hnz i (mk3_eq ex ey ez)
  have sup2 : ∀ i j : Fin 5, i ≠ j → 0 < r i → 0 < r j →
      (∀ t, t ≠ i → t ≠ j → r t = 0) → sum5 r ≤ Ceiling3D m1 m2 m3 - 2 := by
    intro i j hij hri hrj hother
    have hsum : sum5 r = r i + r j := sum5_eq_pair hij hother
    have hzx : r i * (v i).1 + r j * (v j).1 = 0 := by
      have := sum5_eq_pair (f := fun t => r t * (v t).1) hij (fun t h1 h2 => by rw [hother t h1 h2, Int.zero_mul])
      have := hz.1; omega
    have hzy : r i * (v i).2.1 + r j * (v j).2.1 = 0 := by
      have := sum5_eq_pair (f := fun t => r t * (v t).2.1) hij (fun t h1 h2 => by rw [hother t h1 h2, Int.zero_mul])
      have := hz.2.1; omega
    have hzz : r i * (v i).2.2 + r j * (v j).2.2 = 0 := by
      have := sum5_eq_pair (f := fun t => r t * (v t).2.2) hij (fun t h1 h2 => by rw [hother t h1 h2, Int.zero_mul])
      have := hz.2.2; omega
    have hlt := min2_3d_gap hm1 hm2 hm3 (hb i) (hb j) hri hrj ⟨hzx, hzy, hzz⟩
      (fun b1 b2 hb1l hb1r hb2l hb2r hbp hbx hby hbz => by
        let b : Fin 5 → Int := fun t => if t = i then b1 else if t = j then b2 else 0
        have hb_bnd : ∀ t, 0 ≤ b t ∧ b t ≤ r t := fun t => by
          dsimp [b]
          by_cases ht1 : t = i
          · subst ht1; simp [hb1l, hb1r]
          · by_cases ht2 : t = j
            · subst ht2; simp [ht1, hb2l, hb2r]
            · simp [ht1, ht2, hr t]
        have hb_pos : 0 < sum5 b := by
          have hs := sum5_eq_pair (f := b) hij (fun t h1 h2 => by dsimp [b]; simp [h1, h2])
          have bi : b i = b1 := by dsimp [b]; simp
          have bj : b j = b2 := by dsimp [b]; simp [hij.symm]
          omega
        have hb_z : ZeroSum5_3D v b := by
          have bi : b i = b1 := by dsimp [b]; simp
          have bj : b j = b2 := by dsimp [b]; simp [hij.symm]
          refine ⟨?_, ?_, ?_⟩
          · rw [sum5_eq_pair (f := fun t => b t * (v t).1) hij (fun t h1 h2 => by dsimp [b]; simp [h1, h2]), bi, bj]; exact hbx
          · rw [sum5_eq_pair (f := fun t => b t * (v t).2.1) hij (fun t h1 h2 => by dsimp [b]; simp [h1, h2]), bi, bj]; exact hby
          · rw [sum5_eq_pair (f := fun t => b t * (v t).2.2) hij (fun t h1 h2 => by dsimp [b]; simp [h1, h2]), bi, bj]; exact hbz
        have heq := hmin b hb_bnd hb_pos hb_z
        have e1 := heq i; have e2 := heq j
        dsimp [b] at e1 e2; simp [hij.symm] at e1 e2
        exact ⟨e1, e2⟩)
    omega
  have sup3 : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
      0 < r i → 0 < r j → 0 < r k →
      (∀ t, t ≠ i → t ≠ j → t ≠ k → r t = 0) → sum5 r ≤ Ceiling3D m1 m2 m3 - 2 := by
    intro i j k hij hik hjk hri hrj hrk hother
    have hsum : sum5 r = r i + r j + r k := sum5_eq_triple hij hik hjk hother
    have hzx : r i * (v i).1 + r j * (v j).1 + r k * (v k).1 = 0 := by
      have := sum5_eq_triple (f := fun t => r t * (v t).1) hij hik hjk (fun t h1 h2 h3 => by rw [hother t h1 h2 h3, Int.zero_mul])
      have := hz.1; omega
    have hzy : r i * (v i).2.1 + r j * (v j).2.1 + r k * (v k).2.1 = 0 := by
      have := sum5_eq_triple (f := fun t => r t * (v t).2.1) hij hik hjk (fun t h1 h2 h3 => by rw [hother t h1 h2 h3, Int.zero_mul])
      have := hz.2.1; omega
    have hzz : r i * (v i).2.2 + r j * (v j).2.2 + r k * (v k).2.2 = 0 := by
      have := sum5_eq_triple (f := fun t => r t * (v t).2.2) hij hik hjk (fun t h1 h2 h3 => by rw [hother t h1 h2 h3, Int.zero_mul])
      have := hz.2.2; omega
    have hlt := min3_3d_gap hm1 hm2 hm3 (hb i) (hb j) (hb k) hri hrj hrk ⟨hzx, hzy, hzz⟩
      (fun b1 b2 b3 hb1l hb1r hb2l hb2r hb3l hb3r hbp hbx hby hbz => by
        let b : Fin 5 → Int := fun t => if t = i then b1 else if t = j then b2 else if t = k then b3 else 0
        have bi : b i = b1 := by dsimp [b]; simp
        have bj : b j = b2 := by dsimp [b]; simp [hij.symm]
        have bk : b k = b3 := by dsimp [b]; simp [hik.symm, hjk.symm]
        have hb_bnd : ∀ t, 0 ≤ b t ∧ b t ≤ r t := fun t => by
          dsimp [b]
          by_cases ht1 : t = i
          · subst ht1; simp [hb1l, hb1r]
          · by_cases ht2 : t = j
            · subst ht2; simp [ht1, hb2l, hb2r]
            · by_cases ht3 : t = k
              · subst ht3; simp [ht1, ht2, hb3l, hb3r]
              · simp [ht1, ht2, ht3, hr t]
        have hb_pos : 0 < sum5 b := by
          have hs := sum5_eq_triple (f := b) hij hik hjk (fun t h1 h2 h3 => by dsimp [b]; simp [h1, h2, h3])
          omega
        have hb_z : ZeroSum5_3D v b := by
          refine ⟨?_, ?_, ?_⟩
          · rw [sum5_eq_triple (f := fun t => b t * (v t).1) hij hik hjk (fun t h1 h2 h3 => by dsimp [b]; simp [h1, h2, h3]), bi, bj, bk]; exact hbx
          · rw [sum5_eq_triple (f := fun t => b t * (v t).2.1) hij hik hjk (fun t h1 h2 h3 => by dsimp [b]; simp [h1, h2, h3]), bi, bj, bk]; exact hby
          · rw [sum5_eq_triple (f := fun t => b t * (v t).2.2) hij hik hjk (fun t h1 h2 h3 => by dsimp [b]; simp [h1, h2, h3]), bi, bj, bk]; exact hbz
        have heq := hmin b hb_bnd hb_pos hb_z
        have e1 := heq i; have e2 := heq j; have e3 := heq k
        rw [bi] at e1; rw [bj] at e2; rw [bk] at e3
        exact ⟨e1, e2, e3⟩)
    omega
  by_cases h0z : r 0 = 0 <;> by_cases h1z : r 1 = 0 <;> by_cases h2z : r 2 = 0 <;> by_cases h3z : r 3 = 0
  · dsimp [sum5] at hpos; omega
  · exfalso; exact sup1 3 (by omega) (fun t ht => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht rfl))
  · exfalso; exact sup1 2 (by omega) (fun t ht => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht rfl))
  · have := sup2 2 3 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
  · exfalso; exact sup1 1 (by omega) (fun t ht => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht rfl))
  · have := sup2 1 3 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
  · have := sup2 1 2 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
  · have := sup3 1 2 3 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (fun t ht1 ht2 ht3 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl) | exact False.elim (ht3 rfl))
    exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
  · exfalso; exact sup1 0 (by omega) (fun t ht => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht rfl))
  · have := sup2 0 3 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
  · have := sup2 0 2 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
  · have := sup3 0 2 3 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (fun t ht1 ht2 ht3 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl) | exact False.elim (ht3 rfl))
    exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
  · have := sup2 0 1 (by decide) (by omega) (by omega)
      (fun t ht1 ht2 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl))
    exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
  · have := sup3 0 1 3 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (fun t ht1 ht2 ht3 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl) | exact False.elim (ht3 rfl))
    exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
  · have := sup3 0 1 2 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
      (fun t ht1 ht2 ht3 => by rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact False.elim (ht1 rfl) | exact False.elim (ht2 rfl) | exact False.elim (ht3 rfl))
    exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
  · -- Full 4-support on {v 0, v 1, v 2, v 3}:
    have hsum4 : sum5 r = r 0 + r 1 + r 2 + r 3 := by dsimp [sum5]; omega
    have hz4 : ZeroSum4_3D (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2
                           (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
                           (r 0) (r 1) (r 2) (r 3) := by
      refine ⟨?_, ?_, ?_⟩
      · have h := hz.1; dsimp [sum5] at h; rw [hr4, Int.zero_mul] at h; omega
      · have h := hz.2.1; dsimp [sum5] at h; rw [hr4, Int.zero_mul] at h; omega
      · have h := hz.2.2; dsimp [sum5] at h; rw [hr4, Int.zero_mul] at h; omega
    have hm4 : Minimal4_3D (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2
                           (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
                           (r 0) (r 1) (r 2) (r 3) := by
      intro b0 b1 b2 b3 h0l h0r h1l h1r h2l h2r h3l h3r hbp hbz
      let b : Fin 5 → Int
        | ⟨0, _⟩ => b0
        | ⟨1, _⟩ => b1
        | ⟨2, _⟩ => b2
        | ⟨3, _⟩ => b3
        | ⟨4, _⟩ => 0
      have hb_bnd : ∀ t, 0 ≤ b t ∧ b t ≤ r t := fun t => by
        rcases fin5_elim t with rfl | rfl | rfl | rfl | rfl <;> dsimp [b] <;> omega
      have hb_pos : 0 < sum5 b := by dsimp [sum5, b]; omega
      have hb_z : ZeroSum5_3D v b := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp [sum5, b]; have := hbz.1; omega
        · dsimp [sum5, b]; have := hbz.2.1; omega
        · dsimp [sum5, b]; have := hbz.2.2; omega
      have heq := hmin b hb_bnd hb_pos hb_z
      exact ⟨heq 0, heq 1, heq 2, heq 3⟩
    by_cases hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2
                         (v 2).1 (v 2).2.1 (v 2).2.2 = 0
    · have hlt := rank_le2_3d_min4_gap hm1 hm2 hm3 (hb 0) (hb 1) (hb 2) (hb 3)
        (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 3 (by decide))
        (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
        (by omega) (by omega) (by omega) (by omega) hz4 hm4 hdet
      exact ⟨by omega, fun heq => by omega, fun hh => by omega⟩
    · obtain ⟨hle, hlock⟩ := rank3_3d_min4_bound_and_lock hm1 hm2 hm3 (hb 0) (hb 1) (hb 2) (hb 3)
        (by omega) (by omega) (by omega) (by omega) hz4 hm4 hdet
      have hg := rank3_3d_min4_gap hm1 hm2 hm3 (hb 0) (hb 1) (hb 2) (hb 3)
        (by omega) (by omega) (by omega) (by omega) hz4 hm4 hdet
      exact ⟨by omega, fun heq => (hlock (by omega)).1, fun hh => by have := hg (by omega); omega⟩

theorem sub_minimal_5_3d_gap {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {r : Fin 5 → Int} {p : Fin 5}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j)
    (hnz : ∀ i, v i ≠ (0, 0, 0))
    (hr : ∀ i, 0 ≤ r i) (hpos : 0 < sum5 r)
    (hz : ZeroSum5_3D v r) (hmin : Minimal5_3D v r)
    (hrp : r p = 0) :
    sum5 r ≤ Ceiling3D m1 m2 m3 ∧
    (sum5 r = Ceiling3D m1 m2 m3 →
      ∃ vC vX vY vZ : Int × Int × Int,
        ChiralCeilTuple m1 m2 m3 vC vX vY vZ ∧
        ∀ i : Fin 5, i ≠ p → v i = vC ∨ v i = vX ∨ v i = vY ∨ v i = vZ) ∧
    (Ceiling3D m1 m2 m3 - 1 ≤ sum5 r → sum5 r = Ceiling3D m1 m2 m3) := by
  let v' : Fin 5 → Int × Int × Int := fun i => v (swap5 p 4 i)
  let r' : Fin 5 → Int := fun i => r (swap5 p 4 i)
  have hsum : sum5 r' = sum5 r := sum5_swap p 4 r
  have hr4' : r' 4 = 0 := by dsimp [r']; rw [(swap5_self p 4).2]; exact hrp
  obtain ⟨hle, hlock, hgap⟩ := sub_minimal_4_3d_gap hm1 hm2 hm3 (v := v') (r := r')
    (fun i => hb (swap5 p 4 i))
    (fun i j hij => hinj _ _ (fun h => hij (swap5_inj h)))
    (fun i => hnz (swap5 p 4 i))
    (fun i => hr (swap5 p 4 i))
    (by omega)
    (zeroSum5_swap p 4 hz)
    (minimal5_swap p 4 hmin)
    hr4'
  refine ⟨by omega, fun heq => ?_, fun hh => by have := hgap (by omega); omega⟩
  rcases hlock (by omega) with ⟨vC, vX, vY, vZ, htup, hm0, hm1', hm2', hm3'⟩
  refine ⟨vC, vX, vY, vZ, htup, fun i hip => ?_⟩
  have hne4 : swap5 p 4 i ≠ 4 := by
    intro h
    have := swap5_inj (h.trans (swap5_self p 4).1.symm)
    exact hip this
  have hvi : v i = v' (swap5 p 4 i) := by dsimp [v']; rw [swap5_invol]
  rw [hvi]
  rcases fin5_elim (swap5 p 4 i) with h | h | h | h | h
  · rw [h]; exact hm0
  · rw [h]; exact hm1'
  · rw [h]; exact hm2'
  · rw [h]; exact hm3'
  · exact False.elim (hne4 h)


end Box3DSecondOrderGap
