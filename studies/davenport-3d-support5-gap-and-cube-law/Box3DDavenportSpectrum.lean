import Init
import DavenportSupport4And3DBox

namespace Box3DDavenportSpectrum

open DavenportSupport4And3DBox
open DavenportSupport4And3DBox.Part2_2D
open DavenportSupport4And3DBox.Part3_2D_Support4

/-!
# 3D Box Support-4 Davenport Ceiling, Exact Arithmetic Criterion, & Support-5 Wall Collapse

Complete Pure-`Init` Lean 4.36.0 formalization of:
- Part 4: Universal 3D first-order volume-collapse ceiling
          `D^(4)(B) ≤ 8*m1*m2*m3 + (2*m1 - 1)*(2*m2 - 1)*(2*m3 - 1)` for all `2 ≤ m1 ≤ m2 ≤ m3`
          (all ranks 1, 2, 3 — zero prose gap), exact if-and-only-if arithmetic criterion
          `Box3DAttainsCeiling m1 m2 m3`, 3D cube obstruction (`cube3d_never_attains_ceiling`),
          and three infinite sharp box families `(m, m, m+1)`, `(m, m+1, m+1)`, `(m, m+1, m+2)`.
- Part 5: 3D support-5 rank-3 wall collapse (`L ≤ Ceiling3D m1 m2 m3 - 1` via 2D-cone pigeonhole
          and chiral ceiling rigidity) plus explicit `Ceiling3D - 2` contraction witness.
-/

/-! ### Part 4.1: Definitions and 3D Determinant / Cofactor Identities -/

def InBox3 (m1 m2 m3 x y z : Int) : Prop :=
  -m1 ≤ x ∧ x ≤ m1 ∧ -m2 ≤ y ∧ y ≤ m2 ∧ -m3 ≤ z ∧ z ≤ m3

def ZeroSum4_3D (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int) : Prop :=
  a1 * x1 + a2 * x2 + a3 * x3 + a4 * x4 = 0 ∧
  a1 * y1 + a2 * y2 + a3 * y3 + a4 * y4 = 0 ∧
  a1 * z1 + a2 * z2 + a3 * z3 + a4 * z4 = 0

def Minimal4_3D (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int) : Prop :=
  ∀ b1 b2 b3 b4 : Int,
    0 ≤ b1 → b1 ≤ a1 → 0 ≤ b2 → b2 ≤ a2 → 0 ≤ b3 → b3 ≤ a3 → 0 ≤ b4 → b4 ≤ a4 →
    0 < b1 + b2 + b3 + b4 →
    ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 b1 b2 b3 b4 →
    b1 = a1 ∧ b2 = a2 ∧ b3 = a3 ∧ b4 = a4

def MinZeroSum4_3D (m1 m2 m3 l : Int) : Prop :=
  ∃ x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int,
    InBox3 m1 m2 m3 x1 y1 z1 ∧ InBox3 m1 m2 m3 x2 y2 z2 ∧
    InBox3 m1 m2 m3 x3 y3 z3 ∧ InBox3 m1 m2 m3 x4 y4 z4 ∧
    (x1, y1, z1) ≠ (x2, y2, z2) ∧ (x1, y1, z1) ≠ (x3, y3, z3) ∧ (x1, y1, z1) ≠ (x4, y4, z4) ∧
    (x2, y2, z2) ≠ (x3, y3, z3) ∧ (x2, y2, z2) ≠ (x4, y4, z4) ∧ (x3, y3, z3) ≠ (x4, y4, z4) ∧
    0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < a4 ∧
    l = a1 + a2 + a3 + a4 ∧
    ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 ∧
    Minimal4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4

def Ceiling3D (m1 m2 m3 : Int) : Int :=
  8 * m1 * m2 * m3 + (2 * m1 - 1) * (2 * m2 - 1) * (2 * m3 - 1)

def Box3DAttainsCeiling (m1 m2 m3 : Int) : Prop :=
  Int.gcd (4 * m2 * m3 - 2 * m3 + 1) (4 * m3 * m1 - 2 * m1 + 1) = 1 ∨
  Int.gcd (4 * m2 * m3 - 2 * m2 + 1) (4 * m1 * m2 - 2 * m1 + 1) = 1

def det3 (x1 y1 z1 x2 y2 z2 x3 y3 z3 : Int) : Int :=
  x1 * (y2 * z3 - z2 * y3) - y1 * (x2 * z3 - z2 * x3) + z1 * (x2 * y3 - y2 * x3)

def vol6 (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int) : Int :=
  det3 x2 y2 z2 x3 y3 z3 x4 y4 z4 -
  det3 x1 y1 z1 x3 y3 z3 x4 y4 z4 +
  det3 x1 y1 z1 x2 y2 z2 x4 y4 z4 -
  det3 x1 y1 z1 x2 y2 z2 x3 y3 z3

def triDet (y1 z1 y2 z2 y3 z3 : Int) : Int :=
  (y2 - y1) * (z3 - z1) - (z2 - z1) * (y3 - y1)

theorem vol6_cofactor_expansion (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int) :
    let c1 := triDet y2 z2 y3 z3 y4 z4
    let c2 := -triDet y1 z1 y3 z3 y4 z4
    let c3 := triDet y1 z1 y2 z2 y4 z4
    let c4 := -triDet y1 z1 y2 z2 y3 z3
    vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(x1 * c1 + x2 * c2 + x3 * c3 + x4 * c4) ∧
    c1 + c2 + c3 + c4 = 0 ∧
    c1 + c2 = (y1 - y2) * (z4 - z3) - (z1 - z2) * (y4 - y3) ∧
    c1 + c3 = (y3 - y1) * (z4 - z2) - (z3 - z1) * (y4 - y2) ∧
    c1 + c4 = (y1 - y4) * (z3 - z2) - (z1 - z4) * (y3 - y2) := by
  dsimp [vol6, det3, triDet]
  refine ⟨by grind, by grind, by grind, by grind, by grind⟩

theorem cramer4_3d (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int) :
    let D1 := det3 x2 y2 z2 x3 y3 z3 x4 y4 z4
    let D2 := -det3 x1 y1 z1 x3 y3 z3 x4 y4 z4
    let D3 := det3 x1 y1 z1 x2 y2 z2 x4 y4 z4
    let D4 := -det3 x1 y1 z1 x2 y2 z2 x3 y3 z3
    D1 * x1 + D2 * x2 + D3 * x3 + D4 * x4 = 0 ∧
    D1 * y1 + D2 * y2 + D3 * y3 + D4 * y4 = 0 ∧
    D1 * z1 + D2 * z2 + D3 * z3 + D4 * z4 = 0 ∧
    D1 + D2 + D3 + D4 = vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by
  dsimp [det3, vol6]
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem cramer4_3d_prop {x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int}
    (hz : ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4) :
    let D1 := det3 x2 y2 z2 x3 y3 z3 x4 y4 z4
    let D2 := -det3 x1 y1 z1 x3 y3 z3 x4 y4 z4
    let D3 := det3 x1 y1 z1 x2 y2 z2 x4 y4 z4
    let D4 := -det3 x1 y1 z1 x2 y2 z2 x3 y3 z3
    D1 * a4 = D4 * a1 ∧ D2 * a4 = D4 * a2 ∧ D3 * a4 = D4 * a3 := by
  obtain ⟨hx, hy, hz'⟩ := hz
  dsimp [det3]
  refine ⟨by grind, by grind, by grind⟩

/-! ### Part 4.2: 2D Triangle-Area Bound and Equality Lock -/

theorem triDet_sorted_bound_and_eq {m2 m3 y1 z1 y2 z2 y3 z3 : Int}
    (hm2 : 0 < m2) (hm3 : 0 < m3)
    (hy1 : -m2 ≤ y1) (hy12 : y1 ≤ y2) (hy23 : y2 ≤ y3) (hy3 : y3 ≤ m2)
    (hz1l : -m3 ≤ z1) (hz1r : z1 ≤ m3)
    (hz2l : -m3 ≤ z2) (hz2r : z2 ≤ m3)
    (hz3l : -m3 ≤ z3) (hz3r : z3 ≤ m3) :
    -(4 * m2 * m3) ≤ triDet y1 z1 y2 z2 y3 z3 ∧
    triDet y1 z1 y2 z2 y3 z3 ≤ 4 * m2 * m3 ∧
    ((triDet y1 z1 y2 z2 y3 z3 = 4 * m2 * m3 ∨ triDet y1 z1 y2 z2 y3 z3 = -(4 * m2 * m3)) →
      ((y1 = m2 ∨ y1 = -m2) ∧ (y2 = m2 ∨ y2 = -m2) ∧ (y3 = m2 ∨ y3 = -m2)) ∨
      ((z1 = m3 ∨ z1 = -m3) ∧ (z2 = m3 ∨ z2 = -m3) ∧ (z3 = m3 ∨ z3 = -m3))) := by
  have hid : triDet y1 z1 y2 z2 y3 z3 = (y2 - y1) * (z3 - z2) - (y3 - y2) * (z2 - z1) := by
    dsimp [triDet]; grind
  have h1u : (y2 - y1) * (z3 - z2) ≤ (y2 - y1) * (2 * m3) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h1l : -((y2 - y1) * (2 * m3)) ≤ (y2 - y1) * (z3 - z2) := by
    have := Int.mul_le_mul_of_nonneg_left (show -(2 * m3) ≤ z3 - z2 by omega) (show 0 ≤ y2 - y1 by omega); grind
  have h2u : (y3 - y2) * (z2 - z1) ≤ (y3 - y2) * (2 * m3) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have h2l : -((y3 - y2) * (2 * m3)) ≤ (y3 - y2) * (z2 - z1) := by
    have := Int.mul_le_mul_of_nonneg_left (show -(2 * m3) ≤ z2 - z1 by omega) (show 0 ≤ y3 - y2 by omega); grind
  have hspan : (y3 - y1) * (2 * m3) ≤ (2 * m2) * (2 * m3) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hsum : (y2 - y1) * (2 * m3) + (y3 - y2) * (2 * m3) = (y3 - y1) * (2 * m3) := by grind
  have h4 : (2 * m2) * (2 * m3) = 4 * m2 * m3 := by grind
  refine ⟨by omega, by omega, ?_⟩
  intro heq
  have hspan_eq : (y3 - y1) * (2 * m3) = (2 * m2) * (2 * m3) := by omega
  have hy_span : y3 - y1 = 2 * m2 := by
    have hsub : (y3 - y1 - 2 * m2) * (2 * m3) = 0 := by grind
    rcases Int.mul_eq_zero.1 hsub with h | h <;> omega
  have hy1e : y1 = -m2 := by omega
  have hy3e : y3 = m2 := by omega
  by_cases hy2m : y2 = -m2 ∨ y2 = m2
  · left
    refine ⟨Or.inr hy1e, ?_, Or.inl hy3e⟩
    rcases hy2m with h | h
    · exact Or.inr h
    · exact Or.inl h
  · right
    have hy12s : 0 < y2 - y1 := by omega
    have hy23s : 0 < y3 - y2 := by omega
    rcases heq with hpos | hneg
    · have e1 : (y2 - y1) * (z3 - z2) = (y2 - y1) * (2 * m3) := by omega
      have e2 : (y3 - y2) * (z2 - z1) = -((y3 - y2) * (2 * m3)) := by omega
      have hz32 : z3 - z2 = 2 * m3 := by
        rcases Int.mul_eq_zero.1 (show (y2 - y1) * (z3 - z2 - 2 * m3) = 0 by grind) with h | h <;> omega
      have hz21 : z2 - z1 = -(2 * m3) := by
        rcases Int.mul_eq_zero.1 (show (y3 - y2) * (z2 - z1 + 2 * m3) = 0 by grind) with h | h <;> omega
      exact ⟨Or.inl (by omega), Or.inr (by omega), Or.inl (by omega)⟩
    · have e1 : (y2 - y1) * (z3 - z2) = -((y2 - y1) * (2 * m3)) := by omega
      have e2 : (y3 - y2) * (z2 - z1) = (y3 - y2) * (2 * m3) := by omega
      have hz32 : z3 - z2 = -(2 * m3) := by
        rcases Int.mul_eq_zero.1 (show (y2 - y1) * (z3 - z2 + 2 * m3) = 0 by grind) with h | h <;> omega
      have hz21 : z2 - z1 = 2 * m3 := by
        rcases Int.mul_eq_zero.1 (show (y3 - y2) * (z2 - z1 - 2 * m3) = 0 by grind) with h | h <;> omega
      exact ⟨Or.inr (by omega), Or.inl (by omega), Or.inr (by omega)⟩

theorem triDet_bound_and_eq {m2 m3 y1 z1 y2 z2 y3 z3 : Int}
    (hm2 : 0 < m2) (hm3 : 0 < m3)
    (hy1l : -m2 ≤ y1) (hy1r : y1 ≤ m2) (hz1l : -m3 ≤ z1) (hz1r : z1 ≤ m3)
    (hy2l : -m2 ≤ y2) (hy2r : y2 ≤ m2) (hz2l : -m3 ≤ z2) (hz2r : z2 ≤ m3)
    (hy3l : -m2 ≤ y3) (hy3r : y3 ≤ m2) (hz3l : -m3 ≤ z3) (hz3r : z3 ≤ m3) :
    -(4 * m2 * m3) ≤ triDet y1 z1 y2 z2 y3 z3 ∧
    triDet y1 z1 y2 z2 y3 z3 ≤ 4 * m2 * m3 ∧
    ((triDet y1 z1 y2 z2 y3 z3 = 4 * m2 * m3 ∨ triDet y1 z1 y2 z2 y3 z3 = -(4 * m2 * m3)) →
      ((y1 = m2 ∨ y1 = -m2) ∧ (y2 = m2 ∨ y2 = -m2) ∧ (y3 = m2 ∨ y3 = -m2)) ∨
      ((z1 = m3 ∨ z1 = -m3) ∧ (z2 = m3 ∨ z2 = -m3) ∧ (z3 = m3 ∨ z3 = -m3))) := by
  have p12 : triDet y2 z2 y1 z1 y3 z3 = -triDet y1 z1 y2 z2 y3 z3 := by dsimp [triDet]; grind
  have p23 : triDet y1 z1 y3 z3 y2 z2 = -triDet y1 z1 y2 z2 y3 z3 := by dsimp [triDet]; grind
  have p312 : triDet y3 z3 y1 z1 y2 z2 = triDet y1 z1 y2 z2 y3 z3 := by dsimp [triDet]; grind
  have p231 : triDet y2 z2 y3 z3 y1 z1 = triDet y1 z1 y2 z2 y3 z3 := by dsimp [triDet]; grind
  have p321 : triDet y3 z3 y2 z2 y1 z1 = -triDet y1 z1 y2 z2 y3 z3 := by dsimp [triDet]; grind
  by_cases h12 : y1 ≤ y2
  · by_cases h23 : y2 ≤ y3
    · exact triDet_sorted_bound_and_eq hm2 hm3 hy1l h12 h23 hy3r hz1l hz1r hz2l hz2r hz3l hz3r
    · by_cases h13 : y1 ≤ y3
      · have h := triDet_sorted_bound_and_eq hm2 hm3 hy1l h13 (by omega) hy2r hz1l hz1r hz3l hz3r hz2l hz2r
        rw [p23] at h
        refine ⟨by omega, by omega, fun heq => ?_⟩
        rcases h.2.2 (by rcases heq with h' | h'; exact Or.inr (by omega); exact Or.inl (by omega)) with
          ⟨a, b, c⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨a, c, b⟩
        · exact Or.inr ⟨a, c, b⟩
      · have h := triDet_sorted_bound_and_eq hm2 hm3 hy3l (by omega) h12 hy2r hz3l hz3r hz1l hz1r hz2l hz2r
        rw [p312] at h
        refine ⟨h.1, h.2.1, fun heq => ?_⟩
        rcases h.2.2 heq with ⟨a, b, c⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨b, c, a⟩
        · exact Or.inr ⟨b, c, a⟩
  · by_cases h13 : y1 ≤ y3
    · have h := triDet_sorted_bound_and_eq hm2 hm3 hy2l (by omega) h13 hy3r hz2l hz2r hz1l hz1r hz3l hz3r
      rw [p12] at h
      refine ⟨by omega, by omega, fun heq => ?_⟩
      rcases h.2.2 (by rcases heq with h' | h'; exact Or.inr (by omega); exact Or.inl (by omega)) with
        ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact Or.inl ⟨b, a, c⟩
      · exact Or.inr ⟨b, a, c⟩
    · by_cases h23 : y2 ≤ y3
      · have h := triDet_sorted_bound_and_eq hm2 hm3 hy2l h23 (by omega) hy1r hz2l hz2r hz3l hz3r hz1l hz1r
        rw [p231] at h
        refine ⟨h.1, h.2.1, fun heq => ?_⟩
        rcases h.2.2 heq with ⟨a, b, c⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨c, a, b⟩
        · exact Or.inr ⟨c, a, b⟩
      · have h := triDet_sorted_bound_and_eq hm2 hm3 hy3l (show y3 ≤ y2 by omega) (show y2 ≤ y1 by omega) hy1r hz3l hz3r hz2l hz2r hz1l hz1r
        rw [p321] at h
        refine ⟨by omega, by omega, fun heq => ?_⟩
        rcases h.2.2 (by rcases heq with h' | h'; exact Or.inr (by omega); exact Or.inl (by omega)) with
          ⟨a, b, c⟩ | ⟨a, b, c⟩
        · exact Or.inl ⟨c, b, a⟩
        · exact Or.inr ⟨c, b, a⟩

/-! ### Part 4.3: Universal `16*m1*m2*m3` Bound, Shifted Ceiling, and Exact Chiral Rigidity -/

theorem abs_mul_le {a b A B : Int} (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have hA : 0 ≤ A := by omega
  have hB : 0 ≤ B := by omega
  by_cases ha : 0 ≤ a
  · have p1 := Int.mul_le_mul_of_nonneg_left hb2 ha
    have p2 := Int.mul_le_mul_of_nonneg_left hb1 ha
    have p3 := Int.mul_le_mul_of_nonneg_right ha2 hB
    have p4 := Int.mul_le_mul_of_nonneg_right (show a ≤ A by omega) hB
    grind
  · have ha' : 0 ≤ -a := by omega
    have p1 := Int.mul_le_mul_of_nonneg_left hb2 ha'
    have p2 := Int.mul_le_mul_of_nonneg_left hb1 ha'
    have p3 := Int.mul_le_mul_of_nonneg_right (show -a ≤ A by omega) hB
    grind

theorem abs_mul_eq_pos {a b A B : Int} (hA : 0 < A) (hB : 0 < B)
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B)
    (heq : a * b = A * B) : (a = A ∧ b = B) ∨ (a = -A ∧ b = -B) := by
  by_cases ha : 0 < a
  · have hb : 0 < b := Int.pos_of_mul_pos_right (show 0 < a * b by have := Int.mul_pos hA hB; omega) ha
    have h1 : a = A := by
      by_cases hlt : a < A
      · have p1 := Int.mul_le_mul_of_nonneg_left hb2 (show 0 ≤ a by omega)
        have p2 := Int.mul_lt_mul_of_pos_right hlt hB
        omega
      · omega
    rw [h1] at heq
    have h2 : b = B := by
      rcases Int.mul_eq_zero.1 (show A * (b - B) = 0 by grind) with h | h <;> omega
    exact Or.inl ⟨h1, h2⟩
  · have ha0 : a < 0 := by
      by_cases h0 : a = 0
      · rw [h0] at heq; have := Int.mul_pos hA hB; omega
      · omega
    have hb0 : b < 0 := by
      have hpos : 0 < (-a) * (-b) := by have := Int.mul_pos hA hB; grind
      have := Int.pos_of_mul_pos_right hpos (by omega)
      omega
    have h1 : a = -A := by
      by_cases hlt : -a < A
      · have p1 := Int.mul_le_mul_of_nonneg_left (show -b ≤ B by omega) (show 0 ≤ -a by omega)
        have p2 := Int.mul_lt_mul_of_pos_right hlt hB
        grind
      · omega
    rw [h1] at heq
    have h2 : b = -B := by
      rcases Int.mul_eq_zero.1 (show A * (b + B) = 0 by grind) with h | h <;> omega
    exact Or.inr ⟨h1, h2⟩

theorem abs_mul_eq_neg {a b A B : Int} (hA : 0 < A) (hB : 0 < B)
    (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -B ≤ b) (hb2 : b ≤ B)
    (heq : a * b = -(A * B)) : (a = A ∧ b = -B) ∨ (a = -A ∧ b = B) := by
  have h := abs_mul_eq_pos hA hB ha1 ha2 (show -B ≤ -b by omega) (show -b ≤ B by omega) (by grind)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, by omega⟩
  · exact Or.inr ⟨h1, by omega⟩

theorem vol6_abs_le_16M {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4) :
    -(16 * m1 * m2 * m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
    vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ 16 * m1 * m2 * m3 := by
  rcases hb1 with ⟨hx1l, hx1r, hy1l, hy1r, hz1l, hz1r⟩
  rcases hb2 with ⟨hx2l, hx2r, hy2l, hy2r, hz2l, hz2r⟩
  rcases hb3 with ⟨hx3l, hx3r, hy3l, hy3r, hz3l, hz3r⟩
  rcases hb4 with ⟨hx4l, hx4r, hy4l, hy4r, hz4l, hz4r⟩
  let c1 := triDet y2 z2 y3 z3 y4 z4
  let c2 := -triDet y1 z1 y3 z3 y4 z4
  let c3 := triDet y1 z1 y2 z2 y4 z4
  let c4 := -triDet y1 z1 y2 z2 y3 z3
  obtain ⟨hvol, hcsum, hc12, hc13, hc14⟩ := vol6_cofactor_expansion x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4
  change vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(x1 * c1 + x2 * c2 + x3 * c3 + x4 * c4) at hvol
  change c1 + c2 + c3 + c4 = 0 at hcsum
  change c1 + c2 = (y1 - y2) * (z4 - z3) - (z1 - z2) * (y4 - y3) at hc12
  change c1 + c3 = (y3 - y1) * (z4 - z2) - (z3 - z1) * (y4 - y2) at hc13
  change c1 + c4 = (y1 - y4) * (z3 - z2) - (z1 - z4) * (y3 - y2) at hc14
  have t1 := triDet_bound_and_eq hm2 hm3 hy2l hy2r hz2l hz2r hy3l hy3r hz3l hz3r hy4l hy4r hz4l hz4r
  have t2 := triDet_bound_and_eq hm2 hm3 hy1l hy1r hz1l hz1r hy3l hy3r hz3l hz3r hy4l hy4r hz4l hz4r
  have t3 := triDet_bound_and_eq hm2 hm3 hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r hy4l hy4r hz4l hz4r
  have t4 := triDet_bound_and_eq hm2 hm3 hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r hy3l hy3r hz3l hz3r
  have q12a := abs_mul_le (A := 2 * m2) (B := 2 * m3) (by omega) (by omega) (by omega) (by omega)
    (a := y1 - y2) (b := z4 - z3)
  have q12b := abs_mul_le (A := 2 * m3) (B := 2 * m2) (by omega) (by omega) (by omega) (by omega)
    (a := z1 - z2) (b := y4 - y3)
  have q13a := abs_mul_le (A := 2 * m2) (B := 2 * m3) (by omega) (by omega) (by omega) (by omega)
    (a := y3 - y1) (b := z4 - z2)
  have q13b := abs_mul_le (A := 2 * m3) (B := 2 * m2) (by omega) (by omega) (by omega) (by omega)
    (a := z3 - z1) (b := y4 - y2)
  have q14a := abs_mul_le (A := 2 * m2) (B := 2 * m3) (by omega) (by omega) (by omega) (by omega)
    (a := y1 - y4) (b := z3 - z2)
  have q14b := abs_mul_le (A := 2 * m3) (B := 2 * m2) (by omega) (by omega) (by omega) (by omega)
    (a := z1 - z4) (b := y3 - y2)
  have h4eq : 2 * m2 * (2 * m3) = 4 * m2 * m3 := by grind
  have h4eq' : 2 * m3 * (2 * m2) = 4 * m2 * m3 := by grind
  have h8eq : 8 * m2 * m3 = 2 * (4 * m2 * m3) := by grind
  have h16eq : 16 * m2 * m3 = 2 * (8 * m2 * m3) := by grind
  have hc12_le : -(8 * m2 * m3) ≤ c1 + c2 ∧ c1 + c2 ≤ 8 * m2 * m3 := by omega
  have hc13_le : -(8 * m2 * m3) ≤ c1 + c3 ∧ c1 + c3 ≤ 8 * m2 * m3 := by omega
  have hc14_le : -(8 * m2 * m3) ≤ c1 + c4 ∧ c1 + c4 ≤ 8 * m2 * m3 := by omega
  -- Bound |x1*c1 + x2*c2 + x3*c3 + x4*c4| by m1 * (|c1| + |c2| + |c3| + |c4|) ≤ 16*m1*m2*m3
  have habs_sum : ∀ (s1 s2 s3 s4 : Int), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      (s3 = 1 ∨ s3 = -1) → (s4 = 1 ∨ s4 = -1) →
      s1 * c1 + s2 * c2 + s3 * c3 + s4 * c4 ≤ 16 * m2 * m3 := by
    intro s1 s2 s3 s4 h1 h2 h3 h4
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    rcases h3 with rfl | rfl <;> rcases h4 with rfl | rfl <;> omega
  have hstep : ∀ (x c : Int), -m1 ≤ x → x ≤ m1 →
      ∃ s : Int, (s = 1 ∨ s = -1) ∧ x * c ≤ m1 * (s * c) ∧ -(m1 * (s * c)) ≤ x * c := by
    intro x c hxl hxr
    by_cases hc : 0 ≤ c
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · have := Int.mul_le_mul_of_nonneg_right hxr hc; grind
      · have := Int.mul_le_mul_of_nonneg_right hxl hc; grind
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · have := Int.mul_le_mul_of_nonneg_right (show -m1 ≤ x by omega) (show 0 ≤ -c by omega); grind
      · have := Int.mul_le_mul_of_nonneg_right (show x ≤ m1 by omega) (show 0 ≤ -c by omega); grind
  obtain ⟨s1, hs1, h1u, h1l⟩ := hstep x1 c1 hx1l hx1r
  obtain ⟨s2, hs2, h2u, h2l⟩ := hstep x2 c2 hx2l hx2r
  obtain ⟨s3, hs3, h3u, h3l⟩ := hstep x3 c3 hx3l hx3r
  obtain ⟨s4, hs4, h4u, h4l⟩ := hstep x4 c4 hx4l hx4r
  have hS := habs_sum s1 s2 s3 s4 hs1 hs2 hs3 hs4
  have hmul := Int.mul_le_mul_of_nonneg_left hS (show 0 ≤ m1 by omega)
  have h16 : m1 * (16 * m2 * m3) = 16 * m1 * m2 * m3 := by grind
  have hdist : m1 * (s1 * c1 + s2 * c2 + s3 * c3 + s4 * c4) =
      m1 * (s1 * c1) + m1 * (s2 * c2) + m1 * (s3 * c3) + m1 * (s4 * c4) := by grind
  omega

/-! #### 4.3.2: Chiral Ceiling Configurations and Exact Rigidity -/

def ChiralPlus (m1 m2 m3 : Int) (vC vX vY vZ : Int × Int × Int) : Prop :=
  ∃ sx sy sz : Int, (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧ (sz = 1 ∨ sz = -1) ∧
    vC = (-sx * m1, sy * m2, -sz * m3) ∧
    vX = (sx * (m1 - 1), sy * m2, sz * m3) ∧
    vY = (sx * m1, -sy * (m2 - 1), -sz * m3) ∧
    vZ = (-sx * m1, -sy * m2, sz * (m3 - 1))

def ChiralMinus (m1 m2 m3 : Int) (vC vX vY vZ : Int × Int × Int) : Prop :=
  ∃ sx sy sz : Int, (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧ (sz = 1 ∨ sz = -1) ∧
    vC = (-sx * m1, sy * m2, -sz * m3) ∧
    vX = (sx * (m1 - 1), -sy * m2, -sz * m3) ∧
    vY = (-sx * m1, -sy * (m2 - 1), sz * m3) ∧
    vZ = (sx * m1, sy * m2, sz * (m3 - 1))

def ChiralCeilTuple (m1 m2 m3 : Int) (vC vX vY vZ : Int × Int × Int) : Prop :=
  ChiralPlus m1 m2 m3 vC vX vY vZ ∨ ChiralMinus m1 m2 m3 vC vX vY vZ

def IsChiralCeilSet (m1 m2 m3 : Int) (v1 v2 v3 v4 : Int × Int × Int) : Prop :=
  ∃ vC vX vY vZ : Int × Int × Int,
    ChiralCeilTuple m1 m2 m3 vC vX vY vZ ∧
    (v1 = vC ∨ v1 = vX ∨ v1 = vY ∨ v1 = vZ) ∧
    (v2 = vC ∨ v2 = vX ∨ v2 = vY ∨ v2 = vZ) ∧
    (v3 = vC ∨ v3 = vX ∨ v3 = vY ∨ v3 = vZ) ∧
    (v4 = vC ∨ v4 = vX ∨ v4 = vY ∨ v4 = vZ)

theorem chiralPlus_neg_z {m1 m2 m3 : Int} {vC vX vY vZ : Int × Int × Int}
    (h : ChiralPlus m1 m2 m3 (vC.1, vC.2.1, -vC.2.2) (vX.1, vX.2.1, -vX.2.2)
                             (vY.1, vY.2.1, -vY.2.2) (vZ.1, vZ.2.1, -vZ.2.2)) :
    ChiralPlus m1 m2 m3 vC vX vY vZ := by
  rcases h with ⟨sx, sy, sz, hsx, hsy, hsz, hC, hX, hY, hZ⟩
  rcases vC with ⟨xc, yc, zc⟩; rcases vX with ⟨xx, yx, zx⟩
  rcases vY with ⟨xy, yy, zy⟩; rcases vZ with ⟨xz, yz, zz⟩
  dsimp at hC hX hY hZ
  have h1 := Prod.mk.inj hC; have h1b := Prod.mk.inj h1.2
  have h2 := Prod.mk.inj hX; have h2b := Prod.mk.inj h2.2
  have h3 := Prod.mk.inj hY; have h3b := Prod.mk.inj h3.2
  have h4 := Prod.mk.inj hZ; have h4b := Prod.mk.inj h4.2
  refine ⟨sx, sy, -sz, hsx, hsy, by rcases hsz with rfl | rfl <;> omega, ?_, ?_, ?_, ?_⟩
  · congr 1; exact h1.1; congr 1; exact h1b.1; grind
  · congr 1; exact h2.1; congr 1; exact h2b.1; grind
  · congr 1; exact h3.1; congr 1; exact h3b.1; grind
  · congr 1; exact h4.1; congr 1; exact h4b.1; grind

theorem chiralMinus_neg_z {m1 m2 m3 : Int} {vC vX vY vZ : Int × Int × Int}
    (h : ChiralMinus m1 m2 m3 (vC.1, vC.2.1, -vC.2.2) (vX.1, vX.2.1, -vX.2.2)
                              (vY.1, vY.2.1, -vY.2.2) (vZ.1, vZ.2.1, -vZ.2.2)) :
    ChiralMinus m1 m2 m3 vC vX vY vZ := by
  rcases h with ⟨sx, sy, sz, hsx, hsy, hsz, hC, hX, hY, hZ⟩
  rcases vC with ⟨xc, yc, zc⟩; rcases vX with ⟨xx, yx, zx⟩
  rcases vY with ⟨xy, yy, zy⟩; rcases vZ with ⟨xz, yz, zz⟩
  dsimp at hC hX hY hZ
  have h1 := Prod.mk.inj hC; have h1b := Prod.mk.inj h1.2
  have h2 := Prod.mk.inj hX; have h2b := Prod.mk.inj h2.2
  have h3 := Prod.mk.inj hY; have h3b := Prod.mk.inj h3.2
  have h4 := Prod.mk.inj hZ; have h4b := Prod.mk.inj h4.2
  refine ⟨sx, sy, -sz, hsx, hsy, by rcases hsz with rfl | rfl <;> omega, ?_, ?_, ?_, ?_⟩
  · congr 1; exact h1.1; congr 1; exact h1b.1; grind
  · congr 1; exact h2.1; congr 1; exact h2b.1; grind
  · congr 1; exact h3.1; congr 1; exact h3b.1; grind
  · congr 1; exact h4.1; congr 1; exact h4b.1; grind

theorem isChiralCeilSet_neg_z {m1 m2 m3 : Int} {v1 v2 v3 v4 : Int × Int × Int}
    (h : IsChiralCeilSet m1 m2 m3 (v1.1, v1.2.1, -v1.2.2) (v2.1, v2.2.1, -v2.2.2)
                                  (v3.1, v3.2.1, -v3.2.2) (v4.1, v4.2.1, -v4.2.2)) :
    IsChiralCeilSet m1 m2 m3 v1 v2 v3 v4 := by
  rcases h with ⟨vC, vX, vY, vZ, htup, hm1, hm2, hm3, hm4⟩
  let vC' := (vC.1, vC.2.1, -vC.2.2)
  let vX' := (vX.1, vX.2.1, -vX.2.2)
  let vY' := (vY.1, vY.2.1, -vY.2.2)
  let vZ' := (vZ.1, vZ.2.1, -vZ.2.2)
  have htup' : ChiralCeilTuple m1 m2 m3 vC' vX' vY' vZ' := by
    rcases htup with hp | hm
    · left; exact chiralPlus_neg_z (by simpa [vC', vX', vY', vZ'] using hp)
    · right; exact chiralMinus_neg_z (by simpa [vC', vX', vY', vZ'] using hm)
  have lift : ∀ (u w : Int × Int × Int), (u.1, u.2.1, -u.2.2) = w → u = (w.1, w.2.1, -w.2.2) := by
    intro u w heq; rcases u with ⟨a, b, c⟩; rcases w with ⟨a', b', c'⟩
    dsimp at heq ⊢; have h1 := Prod.mk.inj heq; have h2 := Prod.mk.inj h1.2
    congr 1; exact h1.1; congr 1; exact h2.1; omega
  refine ⟨vC', vX', vY', vZ', htup', ?_, ?_, ?_, ?_⟩
  · rcases hm1 with h | h | h | h
    · exact Or.inl (lift _ _ h)
    · exact Or.inr (Or.inl (lift _ _ h))
    · exact Or.inr (Or.inr (Or.inl (lift _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (lift _ _ h)))
  · rcases hm2 with h | h | h | h
    · exact Or.inl (lift _ _ h)
    · exact Or.inr (Or.inl (lift _ _ h))
    · exact Or.inr (Or.inr (Or.inl (lift _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (lift _ _ h)))
  · rcases hm3 with h | h | h | h
    · exact Or.inl (lift _ _ h)
    · exact Or.inr (Or.inl (lift _ _ h))
    · exact Or.inr (Or.inr (Or.inl (lift _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (lift _ _ h)))
  · rcases hm4 with h | h | h | h
    · exact Or.inl (lift _ _ h)
    · exact Or.inr (Or.inl (lift _ _ h))
    · exact Or.inr (Or.inr (Or.inl (lift _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (lift _ _ h)))

theorem isChiralCeilSet_perm {m1 m2 m3 : Int} {v1 v2 v3 v4 : Int × Int × Int}
    (h : IsChiralCeilSet m1 m2 m3 v1 v2 v3 v4) :
    IsChiralCeilSet m1 m2 m3 v1 v3 v2 v4 ∧
    IsChiralCeilSet m1 m2 m3 v1 v4 v3 v2 ∧
    IsChiralCeilSet m1 m2 m3 v2 v1 v3 v4 ∧
    IsChiralCeilSet m1 m2 m3 v3 v2 v1 v4 ∧
    IsChiralCeilSet m1 m2 m3 v4 v2 v3 v1 := by
  rcases h with ⟨vC, vX, vY, vZ, ht, h1, h2, h3, h4⟩
  exact ⟨⟨vC, vX, vY, vZ, ht, h1, h3, h2, h4⟩,
         ⟨vC, vX, vY, vZ, ht, h1, h4, h3, h2⟩,
         ⟨vC, vX, vY, vZ, ht, h2, h1, h3, h4⟩,
         ⟨vC, vX, vY, vZ, ht, h3, h2, h1, h4⟩,
         ⟨vC, vX, vY, vZ, ht, h4, h2, h3, h1⟩⟩

theorem mk3_eq {a b c a' b' c' : Int} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    (a, b, c) = (a', b', c') := by rw [h1, h2, h3]

theorem chiral_case_alpha {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 sx : Int}
    (hm2 : 2 ≤ m2) (_hm3 : 2 ≤ m3)
    (hy1l : -m2 ≤ y1) (hy1r : y1 ≤ m2) (hz1l : -m3 ≤ z1) (hz1r : z1 ≤ m3)
    (hy2l : -m2 ≤ y2) (hy2r : y2 ≤ m2) (hz2l : -m3 ≤ z2) (hz2r : z2 ≤ m3)
    (hy3l : -m2 ≤ y3) (hy3r : y3 ≤ m2) (_hz3l : -m3 ≤ z3) (_hz3r : z3 ≤ m3)
    (hy4l : -m2 ≤ y4) (hy4r : y4 ≤ m2) (_hz4l : -m3 ≤ z4) (_hz4r : z4 ≤ m3)
    (hsx : sx = 1 ∨ sx = -1)
    (hx1e : x1 = sx * (m1 - 1)) (hx2e : x2 = sx * m1) (hx3e : x3 = -sx * m1) (hx4e : x4 = -sx * m1)
    (hy1_ext : y1 = m2 ∨ y1 = -m2)
    (h1 : (y1 - y2 = 2 * m2 - 1 ∧ z4 - z3 = 2 * m3 - 1) ∨
          (y1 - y2 = -(2 * m2 - 1) ∧ z4 - z3 = -(2 * m3 - 1)))
    (h2 : (z1 - z2 = 2 * m3 ∧ y4 - y3 = -(2 * m2)) ∨
          (z1 - z2 = -(2 * m3) ∧ y4 - y3 = 2 * m2))
    (htri : -((y3 - y1) * (z4 - z1) - (z3 - z1) * (y4 - y1)) = 4 * m2 * m3) :
    IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4) := by
  rcases h1 with ⟨hy12, hz43⟩ | ⟨hy12, hz43⟩ <;> rcases h2 with ⟨hz12, hy43⟩ | ⟨hz12, hy43⟩
  · have hyz : y1 = m2 ∧ y2 = -(m2 - 1) ∧ z1 = m3 ∧ z2 = -m3 ∧ y3 = m2 ∧ y4 = -m2 := by
      rcases hy1_ext with h | h <;> omega
    have hz34 : z3 = -m3 ∧ z4 = m3 - 1 := by
      have hmul : (z3 + m3) * (2 * m2) = 0 := by grind
      rcases Int.mul_eq_zero.1 hmul with h | h <;> omega
    exact ⟨(x3, y3, z3), (x1, y1, z1), (x2, y2, z2), (x4, y4, z4),
      Or.inl ⟨sx, 1, 1, hsx, Or.inl rfl, Or.inl rfl,
        mk3_eq hx3e (by omega) (by omega), mk3_eq hx1e (by omega) (by omega),
        mk3_eq hx2e (by omega) (by omega), mk3_eq hx4e (by omega) (by omega)⟩,
      Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩
  · have hyz : y1 = m2 ∧ y2 = -(m2 - 1) ∧ z1 = -m3 ∧ z2 = m3 ∧ y3 = -m2 ∧ y4 = m2 := by
      rcases hy1_ext with h | h <;> omega
    have hz34 : z4 = m3 ∧ z3 = -(m3 - 1) := by
      have hmul : (z4 - m3) * (2 * m2) = 0 := by grind
      rcases Int.mul_eq_zero.1 hmul with h | h <;> omega
    exact ⟨(x4, y4, z4), (x1, y1, z1), (x2, y2, z2), (x3, y3, z3),
      Or.inl ⟨sx, 1, -1, hsx, Or.inl rfl, Or.inr rfl,
        mk3_eq hx4e (by omega) (by omega), mk3_eq hx1e (by omega) (by omega),
        mk3_eq hx2e (by omega) (by omega), mk3_eq hx3e (by omega) (by omega)⟩,
      Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
  · have hyz : y1 = -m2 ∧ y2 = m2 - 1 ∧ z1 = m3 ∧ z2 = -m3 ∧ y3 = m2 ∧ y4 = -m2 := by
      rcases hy1_ext with h | h <;> omega
    have hz34 : z4 = -m3 ∧ z3 = m3 - 1 := by
      have hmul : (z4 + m3) * (2 * m2) = 0 := by grind
      rcases Int.mul_eq_zero.1 hmul with h | h <;> omega
    exact ⟨(x4, y4, z4), (x1, y1, z1), (x2, y2, z2), (x3, y3, z3),
      Or.inl ⟨sx, -1, 1, hsx, Or.inr rfl, Or.inl rfl,
        mk3_eq hx4e (by omega) (by omega), mk3_eq hx1e (by omega) (by omega),
        mk3_eq hx2e (by omega) (by omega), mk3_eq hx3e (by omega) (by omega)⟩,
      Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl⟩
  · have hyz : y1 = -m2 ∧ y2 = m2 - 1 ∧ z1 = -m3 ∧ z2 = m3 ∧ y3 = -m2 ∧ y4 = m2 := by
      rcases hy1_ext with h | h <;> omega
    have hz34 : z3 = m3 ∧ z4 = -(m3 - 1) := by
      have hmul : (z3 - m3) * (2 * m2) = 0 := by grind
      rcases Int.mul_eq_zero.1 hmul with h | h <;> omega
    exact ⟨(x3, y3, z3), (x1, y1, z1), (x2, y2, z2), (x4, y4, z4),
      Or.inl ⟨sx, -1, -1, hsx, Or.inr rfl, Or.inr rfl,
        mk3_eq hx3e (by omega) (by omega), mk3_eq hx1e (by omega) (by omega),
        mk3_eq hx2e (by omega) (by omega), mk3_eq hx4e (by omega) (by omega)⟩,
      Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl, Or.inr (Or.inr (Or.inr rfl))⟩

theorem chiral_case_beta {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 sx : Int}
    (_hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hy1l : -m2 ≤ y1) (hy1r : y1 ≤ m2) (hz1l : -m3 ≤ z1) (hz1r : z1 ≤ m3)
    (hy2l : -m2 ≤ y2) (hy2r : y2 ≤ m2) (hz2l : -m3 ≤ z2) (hz2r : z2 ≤ m3)
    (_hy3l : -m2 ≤ y3) (_hy3r : y3 ≤ m2) (hz3l : -m3 ≤ z3) (hz3r : z3 ≤ m3)
    (_hy4l : -m2 ≤ y4) (_hy4r : y4 ≤ m2) (hz4l : -m3 ≤ z4) (hz4r : z4 ≤ m3)
    (hsx : sx = 1 ∨ sx = -1)
    (hx1e : x1 = sx * (m1 - 1)) (hx2e : x2 = sx * m1) (hx3e : x3 = -sx * m1) (hx4e : x4 = -sx * m1)
    (hz1_ext : z1 = m3 ∨ z1 = -m3)
    (h1 : (y1 - y2 = 2 * m2 ∧ z4 - z3 = 2 * m3) ∨
          (y1 - y2 = -(2 * m2) ∧ z4 - z3 = -(2 * m3)))
    (h2 : (z1 - z2 = 2 * m3 - 1 ∧ y4 - y3 = -(2 * m2 - 1)) ∨
          (z1 - z2 = -(2 * m3 - 1) ∧ y4 - y3 = 2 * m2 - 1))
    (htri : -((y3 - y1) * (z4 - z1) - (z3 - z1) * (y4 - y1)) = 4 * m2 * m3) :
    IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4) := by
  rcases h1 with ⟨hy12, hz43⟩ | ⟨hy12, hz43⟩ <;> rcases h2 with ⟨hz12, hy43⟩ | ⟨hz12, hy43⟩
  · have hyz : y1 = m2 ∧ y2 = -m2 ∧ z1 = m3 ∧ z2 = -(m3 - 1) ∧ z3 = -m3 ∧ z4 = m3 := by
      rcases hz1_ext with h | h <;> omega
    have hy34 : y4 = -m2 ∧ y3 = m2 - 1 := by
      have hmul : (y4 + m2) * (2 * m3) = 0 := by grind
      rcases Int.mul_eq_zero.1 hmul with h | h <;> omega
    exact ⟨(x4, y4, z4), (x1, y1, z1), (x3, y3, z3), (x2, y2, z2),
      Or.inr ⟨sx, -1, -1, hsx, Or.inr rfl, Or.inr rfl,
        mk3_eq hx4e (by omega) (by omega), mk3_eq hx1e (by omega) (by omega),
        mk3_eq hx3e (by omega) (by omega), mk3_eq hx2e (by omega) (by omega)⟩,
      Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
  · have hyz : y1 = m2 ∧ y2 = -m2 ∧ z1 = -m3 ∧ z2 = m3 - 1 ∧ z3 = -m3 ∧ z4 = m3 := by
      rcases hz1_ext with h | h <;> omega
    have hy34 : y3 = -m2 ∧ y4 = m2 - 1 := by
      have hmul : (y3 + m2) * (2 * m3) = 0 := by grind
      rcases Int.mul_eq_zero.1 hmul with h | h <;> omega
    exact ⟨(x3, y3, z3), (x1, y1, z1), (x4, y4, z4), (x2, y2, z2),
      Or.inr ⟨sx, -1, 1, hsx, Or.inr rfl, Or.inl rfl,
        mk3_eq hx3e (by omega) (by omega), mk3_eq hx1e (by omega) (by omega),
        mk3_eq hx4e (by omega) (by omega), mk3_eq hx2e (by omega) (by omega)⟩,
      Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · have hyz : y1 = -m2 ∧ y2 = m2 ∧ z1 = m3 ∧ z2 = -(m3 - 1) ∧ z3 = m3 ∧ z4 = -m3 := by
      rcases hz1_ext with h | h <;> omega
    have hy34 : y3 = m2 ∧ y4 = -(m2 - 1) := by
      have hmul : (y3 - m2) * (2 * m3) = 0 := by grind
      rcases Int.mul_eq_zero.1 hmul with h | h <;> omega
    exact ⟨(x3, y3, z3), (x1, y1, z1), (x4, y4, z4), (x2, y2, z2),
      Or.inr ⟨sx, 1, -1, hsx, Or.inl rfl, Or.inr rfl,
        mk3_eq hx3e (by omega) (by omega), mk3_eq hx1e (by omega) (by omega),
        mk3_eq hx4e (by omega) (by omega), mk3_eq hx2e (by omega) (by omega)⟩,
      Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl)), Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  · have hyz : y1 = -m2 ∧ y2 = m2 ∧ z1 = -m3 ∧ z2 = m3 - 1 ∧ z3 = m3 ∧ z4 = -m3 := by
      rcases hz1_ext with h | h <;> omega
    have hy34 : y4 = m2 ∧ y3 = -(m2 - 1) := by
      have hmul : (y4 - m2) * (2 * m3) = 0 := by grind
      rcases Int.mul_eq_zero.1 hmul with h | h <;> omega
    exact ⟨(x4, y4, z4), (x1, y1, z1), (x3, y3, z3), (x2, y2, z2),
      Or.inr ⟨sx, 1, 1, hsx, Or.inl rfl, Or.inl rfl,
        mk3_eq hx4e (by omega) (by omega), mk3_eq hx1e (by omega) (by omega),
        mk3_eq hx3e (by omega) (by omega), mk3_eq hx2e (by omega) (by omega)⟩,
      Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl)), Or.inl rfl⟩

/-- Canonical 2+2 case (`c1 ≥ 0, c2 ≥ 0, c3 ≤ 0, c4 ≤ 0`, `|x1| ≤ m1 - 1`, shifted y and z):
    proves `|vol6| ≤ Ceiling3D` and exact equality rigidity to `IsChiralCeilSet`. -/
theorem vol6_shifted_22_bound_and_eq {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int}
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
    -(Ceiling3D m1 m2 m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
    vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ Ceiling3D m1 m2 m3 ∧
    ((vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3 ∨
      vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) →
      IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4)) := by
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
  -- Bound |x1*c1 + x2*c2 + x3*c3 + x4*c4| ≤ (2*m1 - 1)*(c1 + c2) + c2
  have hx1u : x1 * c1 ≤ (m1 - 1) * c1 := Int.mul_le_mul_of_nonneg_right hx1r hc1
  have hx1d : -((m1 - 1) * c1) ≤ x1 * c1 := by
    have := Int.mul_le_mul_of_nonneg_right hx1l hc1; grind
  have hx2u : x2 * c2 ≤ m1 * c2 := Int.mul_le_mul_of_nonneg_right hx2r hc2
  have hx2d : -(m1 * c2) ≤ x2 * c2 := by
    have := Int.mul_le_mul_of_nonneg_right hx2l hc2; grind
  have hx3u : x3 * c3 ≤ m1 * (-c3) := by
    have := Int.mul_le_mul_of_nonneg_right hx3l (show 0 ≤ -c3 by omega); grind
  have hx3d : -(m1 * (-c3)) ≤ x3 * c3 := by
    have := Int.mul_le_mul_of_nonneg_right hx3r (show 0 ≤ -c3 by omega); grind
  have hx4u : x4 * c4 ≤ m1 * (-c4) := by
    have := Int.mul_le_mul_of_nonneg_right hx4l (show 0 ≤ -c4 by omega); grind
  have hx4d : -(m1 * (-c4)) ≤ x4 * c4 := by
    have := Int.mul_le_mul_of_nonneg_right hx4r (show 0 ≤ -c4 by omega); grind
  have hlin_sum : (m1 - 1) * c1 + m1 * c2 + m1 * (-c3) + m1 * (-c4) = (2 * m1 - 1) * (c1 + c2) + c2 := by
    grind
  -- Bound c2, -c3, -c4 ≤ 4*m2*m3
  have t2 := triDet_bound_and_eq (by omega) (by omega) hy1l hy1r hz1l hz1r hy3l hy3r hz3l hz3r hy4l hy4r hz4l hz4r
  have t3 := triDet_bound_and_eq (by omega) (by omega) hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r hy4l hy4r hz4l hz4r
  have t4 := triDet_bound_and_eq (by omega) (by omega) hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r hy3l hy3r hz3l hz3r
  have hc2_le : c2 ≤ 4 * m2 * m3 := by omega
  have hc3_le : -c3 ≤ 4 * m2 * m3 := by omega
  have hc4_le : -c4 ≤ 4 * m2 * m3 := by omega
  -- Bound c1 + c2 = (y1 - y2)*(z4 - z3) - (z1 - z2)*(y4 - y3) ≤ (2*m2 - 1)*(2*m3 - 1) + 4*m2*m3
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
  have hmul_12 : (2 * m1 - 1) * (c1 + c2) ≤ (2 * m1 - 1) * B12 :=
    Int.mul_le_mul_of_nonneg_left hc12_bound (by omega)
  refine ⟨by omega, by omega, ?_⟩
  -- Equality rigidity!
  intro heq
  have hc2_eq : c2 = 4 * m2 * m3 := by omega
  have hc12_eq : c1 + c2 = B12 := by
    have hmul_eq : (2 * m1 - 1) * (c1 + c2) = (2 * m1 - 1) * B12 := by omega
    have hsub : (2 * m1 - 1) * (c1 + c2 - B12) = 0 := by rw [Int.mul_sub]; omega
    rcases Int.mul_eq_zero.1 hsub with h | h <;> omega
  have hc1_pos : 0 < c1 := by
    have h1 : c1 = (2 * m2 - 1) * (2 * m3 - 1) := by dsimp [B12] at hc12_eq; omega
    have := Int.mul_pos (show 0 < 2 * m2 - 1 by omega) (show 0 < 2 * m3 - 1 by omega)
    omega
  have hc2_pos : 0 < c2 := by have := Int.mul_pos (show 0 < m2 by omega) (show 0 < m3 by omega); omega
  have hc3_neg : c3 < 0 := by omega
  have hc4_neg : c4 < 0 := by omega
  -- Lock all four x-coordinates to (sx*(m1-1), sx*m1, -sx*m1, -sx*m1)!
  have hx_lock : ∃ sx : Int, (sx = 1 ∨ sx = -1) ∧
      x1 = sx * (m1 - 1) ∧ x2 = sx * m1 ∧ x3 = -sx * m1 ∧ x4 = -sx * m1 := by
    rcases heq with hpos | hneg
    · refine ⟨-1, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · have e1 : x1 * c1 = -((m1 - 1) * c1) := by omega
        have h0 : (x1 + (m1 - 1)) * c1 = 0 := by rw [Int.add_mul]; omega
        rcases Int.mul_eq_zero.1 h0 with h | h <;> omega
      · have e2 : x2 * c2 = -(m1 * c2) := by omega
        have h0 : (x2 + m1) * c2 = 0 := by rw [Int.add_mul]; omega
        rcases Int.mul_eq_zero.1 h0 with h | h <;> omega
      · have e3 : x3 * c3 = -(m1 * (-c3)) := by omega
        rw [Int.mul_neg] at e3
        have h0 : (x3 - m1) * c3 = 0 := by rw [Int.sub_mul]; omega
        rcases Int.mul_eq_zero.1 h0 with h | h <;> omega
      · have e4 : x4 * c4 = -(m1 * (-c4)) := by omega
        have hneg : m1 * (-c4) = -(m1 * c4) := Int.mul_neg m1 c4
        rw [hneg] at e4
        have h0 : (x4 - m1) * c4 = 0 := by rw [Int.sub_mul]; omega
        rcases Int.mul_eq_zero.1 h0 with h | h <;> omega
    · refine ⟨1, Or.inl rfl, ?_, ?_, ?_, ?_⟩
      · have e1 : x1 * c1 = (m1 - 1) * c1 := by omega
        have h0 : (x1 - (m1 - 1)) * c1 = 0 := by rw [Int.sub_mul]; omega
        rcases Int.mul_eq_zero.1 h0 with h | h <;> omega
      · have e2 : x2 * c2 = m1 * c2 := by omega
        have h0 : (x2 - m1) * c2 = 0 := by rw [Int.sub_mul]; omega
        rcases Int.mul_eq_zero.1 h0 with h | h <;> omega
      · have e3 : x3 * c3 = m1 * (-c3) := by omega
        have hneg : m1 * (-c3) = -(m1 * c3) := Int.mul_neg m1 c3
        rw [hneg] at e3
        have h0 : (x3 + m1) * c3 = 0 := by rw [Int.add_mul]; omega
        rcases Int.mul_eq_zero.1 h0 with h | h <;> omega
      · have e4 : x4 * c4 = m1 * (-c4) := by omega
        have hneg : m1 * (-c4) = -(m1 * c4) := Int.mul_neg m1 c4
        rw [hneg] at e4
        have h0 : (x4 + m1) * c4 = 0 := by rw [Int.add_mul]; omega
        rcases Int.mul_eq_zero.1 h0 with h | h <;> omega
  obtain ⟨sx, hsx, hx1e, hx2e, hx3e, hx4e⟩ := hx_lock
  -- Triangle equality on c2 = -triDet y1 z1 y3 z3 y4 z4 = 4*m2*m3
  have ht2_eq := t2.2.2 (Or.inr (by omega))
  -- Split on the 4 cases of (hy_pair, hz_pair) — only (inl, inl) and (inr, inr) survive!
  rcases hy_pair with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hz_pair with ⟨hb1', hb2'⟩ | ⟨hb1', hb2'⟩
  · -- Case α: |y1-y2| = 2m2-1, |z4-z3| = 2m3-1, |z1-z2| = 2m3, |y4-y3| = 2m2
    have p1 := abs_mul_le ha1 ha2 hb1' hb2'
    have p2 := abs_mul_le (a := z1 - z2) (b := y4 - y3) (A := 2 * m3) (B := 2 * m2)
      (by omega) (by omega) (by omega) (by omega)
    have h4eq : 2 * m3 * (2 * m2) = 4 * m2 * m3 := by grind
    have e1 : (y1 - y2) * (z4 - z3) = (2 * m2 - 1) * (2 * m3 - 1) := by dsimp [B12] at hc12_eq; omega
    have e2 : (z1 - z2) * (y4 - y3) = -(2 * m3 * (2 * m2)) := by dsimp [B12] at hc12_eq; omega
    have h1 := abs_mul_eq_pos (by omega) (by omega) ha1 ha2 hb1' hb2' e1
    have h2 := abs_mul_eq_neg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e2
    have hy1_ext : y1 = m2 ∨ y1 = -m2 := by
      rcases ht2_eq with ⟨hy1', _, _⟩ | ⟨_, hz3', hz4'⟩
      · exact hy1'
      · exfalso; rcases h1 with ⟨_, hz'⟩ | ⟨_, hz'⟩ <;>
        rcases hz3' with h3 | h3 <;> rcases hz4' with h4 | h4 <;> omega
    exact chiral_case_alpha hm2 hm3 hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r
      hy3l hy3r hz3l hz3r hy4l hy4r hz4l hz4r hsx hx1e hx2e hx3e hx4e hy1_ext h1 h2 hc2_eq
  · -- Cross case (inl, inr): strictly smaller by 1!
    exfalso
    have p1 := abs_mul_le (A := 2 * m2 - 1) (B := 2 * m3) ha1 ha2 (by omega) (by omega) (b := z4 - z3)
    have p2 := abs_mul_le (A := 2 * m3 - 1) (B := 2 * m2) hb1' hb2' (by omega) (by omega) (b := y4 - y3)
    dsimp [B12] at hc12_eq; grind
  · -- Cross case (inr, inl): strictly smaller by 1!
    exfalso
    have p1 := abs_mul_le (A := 2 * m2) (B := 2 * m3 - 1) (by omega) (by omega) hb1' hb2' (a := y1 - y2)
    have p2 := abs_mul_le (A := 2 * m3) (B := 2 * m2 - 1) (by omega) (by omega) ha1 ha2 (a := z1 - z2)
    dsimp [B12] at hc12_eq; grind
  · -- Case β: |y1-y2| = 2m2, |z4-z3| = 2m3, |z1-z2| = 2m3-1, |y4-y3| = 2m2-1 -> ChiralMinus!
    have p1 := abs_mul_le (a := y1 - y2) (b := z4 - z3) (A := 2 * m2) (B := 2 * m3)
      (by omega) (by omega) (by omega) (by omega)
    have p2 := abs_mul_le hb1' hb2' ha1 ha2
    have h4eq : 2 * m2 * (2 * m3) = 4 * m2 * m3 := by grind
    have hcomm : (2 * m3 - 1) * (2 * m2 - 1) = (2 * m2 - 1) * (2 * m3 - 1) := Int.mul_comm _ _
    have e1 : (y1 - y2) * (z4 - z3) = 2 * m2 * (2 * m3) := by dsimp [B12] at hc12_eq; omega
    have e2 : (z1 - z2) * (y4 - y3) = -((2 * m3 - 1) * (2 * m2 - 1)) := by dsimp [B12] at hc12_eq; omega
    have h1 := abs_mul_eq_pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e1
    have h2 := abs_mul_eq_neg (by omega) (by omega) hb1' hb2' ha1 ha2 e2
    have hz1_ext : z1 = m3 ∨ z1 = -m3 := by
      rcases ht2_eq with ⟨_, hy3', hy4'⟩ | ⟨hz1', _, _⟩
      · exfalso; rcases h2 with ⟨_, hy'⟩ | ⟨_, hy'⟩ <;>
        rcases hy3' with h3 | h3 <;> rcases hy4' with h4 | h4 <;> omega
      · exact hz1'
    exact chiral_case_beta hm2 hm3 hy1l hy1r hz1l hz1r hy2l hy2r hz2l hz2r
      hy3l hy3r hz3l hz3r hy4l hy4r hz4l hz4r hsx hx1e hx2e hx3e hx4e hz1_ext h1 h2 hc2_eq

/-- General shifted bound + exact chiral rigidity assuming `|x1| ≤ m1 - 1` (all 16 cofactor sign splits). -/
theorem vol6_shifted_x1_bound_and_eq {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int}
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4)
    (hx1l : -(m1 - 1) ≤ x1) (hx1r : x1 ≤ m1 - 1)
    (hy_sh : (-(m2 - 1) ≤ y1 ∧ y1 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y2 ∧ y2 ≤ m2 - 1) ∨
             (-(m2 - 1) ≤ y3 ∧ y3 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y4 ∧ y4 ≤ m2 - 1))
    (hz_sh : (-(m3 - 1) ≤ z1 ∧ z1 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z2 ∧ z2 ≤ m3 - 1) ∨
             (-(m3 - 1) ≤ z3 ∧ z3 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z4 ∧ z4 ≤ m3 - 1)) :
    -(Ceiling3D m1 m2 m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
    vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ Ceiling3D m1 m2 m3 ∧
    ((vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3 ∨
      vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) →
      IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4)) := by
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
  have h8lt : 8 * m1 * m2 * m3 < Ceiling3D m1 m2 m3 := by
    dsimp [Ceiling3D]
    have p1 := Int.mul_pos (show 0 < 2 * m1 - 1 by omega) (show 0 < 2 * m2 - 1 by omega)
    have p2 := Int.mul_pos p1 (show 0 < 2 * m3 - 1 by omega)
    omega
  -- Helper for 3+1 and 4+0 splits: any bound |x1*c1+x2*c2+x3*c3+x4*c4| ≤ 8*m1*m2*m3 closes immediately!
  have close8 : (-(8 * m1 * m2 * m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
                 vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ 8 * m1 * m2 * m3) →
      -(Ceiling3D m1 m2 m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
      vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ Ceiling3D m1 m2 m3 ∧
      ((vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3 ∨
        vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) →
        IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4)) := by
    intro ⟨hl, hu⟩; exact ⟨by omega, by omega, fun heq => by omega⟩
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
      -(Ceiling3D m1 m2 m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
      vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ Ceiling3D m1 m2 m3 ∧
      ((vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3 ∨
        vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) →
        IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4)) := by
    rintro ⟨s1, s2, s3, s4⟩
    have hv_neg : vol6 x1 y1 (-z1) x2 y2 (-z2) x3 y3 (-z3) x4 y4 (-z4) =
                  -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have hc1' : 0 ≤ triDet y2 (-z2) y3 (-z3) y4 (-z4) := by dsimp [triDet] at s1 ⊢; grind
    have hc2' : 0 ≤ -triDet y1 (-z1) y3 (-z3) y4 (-z4) := by dsimp [triDet] at s2 ⊢; grind
    have hc3' : triDet y1 (-z1) y2 (-z2) y4 (-z4) ≤ 0 := by dsimp [triDet] at s3 ⊢; grind
    have hc4' : -triDet y1 (-z1) y2 (-z2) y3 (-z3) ≤ 0 := by dsimp [triDet] at s4 ⊢; grind
    have h := vol6_shifted_22_bound_and_eq hm1 hm2 hm3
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
    refine ⟨by omega, by omega, fun heq => ?_⟩
    exact isChiralCeilSet_neg_z (h.2.2 (by rcases heq with e | e; exact Or.inr (by omega); exact Or.inl (by omega)))
  -- Helper: swap v2 <-> v3 (note: swaps c2, c3 AND negates ALL c_i! So c1≥0,c3≥0,c2≤0,c4≤0 -> negated c' has c1'≤0,c2'≤0,c3'≥0,c4'≥0)
  have swap23 : ∀ (hc1' : 0 ≤ c1) (hc3' : 0 ≤ c3) (hc2' : c2 ≤ 0) (hc4' : c4 ≤ 0),
      -(Ceiling3D m1 m2 m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
      vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ Ceiling3D m1 m2 m3 ∧
      ((vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3 ∨
        vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) →
        IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4)) := by
    intro s1 s3 s2 s4
    -- Swap v2 <-> v3 AND negate z -> preserves all signs!
    have hv_eq : vol6 x1 y1 (-z1) x3 y3 (-z3) x2 y2 (-z2) x4 y4 (-z4) =
                 vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have p1 : 0 ≤ triDet y3 (-z3) y2 (-z2) y4 (-z4) := by dsimp [triDet] at s1 ⊢; grind
    have p2 : 0 ≤ -triDet y1 (-z1) y2 (-z2) y4 (-z4) := by dsimp [triDet] at s3 ⊢; grind
    have p3 : triDet y1 (-z1) y3 (-z3) y4 (-z4) ≤ 0 := by dsimp [triDet] at s2 ⊢; grind
    have p4 : -triDet y1 (-z1) y3 (-z3) y2 (-z2) ≤ 0 := by dsimp [triDet] at s4 ⊢; grind
    have h := vol6_shifted_22_bound_and_eq hm1 hm2 hm3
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
    exact ⟨h.1, h.2.1, fun heq => (isChiralCeilSet_perm (isChiralCeilSet_neg_z (h.2.2 heq))).1⟩
  have swap24 : ∀ (hc1' : 0 ≤ c1) (hc4' : 0 ≤ c4) (hc2' : c2 ≤ 0) (hc3' : c3 ≤ 0),
      -(Ceiling3D m1 m2 m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
      vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ Ceiling3D m1 m2 m3 ∧
      ((vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3 ∨
        vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) →
        IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4)) := by
    intro s1 s4 s2 s3
    have hv_eq : vol6 x1 y1 (-z1) x4 y4 (-z4) x3 y3 (-z3) x2 y2 (-z2) =
                 vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have p1 : 0 ≤ triDet y4 (-z4) y3 (-z3) y2 (-z2) := by dsimp [triDet] at s1 ⊢; grind
    have p2 : 0 ≤ -triDet y1 (-z1) y3 (-z3) y2 (-z2) := by dsimp [triDet] at s4 ⊢; grind
    have p3 : triDet y1 (-z1) y4 (-z4) y2 (-z2) ≤ 0 := by dsimp [triDet] at s3 ⊢; grind
    have p4 : -triDet y1 (-z1) y4 (-z4) y3 (-z3) ≤ 0 := by dsimp [triDet] at s2 ⊢; grind
    have h := vol6_shifted_22_bound_and_eq hm1 hm2 hm3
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
    exact ⟨h.1, h.2.1, fun heq => (isChiralCeilSet_perm (isChiralCeilSet_neg_z (h.2.2 heq))).2.1⟩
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
    exact vol6_shifted_22_bound_and_eq hm1 hm2 hm3 hb1 hb2 hb3 hb4 hx1l hx1r hy_sh hz_sh s1 s2 (by omega) (by omega)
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
    have h := vol6_shifted_22_bound_and_eq hm1 hm2 hm3 hb1 hb4 hb3 hb2 hx1l hx1r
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
    exact ⟨by omega, by omega, fun heq => (isChiralCeilSet_perm (h.2.2 (by rcases heq with e | e; exact Or.inr (by omega); exact Or.inl (by omega)))).2.1⟩
  · -- c1<0, c3<0, c2≥0, c4≥0 (2+2 via swap23 without flip_z)
    have hv_eq : vol6 x1 y1 z1 x3 y3 z3 x2 y2 z2 x4 y4 z4 =
                 -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have p1 : 0 ≤ triDet y3 z3 y2 z2 y4 z4 := by dsimp [triDet] at s1 ⊢; grind
    have p2 : 0 ≤ -triDet y1 z1 y2 z2 y4 z4 := by dsimp [triDet] at s3 ⊢; grind
    have p3 : triDet y1 z1 y3 z3 y4 z4 ≤ 0 := by dsimp [triDet] at s2 ⊢; grind
    have p4 : -triDet y1 z1 y3 z3 y2 z2 ≤ 0 := by dsimp [triDet] at s4 ⊢; grind
    have h := vol6_shifted_22_bound_and_eq hm1 hm2 hm3 hb1 hb3 hb2 hb4 hx1l hx1r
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
    exact ⟨by omega, by omega, fun heq => (isChiralCeilSet_perm (h.2.2 (by rcases heq with e | e; exact Or.inr (by omega); exact Or.inl (by omega)))).1⟩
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
theorem vol6_shifted_bound_and_eq {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Int}
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4)
    (hx_sh : (-(m1 - 1) ≤ x1 ∧ x1 ≤ m1 - 1) ∨ (-(m1 - 1) ≤ x2 ∧ x2 ≤ m1 - 1) ∨
             (-(m1 - 1) ≤ x3 ∧ x3 ≤ m1 - 1) ∨ (-(m1 - 1) ≤ x4 ∧ x4 ≤ m1 - 1))
    (hy_sh : (-(m2 - 1) ≤ y1 ∧ y1 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y2 ∧ y2 ≤ m2 - 1) ∨
             (-(m2 - 1) ≤ y3 ∧ y3 ≤ m2 - 1) ∨ (-(m2 - 1) ≤ y4 ∧ y4 ≤ m2 - 1))
    (hz_sh : (-(m3 - 1) ≤ z1 ∧ z1 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z2 ∧ z2 ≤ m3 - 1) ∨
             (-(m3 - 1) ≤ z3 ∧ z3 ≤ m3 - 1) ∨ (-(m3 - 1) ≤ z4 ∧ z4 ≤ m3 - 1)) :
    -(Ceiling3D m1 m2 m3) ≤ vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ∧
    vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 ≤ Ceiling3D m1 m2 m3 ∧
    ((vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = Ceiling3D m1 m2 m3 ∨
      vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 = -(Ceiling3D m1 m2 m3)) →
      IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4)) := by
  rcases hx_sh with ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact vol6_shifted_x1_bound_and_eq hm1 hm2 hm3 hb1 hb2 hb3 hb4 hl hr hy_sh hz_sh
  · have hv : vol6 x2 y2 z2 x1 y1 z1 x3 y3 z3 x4 y4 z4 =
              -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have h := vol6_shifted_x1_bound_and_eq hm1 hm2 hm3 hb2 hb1 hb3 hb4 hl hr
      (by rcases hy_sh with a | a | a | a; exact Or.inr (Or.inl a); exact Or.inl a; exact Or.inr (Or.inr (Or.inl a)); exact Or.inr (Or.inr (Or.inr a)))
      (by rcases hz_sh with a | a | a | a; exact Or.inr (Or.inl a); exact Or.inl a; exact Or.inr (Or.inr (Or.inl a)); exact Or.inr (Or.inr (Or.inr a)))
    rw [hv] at h
    exact ⟨by omega, by omega, fun heq => (isChiralCeilSet_perm (h.2.2 (by rcases heq with e | e; exact Or.inr (by omega); exact Or.inl (by omega)))).2.2.1⟩
  · have hv : vol6 x3 y3 z3 x2 y2 z2 x1 y1 z1 x4 y4 z4 =
              -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have h := vol6_shifted_x1_bound_and_eq hm1 hm2 hm3 hb3 hb2 hb1 hb4 hl hr
      (by rcases hy_sh with a | a | a | a; exact Or.inr (Or.inr (Or.inl a)); exact Or.inr (Or.inl a); exact Or.inl a; exact Or.inr (Or.inr (Or.inr a)))
      (by rcases hz_sh with a | a | a | a; exact Or.inr (Or.inr (Or.inl a)); exact Or.inr (Or.inl a); exact Or.inl a; exact Or.inr (Or.inr (Or.inr a)))
    rw [hv] at h
    exact ⟨by omega, by omega, fun heq => (isChiralCeilSet_perm (h.2.2 (by rcases heq with e | e; exact Or.inr (by omega); exact Or.inl (by omega)))).2.2.2.1⟩
  · have hv : vol6 x4 y4 z4 x2 y2 z2 x3 y3 z3 x1 y1 z1 =
              -vol6 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 := by dsimp [vol6, det3]; grind
    have h := vol6_shifted_x1_bound_and_eq hm1 hm2 hm3 hb4 hb2 hb3 hb1 hl hr
      (by rcases hy_sh with a | a | a | a; exact Or.inr (Or.inr (Or.inr a)); exact Or.inr (Or.inl a); exact Or.inr (Or.inr (Or.inl a)); exact Or.inl a)
      (by rcases hz_sh with a | a | a | a; exact Or.inr (Or.inr (Or.inr a)); exact Or.inr (Or.inl a); exact Or.inr (Or.inr (Or.inl a)); exact Or.inl a)
    rw [hv] at h
    exact ⟨by omega, by omega, fun heq => (isChiralCeilSet_perm (h.2.2 (by rcases heq with e | e; exact Or.inr (by omega); exact Or.inl (by omega)))).2.2.2.2⟩

/-! ### Part 4.4: Chiral GCD Ideal Identity, Rank-≤2 Exclusion, & Main 3D Ceiling Theorems -/

def chiralDX (m1 m2 m3 : Int) : Int := m1 * (4 * m2 * m3 - 2 * m3 + 1)
def chiralDY (m1 m2 m3 : Int) : Int := m2 * (4 * m3 * m1 - 2 * m1 + 1)
def chiralDZ (m1 m2 m3 : Int) : Int := m3 * (4 * m1 * m2 - 2 * m2 + 1)
def chiralDC (m1 m2 m3 : Int) : Int :=
  4 * m1 * m2 * m3 - 2 * (m1 * m2 + m2 * m3 + m3 * m1) + (m1 + m2 + m3) - 1

theorem chiral_plus_prim_iff (m1 m2 m3 : Int) :
    (∃ p1 p2 p3 p4 : Int,
      p1 * chiralDX m1 m2 m3 + p2 * chiralDY m1 m2 m3 +
      p3 * chiralDZ m1 m2 m3 + p4 * chiralDC m1 m2 m3 = 1) ↔
    Int.gcd (4 * m2 * m3 - 2 * m3 + 1) (4 * m3 * m1 - 2 * m1 + 1) = 1 := by
  let A := 4 * m2 * m3 - 2 * m3 + 1
  let B := 4 * m3 * m1 - 2 * m1 + 1
  let C := 4 * m1 * m2 - 2 * m2 + 1
  let DC := chiralDC m1 m2 m3
  constructor
  · rintro ⟨p1, p2, p3, p4, hbez⟩
    let g := Int.gcd A B
    obtain ⟨da, hda⟩ := Int.gcd_dvd_left A B
    obtain ⟨db, hdb⟩ := Int.gcd_dvd_right A B
    have hda' : A = (g : Int) * da := hda
    have hdb' : B = (g : Int) * db := hdb
    have hd_2DC : (g : Int) ∣ 2 * DC :=
      ⟨(2 * m2 - 1) * db - da, by dsimp [DC, chiralDC, A, B] at hda' hdb' ⊢; grind⟩
    have hcop2 : ∃ u v : Int, u * 2 + v * (g : Int) = 1 :=
      ⟨-(2 * m2 * m3 - m3), da, by dsimp [A] at hda'; grind⟩
    have hd_DC : (g : Int) ∣ DC := int_dvd_of_dvd_mul_coprime hcop2 hd_2DC
    obtain ⟨dc, hdc⟩ := hd_DC
    have hd_C : (g : Int) ∣ C :=
      ⟨(2 * m1 - 1) * da - 2 * dc, by dsimp [C, DC, chiralDC, A] at hda' hdc ⊢; grind⟩
    obtain ⟨dC, hdC⟩ := hd_C
    have hd1 : (g : Int) ∣ 1 := by
      refine ⟨p1 * m1 * da + p2 * m2 * db + p3 * m3 * dC + p4 * dc, ?_⟩
      have eX : chiralDX m1 m2 m3 = m1 * A := rfl
      have eY : chiralDY m1 m2 m3 = m2 * B := rfl
      have eZ : chiralDZ m1 m2 m3 = m3 * C := rfl
      have eC : chiralDC m1 m2 m3 = DC := rfl
      rw [eX, eY, eZ, eC, hda', hdb', hdC, hdc] at hbez
      have hfac : p1 * (m1 * ((g : Int) * da)) + p2 * (m2 * ((g : Int) * db)) +
                  p3 * (m3 * ((g : Int) * dC)) + p4 * ((g : Int) * dc) =
                  (g : Int) * (p1 * m1 * da + p2 * m2 * db + p3 * m3 * dC + p4 * dc) := by grind
      omega
    have hle : (g : Int) ≤ 1 := Int.le_of_dvd (by omega) hd1
    have hne : g ≠ 0 := by
      intro h0; rw [h0] at hd1; obtain ⟨k, hk⟩ := hd1; omega
    have hgn : g = 1 := by omega
    exact hgn
  · intro hgcd
    obtain ⟨u, v, huv⟩ := (int_gcd_eq_one_iff A B).1 hgcd
    -- Derive uAC * A + vAC * C = 1 using gcd(A, 2*m2 - 1) = 1 and (2*m2 - 1)*B = 2*m1*A - C
    let uAC := u * A - 2 * m3 * u * (2 * m2 - 1) + v * B - 4 * m3 * m1 * v
    let vAC := 2 * m3 * v
    have huvAC : uAC * A + vAC * C = 1 := by
      dsimp [uAC, vAC, A, B, C] at huv ⊢; grind
    -- Derive uBC * B + vBC * C = 1 using gcd(C, 2*m1 - 1) = 1 and (2*m1 - 1)*A = 2*m3*C - B
    let uBC := 2 * m2 * uAC
    let vBC := vAC * C - 2 * m2 * vAC * (2 * m1 - 1) + uAC * A - 4 * m2 * m3 * uAC
    have huvBC : uBC * B + vBC * C = 1 := by
      dsimp [uBC, vBC, A, B, C] at huvAC ⊢; grind
    -- Explicit ideal witness for 1 ∈ ⟨DX, DY, DZ, DC⟩!
    -- m1*m2 = (m2*u)*DX + (m1*v)*DY
    -- m2*m3 = (m3*uBC)*DY + (m2*vBC)*DZ
    -- m3*m1 = (m3*uAC)*DX + (m1*vAC)*DZ
    -- m1 = DX - 4*m3*(m1*m2) + 2*(m3*m1), etc.
    -- 1 = 4*m3*(m1*m2) - 2*(m1*m2 + m2*m3 + m3*m1) + m1 + m2 + m3 - DC
    let c12x := m2 * u; let c12y := m1 * v
    let c23y := m3 * uBC; let c23z := m2 * vBC
    let c31x := m3 * uAC; let c31z := m1 * vAC
    -- Collect coefficients of DX, DY, DZ, DC in:
    -- 1 = DX + DY + DZ - DC + (4*m3 - 4*m3 + 2 - 2)*(m1*m2) + (-4*m1 + 2 - 2)*(m2*m3) + (-4*m2 + 2 - 2)*(m3*m1)
    -- WAIT: simplify! 4*m3 - 4*m3 = 0, 2 - 2 = 0!
    -- Let's check: m1 + m2 + m3 + 4*m3*(m1*m2) - 2*(m1*m2 + m2*m3 + m3*m1)
    -- = (DX - 4*m3*m1m2 + 2*m3m1) + (DY - 4*m1*m2m3 + 2*m1m2) + (DZ - 4*m2*m3m1 + 2*m2m3) + 4*m3*m1m2 - 2*m1m2 - 2*m2m3 - 2*m3m1
    -- = DX + DY + DZ - 4*m1*(m2*m3) - 4*m2*(m3*m1)!!
    let p1 := 1 - 4 * m2 * c31x
    let p2 := 1 - 4 * m1 * c23y
    let p3 := 1 - 4 * m1 * c23z - 4 * m2 * c31z
    let p4 : Int := -1
    refine ⟨p1, p2, p3, p4, ?_⟩
    have hm23 : c23y * chiralDY m1 m2 m3 + c23z * chiralDZ m1 m2 m3 = m2 * m3 := by
      dsimp [c23y, c23z, chiralDY, chiralDZ]
      have : m3 * uBC * (m2 * B) + m2 * vBC * (m3 * C) = m2 * m3 * (uBC * B + vBC * C) := by grind
      dsimp [B, C] at this huvBC; rw [this, huvBC, Int.mul_one]
    have hm31 : c31x * chiralDX m1 m2 m3 + c31z * chiralDZ m1 m2 m3 = m3 * m1 := by
      dsimp [c31x, c31z, chiralDX, chiralDZ]
      have : m3 * uAC * (m1 * A) + m1 * vAC * (m3 * C) = m3 * m1 * (uAC * A + vAC * C) := by grind
      dsimp [A, C] at this huvAC; rw [this, huvAC, Int.mul_one]
    have hsum : chiralDX m1 m2 m3 + chiralDY m1 m2 m3 + chiralDZ m1 m2 m3 - chiralDC m1 m2 m3 -
                4 * m1 * (m2 * m3) - 4 * m2 * (m3 * m1) = 1 := by
      dsimp [chiralDX, chiralDY, chiralDZ, chiralDC]; grind
    have hlin : p1 * chiralDX m1 m2 m3 + p2 * chiralDY m1 m2 m3 +
                p3 * chiralDZ m1 m2 m3 + p4 * chiralDC m1 m2 m3 =
                chiralDX m1 m2 m3 + chiralDY m1 m2 m3 + chiralDZ m1 m2 m3 - chiralDC m1 m2 m3 -
                4 * m1 * (c23y * chiralDY m1 m2 m3 + c23z * chiralDZ m1 m2 m3) -
                4 * m2 * (c31x * chiralDX m1 m2 m3 + c31z * chiralDZ m1 m2 m3) := by
      dsimp [p1, p2, p3, p4]; grind
    rw [hlin, hm23, hm31, hsum]

theorem chiral_minus_prim_iff (m1 m2 m3 : Int) :
    (∃ p1 p2 p3 p4 : Int,
      p1 * chiralDX m1 m3 m2 + p2 * chiralDY m1 m3 m2 +
      p3 * chiralDZ m1 m3 m2 + p4 * chiralDC m1 m3 m2 = 1) ↔
    Int.gcd (4 * m2 * m3 - 2 * m2 + 1) (4 * m1 * m2 - 2 * m1 + 1) = 1 := by
  have h := chiral_plus_prim_iff m1 m3 m2
  have e1 : 4 * m3 * m2 - 2 * m2 + 1 = 4 * m2 * m3 - 2 * m2 + 1 := by grind
  have e2 : 4 * m2 * m1 - 2 * m1 + 1 = 4 * m1 * m2 - 2 * m1 + 1 := by grind
  rw [e1, e2] at h; exact h

theorem det3_chiralPlus_values {m1 m2 m3 sx sy sz : Int}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hsz : sz = 1 ∨ sz = -1) :
    let vC := (-sx * m1, sy * m2, -sz * m3)
    let vX := (sx * (m1 - 1), sy * m2, sz * m3)
    let vY := (sx * m1, -sy * (m2 - 1), -sz * m3)
    let vZ := (-sx * m1, -sy * m2, sz * (m3 - 1))
    let s := sx * sy * sz
    det3 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2 = -s * chiralDC m1 m2 m3 ∧
    det3 vC.1 vC.2.1 vC.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2 = s * chiralDX m1 m2 m3 ∧
    det3 vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vZ.1 vZ.2.1 vZ.2.2 = -s * chiralDY m1 m2 m3 ∧
    det3 vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 = s * chiralDZ m1 m2 m3 := by
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl <;>
  · dsimp [det3, chiralDC, chiralDX, chiralDY, chiralDZ]
    exact ⟨by grind, by grind, by grind, by grind⟩

theorem det3_chiralMinus_values {m1 m2 m3 sx sy sz : Int}
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) (hsz : sz = 1 ∨ sz = -1) :
    let vC := (-sx * m1, sy * m2, -sz * m3)
    let vX := (sx * (m1 - 1), -sy * m2, -sz * m3)
    let vY := (-sx * m1, -sy * (m2 - 1), sz * m3)
    let vZ := (sx * m1, sy * m2, sz * (m3 - 1))
    let s := sx * sy * sz
    det3 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2 = -s * chiralDC m1 m3 m2 ∧
    det3 vC.1 vC.2.1 vC.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2 = s * chiralDX m1 m3 m2 ∧
    det3 vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vZ.1 vZ.2.1 vZ.2.2 = -s * chiralDZ m1 m3 m2 ∧
    det3 vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 = s * chiralDY m1 m3 m2 := by
  rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> rcases hsz with rfl | rfl <;>
  · dsimp [det3, chiralDC, chiralDX, chiralDY, chiralDZ]
    exact ⟨by grind, by grind, by grind, by grind⟩

theorem det3_abs_perm_eq {a b c : Int × Int × Int} :
    det3 b.1 b.2.1 b.2.2 a.1 a.2.1 a.2.2 c.1 c.2.1 c.2.2 = -det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 ∧
    det3 a.1 a.2.1 a.2.2 c.1 c.2.1 c.2.2 b.1 b.2.1 b.2.2 = -det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 ∧
    det3 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 a.1 a.2.1 a.2.2 = det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 ∧
    det3 c.1 c.2.1 c.2.2 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 = det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 ∧
    det3 c.1 c.2.1 c.2.2 b.1 b.2.1 b.2.2 a.1 a.2.1 a.2.2 = -det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 := by
  dsimp [det3]; exact ⟨by grind, by grind, by grind, by grind, by grind⟩

theorem det3_swap12 (a b c : Int × Int × Int) :
    det3 b.1 b.2.1 b.2.2 a.1 a.2.1 a.2.2 c.1 c.2.1 c.2.2 = -det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 :=
  det3_abs_perm_eq.1

theorem det3_swap23 (a b c : Int × Int × Int) :
    det3 a.1 a.2.1 a.2.2 c.1 c.2.1 c.2.2 b.1 b.2.1 b.2.2 = -det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 :=
  det3_abs_perm_eq.2.1

theorem det3_cyc1 (a b c : Int × Int × Int) :
    det3 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 a.1 a.2.1 a.2.2 = det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 :=
  det3_abs_perm_eq.2.2.1

theorem det3_cyc2 (a b c : Int × Int × Int) :
    det3 c.1 c.2.1 c.2.2 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 = det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 :=
  det3_abs_perm_eq.2.2.2.1

theorem det3_swap13 (a b c : Int × Int × Int) :
    det3 c.1 c.2.1 c.2.2 b.1 b.2.1 b.2.2 a.1 a.2.1 a.2.2 = -det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 :=
  det3_abs_perm_eq.2.2.2.2

/-- If 4 distinct vectors `{v1,v2,v3,v4}` form a `ChiralCeilTuple {vC,vX,vY,vZ}` and their 4
    3×3 Cramer minors are globally coprime, then `Box3DAttainsCeiling m1 m2 m3`. -/
theorem chiral_prim_imp_attains {m1 m2 m3 : Int} {v1 v2 v3 v4 : Int × Int × Int}
    (hset : IsChiralCeilSet m1 m2 m3 v1 v2 v3 v4)
    (hprim : ∃ p1 p2 p3 p4 : Int,
      p1 * det3 v2.1 v2.2.1 v2.2.2 v3.1 v3.2.1 v3.2.2 v4.1 v4.2.1 v4.2.2 +
      p2 * (-det3 v1.1 v1.2.1 v1.2.2 v3.1 v3.2.1 v3.2.2 v4.1 v4.2.1 v4.2.2) +
      p3 * det3 v1.1 v1.2.1 v1.2.2 v2.1 v2.2.1 v2.2.2 v4.1 v4.2.1 v4.2.2 +
      p4 * (-det3 v1.1 v1.2.1 v1.2.2 v2.1 v2.2.1 v2.2.2 v3.1 v3.2.1 v3.2.2) = 1) :
    Box3DAttainsCeiling m1 m2 m3 := by
  rcases hset with ⟨vC, vX, vY, vZ, htup, hm1, hm2, hm3, hm4⟩
  rcases hprim with ⟨p1, p2, p3, p4, hbez⟩
  -- For ANY triple of distinct elements from {vC, vX, vY, vZ}, its det3 is ±one of the 4 canonical dets!
  let dC := det3 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2
  let dX := det3 vC.1 vC.2.1 vC.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2
  let dY := det3 vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vZ.1 vZ.2.1 vZ.2.2
  let dZ := det3 vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2
  have triple_mem : ∀ (a b c : Int × Int × Int),
      (a = vC ∨ a = vX ∨ a = vY ∨ a = vZ) →
      (b = vC ∨ b = vX ∨ b = vY ∨ b = vZ) →
      (c = vC ∨ c = vX ∨ c = vY ∨ c = vZ) →
      ∃ c1 c2 c3 c4 : Int,
        det3 a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2 c.1 c.2.1 c.2.2 = c1 * dC + c2 * dX + c3 * dY + c4 * dZ := by
    intro a b c ha hb hc
    have hself : ∀ (u w : Int × Int × Int),
        det3 u.1 u.2.1 u.2.2 u.1 u.2.1 u.2.2 w.1 w.2.1 w.2.2 = 0 ∧
        det3 u.1 u.2.1 u.2.2 w.1 w.2.1 w.2.2 u.1 u.2.1 u.2.2 = 0 ∧
        det3 w.1 w.2.1 w.2.2 u.1 u.2.1 u.2.2 u.1 u.2.1 u.2.2 = 0 := by
      intro u w; dsimp [det3]; exact ⟨by grind, by grind, by grind⟩
    have hneg : ∀ t : Int, (-1 : Int) * t = -t := fun t => by omega
    rcases ha with rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl
    all_goals first
      | (refine ⟨0, 0, 0, 0, ?_⟩; simp [(hself _ _).1, (hself _ _).2.1, (hself _ _).2.2]; done)
      | (refine ⟨1, 0, 0, 0, ?_⟩; simp only [Int.zero_mul, Int.one_mul, Int.add_zero]; rfl)
      | (refine ⟨0, 1, 0, 0, ?_⟩; simp only [Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add]; rfl)
      | (refine ⟨0, 0, 1, 0, ?_⟩; simp only [Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add]; rfl)
      | (refine ⟨0, 0, 0, 1, ?_⟩; simp only [Int.zero_mul, Int.one_mul, Int.zero_add]; rfl)
      | (refine ⟨1, 0, 0, 0, ?_⟩; simp only [Int.zero_mul, Int.one_mul, Int.add_zero]; dsimp [dC]; first | exact det3_cyc1 _ _ _ | exact det3_cyc2 _ _ _)
      | (refine ⟨-1, 0, 0, 0, ?_⟩; rw [hneg]; simp only [Int.zero_mul, Int.add_zero]; dsimp [dC]; first | exact det3_swap12 _ _ _ | exact det3_swap23 _ _ _ | exact det3_swap13 _ _ _)
      | (refine ⟨0, 1, 0, 0, ?_⟩; simp only [Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add]; dsimp [dX]; first | exact det3_cyc1 _ _ _ | exact det3_cyc2 _ _ _)
      | (refine ⟨0, -1, 0, 0, ?_⟩; rw [hneg]; simp only [Int.zero_mul, Int.add_zero, Int.zero_add]; dsimp [dX]; first | exact det3_swap12 _ _ _ | exact det3_swap23 _ _ _ | exact det3_swap13 _ _ _)
      | (refine ⟨0, 0, 1, 0, ?_⟩; simp only [Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add]; dsimp [dY]; first | exact det3_cyc1 _ _ _ | exact det3_cyc2 _ _ _)
      | (refine ⟨0, 0, -1, 0, ?_⟩; rw [hneg]; simp only [Int.zero_mul, Int.add_zero, Int.zero_add]; dsimp [dY]; first | exact det3_swap12 _ _ _ | exact det3_swap23 _ _ _ | exact det3_swap13 _ _ _)
      | (refine ⟨0, 0, 0, 1, ?_⟩; simp only [Int.zero_mul, Int.one_mul, Int.zero_add]; dsimp [dZ]; first | exact det3_cyc1 _ _ _ | exact det3_cyc2 _ _ _)
      | (refine ⟨0, 0, 0, -1, ?_⟩; rw [hneg]; simp only [Int.zero_mul, Int.zero_add]; dsimp [dZ]; first | exact det3_swap12 _ _ _ | exact det3_swap23 _ _ _ | exact det3_swap13 _ _ _)
  obtain ⟨a1, a2, a3, a4, hD1⟩ := triple_mem v2 v3 v4 hm2 hm3 hm4
  obtain ⟨b1, b2, b3, b4, hD2⟩ := triple_mem v1 v3 v4 hm1 hm3 hm4
  obtain ⟨c1, c2, c3, c4, hD3⟩ := triple_mem v1 v2 v4 hm1 hm2 hm4
  obtain ⟨e1, e2, e3, e4, hD4⟩ := triple_mem v1 v2 v3 hm1 hm2 hm3
  have hcanon : ∃ qC qX qY qZ : Int, qC * dC + qX * dX + qY * dY + qZ * dZ = 1 :=
    ⟨p1 * a1 - p2 * b1 + p3 * c1 - p4 * e1,
     p1 * a2 - p2 * b2 + p3 * c2 - p4 * e2,
     p1 * a3 - p2 * b3 + p3 * c3 - p4 * e3,
     p1 * a4 - p2 * b4 + p3 * c4 - p4 * e4, by rw [hD1, hD2, hD3, hD4] at hbez; grind⟩
  obtain ⟨qC, qX, qY, qZ, hq⟩ := hcanon
  rcases htup with ⟨sx, sy, sz, hsx, hsy, hsz, rfl, rfl, rfl, rfl⟩ | ⟨sx, sy, sz, hsx, hsy, hsz, rfl, rfl, rfl, rfl⟩
  · left
    obtain ⟨v1', v2', v3', v4'⟩ := det3_chiralPlus_values (m1 := m1) (m2 := m2) (m3 := m3) hsx hsy hsz
    dsimp [dC, dX, dY, dZ] at hq
    rw [v1', v2', v3', v4'] at hq
    exact (chiral_plus_prim_iff m1 m2 m3).1
      ⟨qX * (sx * sy * sz), -qY * (sx * sy * sz), qZ * (sx * sy * sz), -qC * (sx * sy * sz), by grind⟩
  · right
    obtain ⟨v1', v2', v3', v4'⟩ := det3_chiralMinus_values (m1 := m1) (m2 := m2) (m3 := m3) hsx hsy hsz
    dsimp [dC, dX, dY, dZ] at hq
    rw [v1', v2', v3', v4'] at hq
    exact (chiral_minus_prim_iff m1 m2 m3).1
      ⟨qX * (sx * sy * sz), qZ * (sx * sy * sz), -qY * (sx * sy * sz), -qC * (sx * sy * sz), by grind⟩

/-! #### 4.4.2: Rank ≤ 2 Exclusion (Collinear 1D + Coplanar 2D via Theorem 1) -/

theorem proj_yz_bound {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int}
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
    a1 + a2 + a3 + a4 < Ceiling3D m1 m2 m3 := by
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

theorem rank_le2_3d_min4_lt_ceiling {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4)
    (hne12 : (x1, y1, z1) ≠ (x2, y2, z2)) (hne13 : (x1, y1, z1) ≠ (x3, y3, z3)) (hne14 : (x1, y1, z1) ≠ (x4, y4, z4))
    (hne23 : (x2, y2, z2) ≠ (x3, y3, z3)) (hne24 : (x2, y2, z2) ≠ (x4, y4, z4)) (hne34 : (x3, y3, z3) ≠ (x4, y4, z4))
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hz : ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hmin : Minimal4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hdet : det3 x1 y1 z1 x2 y2 z2 x3 y3 z3 = 0) :
    a1 + a2 + a3 + a4 < Ceiling3D m1 m2 m3 := by
  obtain ⟨hp1, hp2, hp3⟩ := cramer4_3d_prop hz
  have hdet4 : det3 x1 y1 z1 x2 y2 z2 x4 y4 z4 = 0 := by
    rw [hdet] at hp3; simp at hp3
    rcases Int.mul_eq_zero.1 hp3 with h | h <;> omega
  -- Helper: given ANY pair (v1, v_j) with nonzero cross-product in one of (y,z), (x,z), (x,y), close!
  have close_pair12 : (y1 * z2 - z1 * y2 ≠ 0 ∨ x1 * z2 - z1 * x2 ≠ 0 ∨ x1 * y2 - y1 * x2 ≠ 0) →
      a1 + a2 + a3 + a4 < Ceiling3D m1 m2 m3 := by
    rintro (hyz | hxz | hxy)
    · exact proj_yz_bound hm1 (by omega) (by omega) hb1 hb2 hb3 hb4 hne12 hne13 hne14 hne23 hne24 hne34
        ha1 ha2 ha3 ha4 hz hmin hdet hdet4 hyz
    · -- Swap x <-> y in Box3 and call proj_yz_bound!
      have hceil_eq : Ceiling3D m2 m1 m3 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; clear hmin; grind
      rw [← hceil_eq]
      exact proj_yz_bound (by omega) hm1 (by omega)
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
    · -- Swap x <-> z in Box3 and call proj_yz_bound!
      have hceil_eq : Ceiling3D m3 m2 m1 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; clear hmin; grind
      rw [← hceil_eq]
      exact proj_yz_bound (by omega) (by omega) hm1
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
      · have h := proj_yz_bound hm1 (by omega) (by omega) hb1 hb3 hb2 hb4
          hne13 hne12 hne14 hne23.symm hne34 hne24 ha1 ha3 ha2 ha4 hz' hm' hdet' hdet134 hyz
        omega
      · have hceil_eq : Ceiling3D m2 m1 m3 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; clear hmin; grind
        have h := proj_yz_bound (by omega) hm1 (by omega)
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
        have h := proj_yz_bound (by omega) (by omega) hm1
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
        · have h := proj_yz_bound hm1 (by omega) (by omega) hb1 hb4 hb3 hb2
            hne14 hne13 hne12 hne34.symm hne24.symm hne23.symm ha1 ha4 ha3 ha2 hz' hm' hdet' hdet4' hyz
          omega
        · have hceil_eq : Ceiling3D m2 m1 m3 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; clear hmin; grind
          have h := proj_yz_bound (by omega) hm1 (by omega)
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
          have h := proj_yz_bound (by omega) (by omega) hm1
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
        have h6m3 : 6 * m3 - 4 < Ceiling3D m1 m2 m3 := by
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

/-! #### 4.4.3: Main 3D Support-4 Ceiling, Exact Attainment Criterion, Cube Obstruction, & Sharp Families -/

theorem minimal4_3d_bezout {x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hz : ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hmin : Minimal4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4) :
    ∃ p1 p2 p3 p4 : Int, p1 * a1 + p2 * a2 + p3 * a3 + p4 * a4 = 1 := by
  obtain ⟨g, r1, r2, r3, r4, u1, u2, u3, u4, hg, hr1, hr2, hr3, hr4, e1, e2, e3, e4, hbez⟩ :=
    int_prim4 (by omega) (by omega) (by omega) (by omega) (show 0 < a1 + a2 + a3 + a4 by omega)
  have hg1 : g = 1 := by
    by_cases hge : 2 ≤ g
    · have hr1l : r1 ≤ a1 := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g by omega) hr1; omega
      have hr2l : r2 ≤ a2 := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g by omega) hr2; omega
      have hr3l : r3 ≤ a3 := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g by omega) hr3; omega
      have hr4l : r4 ≤ a4 := by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ g by omega) hr4; omega
      have hrpos : 0 < r1 + r2 + r3 + r4 :=
        Int.pos_of_mul_pos_right (show 0 < g * (r1 + r2 + r3 + r4) by clear hmin; grind) hg
      obtain ⟨hx, hy, hz'⟩ := hz
      have hzr : ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 r1 r2 r3 r4 := by
        refine ⟨?_, ?_, ?_⟩
        · rcases Int.mul_eq_zero.1 (show g * (r1 * x1 + r2 * x2 + r3 * x3 + r4 * x4) = 0 by clear hmin; grind) with h | h
          · omega
          · exact h
        · rcases Int.mul_eq_zero.1 (show g * (r1 * y1 + r2 * y2 + r3 * y3 + r4 * y4) = 0 by clear hmin; grind) with h | h
          · omega
          · exact h
        · rcases Int.mul_eq_zero.1 (show g * (r1 * z1 + r2 * z2 + r3 * z3 + r4 * z4) = 0 by clear hmin; grind) with h | h
          · omega
          · exact h
      have hm := hmin r1 r2 r3 r4 hr1 hr1l hr2 hr2l hr3 hr3l hr4 hr4l hrpos hzr
      have := Int.mul_le_mul_of_nonneg_right hge hr1; omega
    · omega
  rw [hg1, Int.one_mul] at e1 e2 e3 e4
  rw [e1, e2, e3, e4]; exact ⟨u1, u2, u3, u4, hbez⟩

theorem rank3_3d_min4_bound_and_lock {m1 m2 m3 x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hb1 : InBox3 m1 m2 m3 x1 y1 z1) (hb2 : InBox3 m1 m2 m3 x2 y2 z2)
    (hb3 : InBox3 m1 m2 m3 x3 y3 z3) (hb4 : InBox3 m1 m2 m3 x4 y4 z4)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hz : ZeroSum4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hmin : Minimal4_3D x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 a1 a2 a3 a4)
    (hdet : det3 x1 y1 z1 x2 y2 z2 x3 y3 z3 ≠ 0) :
    a1 + a2 + a3 + a4 ≤ Ceiling3D m1 m2 m3 ∧
    (a1 + a2 + a3 + a4 = Ceiling3D m1 m2 m3 →
      IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4) ∧
      Box3DAttainsCeiling m1 m2 m3) := by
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
  have h8lt : 8 * m1 * m2 * m3 < Ceiling3D m1 m2 m3 := by
    dsimp [Ceiling3D]
    have := Int.mul_pos (Int.mul_pos (show 0 < 2 * m1 - 1 by omega) (show 0 < 2 * m2 - 1 by omega)) (show 0 < 2 * m3 - 1 by omega)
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
    obtain ⟨hvl, hvu, hveq⟩ := vol6_shifted_bound_and_eq hm1 (by omega) (by omega) hb1 hb2 hb3 hb4 hx_sh hy_sh hz_sh
    have hle_ceil : a1 + a2 + a3 + a4 ≤ Ceiling3D m1 m2 m3 := by
      rcases hg1 with h1 | h1
      · rw [h1, Int.one_mul] at hvol_eq; omega
      · rw [h1] at hvol_eq
        have : (-1 : Int) * (a1 + a2 + a3 + a4) = -(a1 + a2 + a3 + a4) := by omega
        omega
    refine ⟨hle_ceil, fun heq => ?_⟩
    have hchiral : IsChiralCeilSet m1 m2 m3 (x1, y1, z1) (x2, y2, z2) (x3, y3, z3) (x4, y4, z4) := by
      apply hveq
      rcases hg1 with h1 | h1
      · rw [h1, Int.one_mul] at hvol_eq; exact Or.inl (by omega)
      · rw [h1] at hvol_eq
        have : (-1 : Int) * (a1 + a2 + a3 + a4) = -(a1 + a2 + a3 + a4) := by omega
        exact Or.inr (by omega)
    have hprim : ∃ q1 q2 q3 q4 : Int, q1 * D1 + q2 * D2 + q3 * D3 + q4 * D4 = 1 := by
      rcases hg1 with h1 | h1
      · exact ⟨p1, p2, p3, p4, h1⟩
      · exact ⟨-p1, -p2, -p3, -p4, by dsimp [g] at h1; clear hmin; grind⟩
    exact ⟨hchiral, chiral_prim_imp_attains hchiral hprim⟩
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
    exact ⟨by omega, fun heq => by omega⟩

/-- Main Theorem 2A: Universal 3D Box Support-4 Davenport Ceiling (ALL ranks 1, 2, 3 — zero prose gap). -/
theorem box3d_davenport4_le_ceiling {m1 m2 m3 L : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (h4 : MinZeroSum4_3D m1 m2 m3 L) :
    L ≤ Ceiling3D m1 m2 m3 := by
  rcases h4 with ⟨x1, y1, z1, x2, y2, z2, x3, y3, z3, x4, y4, z4, a1, a2, a3, a4,
    hb1, hb2, hb3, hb4, hne12, hne13, hne14, hne23, hne24, hne34,
    ha1, ha2, ha3, ha4, hLeq, hz, hmin⟩
  rw [hLeq]
  by_cases hdet : det3 x1 y1 z1 x2 y2 z2 x3 y3 z3 = 0
  · have hlt := rank_le2_3d_min4_lt_ceiling hm1 hm2 hm3 hb1 hb2 hb3 hb4
      hne12 hne13 hne14 hne23 hne24 hne34 ha1 ha2 ha3 ha4 hz hmin hdet
    omega
  · exact (rank3_3d_min4_bound_and_lock hm1 hm2 hm3 hb1 hb2 hb3 hb4
      ha1 ha2 ha3 ha4 hz hmin hdet).1

/-- Explicit ChiralPlus witness construction when `gcd(4*m2*m3 - 2*m3 + 1, 4*m3*m1 - 2*m1 + 1) = 1`. -/
theorem chiralPlus_minZeroSum4_3D {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (hgcd : Int.gcd (4 * m2 * m3 - 2 * m3 + 1) (4 * m3 * m1 - 2 * m1 + 1) = 1) :
    let vC := (-m1, m2, -m3)
    let vX := (m1 - 1, m2, m3)
    let vY := (m1, -(m2 - 1), -m3)
    let vZ := (-m1, -m2, m3 - 1)
    let aC := chiralDC m1 m2 m3
    let aX := chiralDX m1 m2 m3
    let aY := chiralDY m1 m2 m3
    let aZ := chiralDZ m1 m2 m3
    2 ≤ aC ∧ 2 ≤ aX ∧ 2 ≤ aY ∧ 2 ≤ aZ ∧
    aC + aX + aY + aZ = Ceiling3D m1 m2 m3 ∧
    InBox3 m1 m2 m3 vC.1 vC.2.1 vC.2.2 ∧ InBox3 m1 m2 m3 vX.1 vX.2.1 vX.2.2 ∧
    InBox3 m1 m2 m3 vY.1 vY.2.1 vY.2.2 ∧ InBox3 m1 m2 m3 vZ.1 vZ.2.1 vZ.2.2 ∧
    vC ≠ vX ∧ vC ≠ vY ∧ vC ≠ vZ ∧ vX ≠ vY ∧ vX ≠ vZ ∧ vY ≠ vZ ∧
    ZeroSum4_3D vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2 aC aX aY aZ ∧
    Minimal4_3D vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2 aC aX aY aZ := by
  obtain ⟨pX, pY, pZ, pC, hbez⟩ := (chiral_plus_prim_iff m1 m2 m3).2 hgcd
  let vC := (-m1, m2, -m3)
  let vX := (m1 - 1, m2, m3)
  let vY := (m1, -(m2 - 1), -m3)
  let vZ := (-m1, -m2, m3 - 1)
  let aC := chiralDC m1 m2 m3
  let aX := chiralDX m1 m2 m3
  let aY := chiralDY m1 m2 m3
  let aZ := chiralDZ m1 m2 m3
  have haC : 2 ≤ aC := by
    have h2 : 2 * aC = (2 * m1 - 1) * (2 * m2 - 1) * (2 * m3 - 1) - 1 := by dsimp [aC, chiralDC]; grind
    have p1 : 3 * 3 ≤ (2 * m1 - 1) * (2 * m2 - 1) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have p2 : 9 * 3 ≤ (2 * m1 - 1) * (2 * m2 - 1) * (2 * m3 - 1) := Int.mul_le_mul p1 (by omega) (by omega) (by omega)
    omega
  have haX : 2 ≤ aX := by
    have p1 : 2 ≤ 2 * m2 - 1 := by omega
    have p2 : 2 * 4 ≤ (2 * m2 - 1) * (2 * m3) := Int.mul_le_mul p1 (show 4 ≤ 2 * m3 by omega) (by omega) (by omega)
    have hA : 4 * m2 * m3 - 2 * m3 + 1 = (2 * m2 - 1) * (2 * m3) + 1 := by grind
    have p3 : 2 * 5 ≤ m1 * (4 * m2 * m3 - 2 * m3 + 1) := Int.mul_le_mul hm1 (show 5 ≤ 4 * m2 * m3 - 2 * m3 + 1 by omega) (by omega) (by omega)
    dsimp [aX, chiralDX]; omega
  have haY : 2 ≤ aY := by
    have p1 : 2 ≤ 2 * m3 - 1 := by omega
    have p2 : 2 * 4 ≤ (2 * m3 - 1) * (2 * m1) := Int.mul_le_mul p1 (show 4 ≤ 2 * m1 by omega) (by omega) (by omega)
    have hB : 4 * m3 * m1 - 2 * m1 + 1 = (2 * m3 - 1) * (2 * m1) + 1 := by grind
    have p3 : 2 * 5 ≤ m2 * (4 * m3 * m1 - 2 * m1 + 1) := Int.mul_le_mul hm2 (show 5 ≤ 4 * m3 * m1 - 2 * m1 + 1 by omega) (by omega) (by omega)
    dsimp [aY, chiralDY]; omega
  have haZ : 2 ≤ aZ := by
    have p1 : 2 ≤ 2 * m1 - 1 := by omega
    have p2 : 2 * 4 ≤ (2 * m1 - 1) * (2 * m2) := Int.mul_le_mul p1 (show 4 ≤ 2 * m2 by omega) (by omega) (by omega)
    have hC : 4 * m1 * m2 - 2 * m2 + 1 = (2 * m1 - 1) * (2 * m2) + 1 := by grind
    have p3 : 2 * 5 ≤ m3 * (4 * m1 * m2 - 2 * m2 + 1) := Int.mul_le_mul hm3 (show 5 ≤ 4 * m1 * m2 - 2 * m2 + 1 by omega) (by omega) (by omega)
    dsimp [aZ, chiralDZ]; omega
  have hsum : aC + aX + aY + aZ = Ceiling3D m1 m2 m3 := by
    dsimp [aC, aX, aY, aZ, chiralDC, chiralDX, chiralDY, chiralDZ, Ceiling3D]; grind
  have hzero : ZeroSum4_3D vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2 aC aX aY aZ := by
    dsimp [vC, vX, vY, vZ, aC, aX, aY, aZ, chiralDC, chiralDX, chiralDY, chiralDZ]
    exact ⟨by grind, by grind, by grind⟩
  dsimp only [vC, vX, vY, vZ]
  refine ⟨haC, haX, haY, haZ, hsum,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
    by intro h; have := congrArg Prod.fst h; dsimp only at this; omega,
    by intro h; have := congrArg Prod.fst h; dsimp only at this; omega,
    by intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega,
    by intro h; have := congrArg Prod.fst h; dsimp only at this; omega,
    by intro h; have := congrArg Prod.fst h; dsimp only at this; omega,
    by intro h; have := congrArg Prod.fst h; dsimp only at this; omega,
    hzero, ?_⟩
  intro bC bX bY bZ hCl hCr hXl hXr hYl hYr hZl hZr hpos hzb
  obtain ⟨d1, d2, d3, d4⟩ := det3_chiralPlus_values (m1 := m1) (m2 := m2) (m3 := m3) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  simp only [Int.one_mul, Int.neg_mul] at d1 d2 d3 d4
  obtain ⟨hp1, hp2, hp3⟩ := cramer4_3d_prop hzb
  -- Check: D_C = -aC, D_X = -aX, D_Y = -aY, D_Z = -aZ!
  have hdC : det3 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2 = -aC := by simpa [vX, vY, vZ, aC] using d1
  have hdX : -det3 vC.1 vC.2.1 vC.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2 = -aX := by
    have : det3 vC.1 vC.2.1 vC.2.2 vY.1 vY.2.1 vY.2.2 vZ.1 vZ.2.1 vZ.2.2 = aX := by simpa [vC, vY, vZ, aX] using d2
    omega
  have hdY : det3 vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vZ.1 vZ.2.1 vZ.2.2 = -aY := by simpa [vC, vX, vZ, aY] using d3
  have hdZ : -det3 vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 = -aZ := by
    have : det3 vC.1 vC.2.1 vC.2.2 vX.1 vX.2.1 vX.2.2 vY.1 vY.2.1 vY.2.2 = aZ := by simpa [vC, vX, vY, aZ] using d4
    omega
  rw [hdC, hdZ] at hp1; rw [hdX, hdZ] at hp2; rw [hdY, hdZ] at hp3
  have eqC : aC * bZ = aZ * bC := by grind
  have eqX : aX * bZ = aZ * bX := by grind
  have eqY : aY * bZ = aZ * bY := by grind
  let k := pX * bX + pY * bY + pZ * bZ + pC * bC
  have hkZ : bZ = k * aZ := by
    have h1 : bZ = bZ * (pX * aX + pY * aY + pZ * aZ + pC * aC) := by rw [hbez]; omega
    dsimp [k]; grind
  have hkC : bC = k * aC := by
    rcases Int.mul_eq_zero.1 (show aZ * (bC - k * aC) = 0 by grind) with h | h <;> omega
  have hkX : bX = k * aX := by
    rcases Int.mul_eq_zero.1 (show aZ * (bX - k * aX) = 0 by grind) with h | h <;> omega
  have hkY : bY = k * aY := by
    rcases Int.mul_eq_zero.1 (show aZ * (bY - k * aY) = 0 by grind) with h | h <;> omega
  have hksum : bC + bX + bY + bZ = k * (aC + aX + aY + aZ) := by
    rw [hkC, hkX, hkY, hkZ, Int.mul_add, Int.mul_add, Int.mul_add]
  have hk_pos : 0 < k := Int.pos_of_mul_pos_left (show 0 < k * (aC + aX + aY + aZ) by omega) (show 0 < aC + aX + aY + aZ by omega)
  have hk_le : k ≤ 1 := by
    by_cases h2 : 2 ≤ k
    · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ aC by omega); omega
    · omega
  have hkeq : k = 1 := by omega
  rw [hkeq, Int.one_mul] at hkC hkX hkY hkZ
  exact ⟨hkC, hkX, hkY, hkZ⟩

/-- Main Theorem 2B: Exact If-and-Only-If Characterization of the 3D Box Support-4 Ceiling. -/
theorem box3d_davenport4_ceiling_iff {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3) :
    MinZeroSum4_3D m1 m2 m3 (Ceiling3D m1 m2 m3) ↔ Box3DAttainsCeiling m1 m2 m3 := by
  constructor
  · rintro ⟨x1, y1, z1, x2, y2, z2, x3, y3, z3, x4, y4, z4, a1, a2, a3, a4,
      hb1, hb2, hb3, hb4, hne12, hne13, hne14, hne23, hne24, hne34,
      ha1, ha2, ha3, ha4, hLeq, hz, hmin⟩
    by_cases hdet : det3 x1 y1 z1 x2 y2 z2 x3 y3 z3 = 0
    · have hlt := rank_le2_3d_min4_lt_ceiling hm1 hm2 hm3 hb1 hb2 hb3 hb4
        hne12 hne13 hne14 hne23 hne24 hne34 ha1 ha2 ha3 ha4 hz hmin hdet
      omega
    · exact ((rank3_3d_min4_bound_and_lock hm1 hm2 hm3 hb1 hb2 hb3 hb4
        ha1 ha2 ha3 ha4 hz hmin hdet).2 hLeq.symm).2
  · rintro (hpos | hneg)
    · obtain ⟨haC, haX, haY, haZ, hsum, hbC, hbX, hbY, hbZ, hne1, hne2, hne3, hne4, hne5, hne6, hz, hmin⟩ :=
        chiralPlus_minZeroSum4_3D hm1 (by omega) (by omega) hpos
      exact ⟨-m1, m2, -m3, m1 - 1, m2, m3, m1, -(m2 - 1), -m3, -m1, -m2, m3 - 1,
        chiralDC m1 m2 m3, chiralDX m1 m2 m3, chiralDY m1 m2 m3, chiralDZ m1 m2 m3,
        hbC, hbX, hbY, hbZ, hne1, hne2, hne3, hne4, hne5, hne6,
        by omega, by omega, by omega, by omega, hsum.symm, hz, hmin⟩
    · -- Swap y <-> z in chiralPlus_minZeroSum4_3D!
      have hgcd' : Int.gcd (4 * m3 * m2 - 2 * m2 + 1) (4 * m2 * m1 - 2 * m1 + 1) = 1 := by
        have e1 : 4 * m3 * m2 - 2 * m2 + 1 = 4 * m2 * m3 - 2 * m2 + 1 := by grind
        have e2 : 4 * m2 * m1 - 2 * m1 + 1 = 4 * m1 * m2 - 2 * m1 + 1 := by grind
        rw [e1, e2]; exact hneg
      obtain ⟨haC, haX, haY, haZ, hsum, hbC, hbX, hbY, hbZ, hne1, hne2, hne3, hne4, hne5, hne6, hz, hmin⟩ :=
        chiralPlus_minZeroSum4_3D hm1 (by omega) (by omega) hgcd'
      have hceil_swap : Ceiling3D m1 m3 m2 = Ceiling3D m1 m2 m3 := by dsimp [Ceiling3D]; grind
      refine ⟨-m1, -m2, m3, m1 - 1, m2, m3, m1, -m2, -(m3 - 1), -m1, m2 - 1, -m3,
        chiralDC m1 m3 m2, chiralDX m1 m3 m2, chiralDY m1 m3 m2, chiralDZ m1 m3 m2,
        ⟨hbC.1, hbC.2.1, hbC.2.2.2.2.1, hbC.2.2.2.2.2, hbC.2.2.1, hbC.2.2.2.1⟩,
        ⟨hbX.1, hbX.2.1, hbX.2.2.2.2.1, hbX.2.2.2.2.2, hbX.2.2.1, hbX.2.2.2.1⟩,
        ⟨hbY.1, hbY.2.1, hbY.2.2.2.2.1, hbY.2.2.2.2.2, hbY.2.2.1, hbY.2.2.2.1⟩,
        ⟨hbZ.1, hbZ.2.1, hbZ.2.2.2.2.1, hbZ.2.2.2.2.2, hbZ.2.2.1, hbZ.2.2.2.1⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, by omega,
        ⟨hz.1, hz.2.2, hz.2.1⟩,
        fun b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hy, hz'⟩ =>
          hmin b1 b2 b3 b4 h1 h2 h3 h4 h5 h6 h7 h8 hp ⟨hx, hz', hy⟩⟩
      · intro h; have := congrArg Prod.fst h; dsimp only at this; omega
      · intro h; have := congrArg Prod.fst h; dsimp only at this; omega
      · intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega
      · intro h; have := congrArg Prod.fst h; dsimp only at this; omega
      · intro h; have := congrArg Prod.fst h; dsimp only at this; omega
      · intro h; have := congrArg Prod.fst h; dsimp only at this; omega

/-- Corollary 2C (3D Cube Obstruction): NO 3D cube `[-m, m]^3` (`m ≥ 2`) ever achieves
    the 3D ceiling `8*m^3 + (2*m - 1)^3` (because `4*m^2 - 2*m + 1 ≥ 13` divides all 4 determinants). -/
theorem cube3d_never_attains_ceiling {m : Int} (hm : 2 ≤ m) :
    ¬ MinZeroSum4_3D m m m (Ceiling3D m m m) ∧
    ∀ L, MinZeroSum4_3D m m m L → L ≤ Ceiling3D m m m - 1 := by
  have hnot : ¬ Box3DAttainsCeiling m m m := by
    rintro (h | h)
    · have hge : 13 ≤ 4 * m * m - 2 * m + 1 := by
        have p : 4 ≤ m * m := Int.mul_le_mul hm hm (by omega) (by omega)
        have h4 : 4 * m * m = 4 * (m * m) := by grind
        have p2 : 2 * m ≤ m * m := Int.mul_le_mul_of_nonneg_right hm (by omega)
        omega
      have hsame : Int.gcd (4 * m * m - 2 * m + 1) (4 * m * m - 2 * m + 1) = (4 * m * m - 2 * m + 1).natAbs := by
        change Nat.gcd _ _ = _; exact Nat.gcd_self _
      rw [hsame] at h; omega
    · have hge : 13 ≤ 4 * m * m - 2 * m + 1 := by
        have p : 4 ≤ m * m := Int.mul_le_mul hm hm (by omega) (by omega)
        have h4 : 4 * m * m = 4 * (m * m) := by grind
        have p2 : 2 * m ≤ m * m := Int.mul_le_mul_of_nonneg_right hm (by omega)
        omega
      have hsame : Int.gcd (4 * m * m - 2 * m + 1) (4 * m * m - 2 * m + 1) = (4 * m * m - 2 * m + 1).natAbs := by
        change Nat.gcd _ _ = _; exact Nat.gcd_self _
      rw [hsame] at h; omega
  have hnm : ¬ MinZeroSum4_3D m m m (Ceiling3D m m m) :=
    fun h => hnot ((box3d_davenport4_ceiling_iff hm (by omega) (by omega)).1 h)
  refine ⟨hnm, fun L hL => ?_⟩
  have hle := box3d_davenport4_le_ceiling hm (by omega) (by omega) hL
  by_cases heq : L = Ceiling3D m m m
  · rw [heq] at hL; exact False.elim (hnm hL)
  · omega

/-- Corollary 2D (Three Infinite Sharp 3D Box Families):
    For every `m ≥ 2`, `(m, m, m+1)`, `(m, m+1, m+1)`, and `(m, m+1, m+2)` ALL attain
    the exact 3D box ceiling `8*m1*m2*m3 + (2*m1 - 1)*(2*m2 - 1)*(2*m3 - 1)`. -/
theorem box3d_sharp_consecutive_families {m : Int} (hm : 2 ≤ m) :
    MinZeroSum4_3D m m (m + 1) (Ceiling3D m m (m + 1)) ∧
    MinZeroSum4_3D m (m + 1) (m + 1) (Ceiling3D m (m + 1) (m + 1)) ∧
    MinZeroSum4_3D m (m + 1) (m + 2) (Ceiling3D m (m + 1) (m + 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (m, m, m+1): A = 4m^2 + 2m - 1, B = 4m^2 + 2m + 1 (consecutive odd integers!)
    rw [box3d_davenport4_ceiling_iff hm (by omega) (by omega)]
    left
    refine (int_gcd_eq_one_iff _ _).2 ⟨-(2 * m * m + m + 1), 2 * m * m + m, by grind⟩
  · -- (m, m+1, m+1): Orientation - has A- = 4m^2 + 6m + 3, B- = 4m^2 + 2m + 1
    -- Even better: Orientation + has A+ = 4(m+1)^2 - 2(m+1) + 1 = 4m^2+6m+3, B+ = 4m^2+2m+1, C+ = 4m^2+2m-1;
    -- wait: Orientation - has A- = 4(m+1)^2 - 2(m+1) + 1 = 4m^2 + 6m + 3, B- = 4m(m+1) - 2m + 1 = 4m^2 + 2m + 1!
    -- Check (A-) - (B-) = 4m + 2 = 2*(2m + 1), and B- = 4m^2 + 2m + 1 = m*(2m+1)*2 + 1 -> coprime!
    rw [box3d_davenport4_ceiling_iff hm (by omega) (by omega)]
    left
    refine (int_gcd_eq_one_iff _ _).2 ⟨-m, m + 1, ?_⟩
    -- Check: (-m)*(4m^2+6m+3) + (m+1)*(4m^2+2m+1) = (-4m^3-6m^2-3m)+(4m^3+6m^2+3m+1) = 1!!
    grind
  · -- (m, m+1, m+2): A = 4m^2 + 10m + 5, B = 4m^2 + 6m + 1; A - B = 4(m+1), B = (4m+2)(m+1) - 1!
    -- Check: (2m + 1)*B - (2m + 1)*... wait:
    -- B = 4m^2 + 6m + 1, A - B = 4m + 4.
    -- 2*(m+1)*(2m+1) - B = (4m^2 + 6m + 2) - (4m^2 + 6m + 1) = 1!!
    -- Wait: (2m+1)*(A - B) = 4(2m+1)(m+1) = 2*(4m^2 + 6m + 2) = 2*B + 2 -> divided by 2:
    -- Even cleaner: let u = -(2m^2 + 3m + 1)... wait: check (m+1)*?
    -- A - B = 4m + 4, B = 4m^2 + 6m + 1 = (m + 1)*(4m + 2) - 1, and (4m + 4) - (4m + 2) = 2!
    -- So (2m + 1)*A - (2m + 3)*B = (8m^3+24m^2+20m+5) - (8m^3+24m^2+20m+3) = 2!
    -- Wait: B is odd, so gcd(A, B) | 2 => gcd(A, B) = 1! Explicitly:
    -- 2 = (2m + 1)*A - (2m + 3)*B, and B = 2*(2m^2 + 3m) + 1 -> 1 = B - (2m^2 + 3m)*2!
    rw [box3d_davenport4_ceiling_iff hm (by omega) (by omega)]
    left
    refine (int_gcd_eq_one_iff _ _).2
      ⟨-(2 * m * m + 3 * m) * (2 * m + 1), 1 + (2 * m * m + 3 * m) * (2 * m + 3), by grind⟩

end Box3DDavenportSpectrum


