import Init

/-! Dominance minima in the integral apartment of a three-step filtration. -/
namespace ShtukaExtVisibility.Sector

abbrev Vertex := Int × Int

def Stable (a b v : Int) (p : Vertex) : Prop :=
  -a ≤ p.1 ∧ -b ≤ p.2 ∧ -min v (a + b) ≤ p.1 + p.2

def Below (p q : Vertex) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

def Tip (a b v : Int) (p : Vertex) : Prop :=
  Stable a b v p ∧ ∀ q, Stable a b v q → Below q p → q = p

def width (a b v : Int) : Nat := (a + b - v).toNat

def edge (a b v : Int) (t : Nat) : Vertex :=
  (-a + t, -b + (width a b v : Int) - t)

theorem generator_test (a b v k₁ k₂ k₃ : Int) :
    Stable a b v (k₂ - k₁, k₃ - k₂) ↔
      0 ≤ a + k₂ - k₁ ∧ 0 ≤ b + k₃ - k₂ ∧ 0 ≤ v + k₃ - k₁ := by
  simp only [Stable, Int.min_def]
  split <;> omega

theorem stable_iff (a b v : Int) (p : Vertex) :
    Stable a b v p ↔ 0 ≤ p.1 + a ∧ 0 ≤ p.2 + b ∧
      (width a b v : Int) ≤ (p.1 + a) + (p.2 + b) := by
  simp only [Stable, width, Int.min_def]
  split <;> omega

/-- Strict slack in the sum permits at least one coordinate to decrease. -/
theorem tip_iff (a b v : Int) (p : Vertex) :
    Tip a b v p ↔ 0 ≤ p.1 + a ∧ 0 ≤ p.2 + b ∧
      (p.1 + a) + (p.2 + b) = (width a b v : Int) := by
  simp only [Tip, stable_iff, Below]
  constructor
  · rintro ⟨⟨hx, hy, hs⟩, h⟩
    refine ⟨hx, hy, ?_⟩
    by_cases he : (p.1 + a) + (p.2 + b) = (width a b v : Int)
    · exact he
    by_cases hp : 0 < p.1 + a
    · have e := h (p.1 - 1, p.2) (by simp only; omega) (by simp only; omega)
      have := congrArg Prod.fst e
      simp only at this
      omega
    · have e := h (p.1, p.2 - 1) (by simp only; omega) (by simp only; omega)
      have := congrArg Prod.snd e
      simp only at this
      omega
  · rintro ⟨hx, hy, hs⟩
    refine ⟨by omega, ?_⟩
    intro q hq hb
    exact Prod.ext (by omega) (by omega)

theorem no_corner {a b v : Int} (h : a + b ≤ v) (p : Vertex) :
    Tip a b v p ↔ p = (-a, -b) := by
  rw [tip_iff, Prod.ext_iff]
  simp only [width]
  omega

theorem genuine_corner {a b v : Int} (h : v < a + b) (p : Vertex) :
    Tip a b v p ↔ ∃ t : Int, 0 ≤ t ∧ t ≤ a + b - v ∧ p = (-a + t, -v + a - t) := by
  rw [tip_iff]
  simp only [width, Prod.ext_iff]
  constructor
  · intro hp
    exact ⟨p.1 + a, by omega⟩
  · rintro ⟨t, ht⟩
    omega

/-- A bijection with an initial segment, including the degenerate edge. -/
theorem tip_cardinality (a b v : Int) :
    ∃ f : Fin (width a b v + 1) → Vertex,
      (∀ i j, f i = f j → i = j) ∧ (∀ p, Tip a b v p ↔ ∃ i, f i = p) := by
  refine ⟨fun i => edge a b v i.val, ?_, ?_⟩
  · intro i j e
    have h := congrArg Prod.fst e
    simp only [edge] at h
    exact Fin.ext (by omega)
  · intro p
    rw [tip_iff]
    constructor
    · intro hp
      refine ⟨⟨(p.1 + a).toNat, by omega⟩, ?_⟩
      simp only [edge, Prod.ext_iff]
      omega
    · rintro ⟨i, rfl⟩
      simp only [edge]
      omega

theorem distinct_tips {a b v : Int} (h : v < a + b) :
    ∃ p q, Tip a b v p ∧ Tip a b v q ∧ p ≠ q := by
  refine ⟨edge a b v 0, edge a b v 1, ?_⟩
  simp only [tip_iff, edge, width, Ne, Prod.ext_iff]
  omega

def Midpoint (a b v : Int) (p : Vertex) : Prop :=
  let l := edge a b v 0
  let r := edge a b v (width a b v)
  2 * p.1 = l.1 + r.1 ∧ 2 * p.2 = l.2 + r.2

theorem midpoint_integral_iff (a b v : Int) :
    (∃ p, Midpoint a b v p) ↔ width a b v % 2 = 0 := by
  simp only [Midpoint, edge]
  constructor
  · rintro ⟨p, hp⟩
    omega
  · intro h
    exact ⟨(-a + (width a b v : Int) / 2, -b + (width a b v : Int) / 2), by simp only; omega⟩

theorem integral_midpoint_is_tip {a b v : Int} {p : Vertex} (h : Midpoint a b v p) :
    Tip a b v p := by
  rw [tip_iff]
  simp only [Midpoint, edge] at h
  omega

theorem odd_no_midpoint {a b v : Int} (h : width a b v % 2 = 1) :
    ¬ ∃ p, Midpoint a b v p := by
  rw [midpoint_integral_iff]
  omega

end ShtukaExtVisibility.Sector
