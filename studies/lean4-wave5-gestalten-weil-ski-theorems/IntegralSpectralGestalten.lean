-- uncompiled_source
-- NO_FORCED_LINK. Split filtrations and rational matrices only.
import Mathlib

namespace IntegralSpectralGestalten

-- A common split basis labels the lines. Weight x survives at level i iff i ≤ x.
abbrev Jet (n : ℕ) := Fin n → ℤ

def cut (x i : ℤ) : ℤ := if i ≤ x then 1 else 0

theorem cut_diff (x i : ℤ) :
    cut x i - cut x (i + 1) = if x = i then 1 else 0 := by
  unfold cut
  split_ifs <;> omega

def interRank {n : ℕ} (P Q : Jet n) (i j : ℤ) : ℤ :=
  ∑ k, cut (P k) i * cut (Q k) j

-- The mixed difference counts the exact bidegrees whose differences form pos.
theorem exact_bidegree {n : ℕ} (P Q : Jet n) (i j : ℤ) :
    interRank P Q i j - interRank P Q (i + 1) j -
      interRank P Q i (j + 1) + interRank P Q (i + 1) (j + 1) =
      ∑ k, (if P k = i then (1 : ℤ) else 0) * (if Q k = j then 1 else 0) := by
  simp only [interRank, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← cut_diff (P k) i, ← cut_diff (Q k) j]
  ring

-- These are labelled positions, before sorting.
def pos {n : ℕ} (P Q : Jet n) : Jet n := fun k => Q k - P k

def deg {n : ℕ} (P : Jet n) : ℤ := ∑ k, P k

theorem degree_pos {n : ℕ} (P Q : Jet n) :
    deg (pos P Q) = deg Q - deg P := by
  simp only [deg, pos, Finset.sum_sub_distrib]

theorem degree_matching {n : ℕ} (P Q : Jet n) (e : Equiv.Perm (Fin n)) :
    deg (pos P (Q ∘ e)) = deg Q - deg P := by
  rw [degree_pos]
  exact congrArg (fun z => z - deg P) (Equiv.sum_comp e Q)

-- F i is the constant jet on piece i. Only the first m cuts contribute.
def defect {n : ℕ} (F : ℕ → Jet n) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, deg (pos (F i) (F (i + 1)))

theorem defect_endpoints {n : ℕ} (F : ℕ → Jet n) (m : ℕ) :
    defect F m = deg (F m) - deg (F 0) := by
  induction m with
  | zero => simp [defect]
  | succ m ih =>
    unfold defect at ih ⊢
    rw [Finset.sum_range_succ, ih, degree_pos]
    ring

theorem closed_loop {n : ℕ} (F : ℕ → Jet n) (m : ℕ) (h : F m = F 0) :
    defect F m = 0 := by
  rw [defect_endpoints, h, sub_self]

theorem closed_matched_legs {n : ℕ} (F : ℕ → Jet n) (m : ℕ)
    (e : ℕ → Equiv.Perm (Fin n)) (h : F m = F 0) :
    (∑ i ∈ Finset.range m, deg (pos (F i) (F (i + 1) ∘ e i))) = 0 := by
  calc
    _ = defect F m := by
      unfold defect
      apply Finset.sum_congr rfl
      intro i _
      rw [degree_matching, degree_pos]
    _ = 0 := closed_loop F m h

-- The successive pieces at the cuts 1, 2 and 4. The final jump sorts to (-2,0).
def threeCuts : ℕ → Jet 2
  | 1 => ![1, 1]
  | 2 => ![0, 2]
  | _ => ![0, 0]

theorem three_cut_degrees :
    deg (pos (threeCuts 0) (threeCuts 1)) = 2 ∧
    deg (pos (threeCuts 1) (threeCuts 2)) = 0 ∧
    deg (pos (threeCuts 2) (threeCuts 3)) = -2 ∧ defect threeCuts 3 = 0 := by
  refine ⟨?_, ?_, ?_, closed_loop threeCuts 3 rfl⟩ <;>
    norm_num [deg, pos, Fin.sum_univ_two, threeCuts]

def openLeg (i : ℕ) : Jet 1 := fun _ => (i : ℤ)

theorem open_leg_failure : openLeg 1 ≠ openLeg 0 ∧ defect openLeg 1 = 1 := by
  constructor
  · intro h
    have he := congrFun h (0 : Fin 1)
    norm_num [openLeg] at he
  · rw [defect_endpoints]
    simp [deg, openLeg]

theorem no_lines (F : ℕ → Jet 0) (m : ℕ) : defect F m = 0 := by
  simp [defect_endpoints, deg]

theorem no_cuts {n : ℕ} (F : ℕ → Jet n) : defect F 0 = 0 := by
  simp [defect]

-- Row-major rational matrices. Both adjoint identities have the same normalisation.
structure Mat2 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def trans (X : Mat2) : Mat2 := ⟨X.a, X.c, X.b, X.d⟩

def tr (X : Mat2) : ℚ := X.a + X.d

def pairing (X Y : Mat2) : ℚ := tr (mul (trans X) Y)

def unit11 : Mat2 := ⟨1, 0, 0, 0⟩

theorem trace_duality (U X Y : Mat2) :
    pairing (mul U X) Y = pairing X (mul (trans U) Y) ∧
    pairing (mul X U) Y = pairing X (mul Y (trans U)) ∧
    pairing unit11 unit11 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [pairing, tr, mul, trans, unit11] <;> ring

theorem trace_squares (X : Mat2) :
    pairing X X = X.a ^ 2 + X.b ^ 2 + X.c ^ 2 + X.d ^ 2 := by
  simp only [pairing, tr, mul, trans]
  ring

theorem trace_nonnegative (X : Mat2) : 0 ≤ pairing X X := by
  rw [trace_squares]
  positivity

def jumpMatrix (e : ℚ) : Mat2 := ⟨-e, 0, 0, e⟩

theorem balanced_height (e : ℚ) :
    tr (jumpMatrix e) = 0 ∧ pairing (jumpMatrix e) (jumpMatrix e) = 2 * e ^ 2 := by
  rw [trace_squares]
  constructor <;> simp only [tr, jumpMatrix] <;> ring

def rotation : Mat2 := ⟨0, -1, 1, 0⟩

theorem missing_transpose :
    tr (mul rotation rotation) = -2 ∧ pairing rotation rotation = 2 := by
  norm_num [rotation, pairing, tr, mul, trans]

-- Rank one. Negating the usual pairing preserves both adjoints but loses positivity.
def negativePair (x y : ℚ) : ℚ := -(x * y)

theorem negative_duality (u x y : ℚ) :
    negativePair (u * x) y = negativePair x (u * y) ∧
    negativePair (x * u) y = negativePair x (y * u) := by
  constructor <;> unfold negativePair <;> ring

theorem negative_unit : negativePair 1 1 = -1 ∧ negativePair 1 1 < 0 := by
  norm_num [negativePair]

end IntegralSpectralGestalten
