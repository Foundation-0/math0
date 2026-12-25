import Mathlib

/-!
# An axiomatisation of complete CAT(0) Euclidean cones (`CatZeroCone`)

`CatZeroCone` is a custom class that axiomatises properties which a genuine complete CAT(0)
Euclidean cone satisfies (Bridson–Haefliger, Metric Spaces of Non-Positive Curvature, 1999,
I.5.6, II.1, II.3.14; Berg–Nikolaev 2008; Reshetnyak 1968): an apex `0`, nonnegative scaling
`t • x`, an inner product determined by the law of cosines at `0`, and a binary operation
`x ∔ y` satisfying superadditivity of `⟪z, ·⟫` and the Bruhat–Tits norm-square inequality.

**Scope.** In informal sources `x ∔ y` is twice the geodesic midpoint of `x` and `y`, but nothing
in this file ties `∔` to midpoints or geodesics, and the CAT(0) comparison inequality is not
stated. So every genuine complete CAT(0) cone is a `CatZeroCone` (the lower barriers therefore
apply to CAT(0) cones), but showing that a space is a `CatZeroCone` (as for `Book.cone`
and the upper-bound witnesses) does **not** show it is CAT(0). Equivalence with CAT(0) cones is
cited, not formalised.
-/

open Set Filter Topology NNReal RealInnerProductSpace

private theorem le_mul_of_forall_two_mul_le_sq_add_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (le : ∀ t : ℝ≥0, 2 * (t * c) ≤ (t * a) ^ 2 + b ^ 2) : c ≤ a * b := by
  refine le_mul_of_forall_lt₀ fun a' ha' b' hb' => ?_
  obtain ⟨_, _⟩ : 0 < a' ∧ 0 < b' := ⟨ha.trans_lt ha', hb.trans_lt hb'⟩
  have optimal : 2 * (b' / a' * c) ≤ (b' / a' * a') ^ 2 + b' ^ 2 := calc
    _ ≤ (b' / a' * a) ^ 2 + b ^ 2 := le ⟨b' / a', by positivity⟩
    _ ≤ _ := by gcongr
  field_simp at optimal
  linarith

/-- Binary cone addition `x ∔ y` (twice the midpoint in a CAT(0) cone). -/
class ConeAdd (X : Type*) where
  /-- Cone sum `x ∔ y`. -/
  coneAdd : X → X → X

@[inherit_doc] scoped[CatZeroCone] infixl:65 " ∔ " => ConeAdd.coneAdd

open scoped CatZeroCone

/-- The axiom class described above: apex `0`, scaling by `ℝ≥0`, law-of-cosines inner product,
and a binary operation `x ∔ y` with superadditivity of `⟪z, ·⟫` and the Bruhat–Tits inequality
(see the module docstring: this is not proved equivalent to CAT(0)). -/
class CatZeroCone (X : Type*) extends
    MetricSpace X, CompleteSpace X, Zero X, SMul ℝ≥0 X, Inner ℝ X, ConeAdd X where
  inner_eq : ∀ x y : X, ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2
  inner_smul_left : ∀ (a : ℝ≥0) (x y : X), ⟪a • x, y⟫ = a * ⟪x, y⟫
  inner_add_inner_le : ∀ z x y : X, ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫
  inner_coneAdd_self_le : ∀ x y : X, ⟪x ∔ y, x ∔ y⟫ ≤ ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫

attribute [instance 100] CatZeroCone.toMetricSpace CatZeroCone.toCompleteSpace CatZeroCone.toInner

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X]

/-- Norm as distance to the apex. -/
instance (priority := 100) toNorm : Norm X := ⟨fun x => dist x 0⟩

theorem norm_def (x : X) : ‖x‖ = dist x 0 := rfl

theorem norm_nonneg (x : X) : 0 ≤ ‖x‖ := dist_nonneg

@[simp] theorem norm_zero : ‖(0 : X)‖ = 0 := dist_self _

@[simp] theorem norm_eq_zero {x : X} : ‖x‖ = 0 ↔ x = 0 := dist_eq_zero

theorem inner_def (x y : X) : ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 := inner_eq x y

theorem inner_comm (x y : X) : ⟪x, y⟫ = ⟪y, x⟫ := by
  simp only [inner_def, dist_comm, add_comm]

@[simp] theorem inner_zero_left (x : X) : ⟪(0 : X), x⟫ = 0 := by
  simp [inner_def, norm_def, dist_comm]

@[simp] theorem inner_zero_right (x : X) : ⟪x, (0 : X)⟫ = 0 := by
  rw [inner_comm, inner_zero_left]

theorem inner_self (x : X) : ⟪x, x⟫ = ‖x‖ ^ 2 := by
  simp [inner_def]

theorem dist_sq_eq (x y : X) : dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
  rw [inner_def]
  ring

theorem eq_of_norm_sq_add_norm_sq_le_two_mul_inner {x y : X} (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 * ⟪x, y⟫) :
    x = y := by
  have dist_sq_nonpos : dist x y ^ 2 ≤ 0 := by linarith [dist_sq_eq x y]
  simpa using dist_sq_nonpos

theorem eq_of_inner_self_le {x y : X} (hx : ⟪x, x⟫ ≤ ⟪x, y⟫) (hy : ⟪y, y⟫ ≤ ⟪y, x⟫) : x = y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
    linarith [inner_self x, inner_self y, inner_comm x y]

theorem ext_inner_right {x y : X} (h : ∀ z, ⟪x, z⟫ = ⟪y, z⟫) : x = y :=
  eq_of_inner_self_le (by rw [h, inner_comm]) (by rw [← h, inner_comm])

instance (priority := 100) : MulActionWithZero ℝ≥0 X where
  one_smul _ := ext_inner_right (by simp [inner_smul_left])
  mul_smul _ _ _ := ext_inner_right (by simp [inner_smul_left, mul_assoc])
  zero_smul _ := ext_inner_right (by simp [inner_smul_left])
  smul_zero _ := ext_inner_right (by simp [inner_smul_left])

theorem inner_smul_right (a : ℝ≥0) (x y : X) : ⟪x, a • y⟫ = a * ⟪x, y⟫ := by
  rw [inner_comm, inner_smul_left, inner_comm]

theorem inner_smul_smul (a b : ℝ≥0) (x y : X) : ⟪a • x, b • y⟫ = a * b * ⟪x, y⟫ := by
  rw [inner_smul_left, inner_smul_right, mul_assoc]

theorem dist_smul_smul (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow]
  simp only [dist_sq_eq, ← inner_self, inner_smul_smul]
  ring

theorem norm_smul (a : ℝ≥0) (x : X) : ‖a • x‖ = a * ‖x‖ := by
  simpa only [norm_def, smul_zero] using dist_smul_smul a x 0

theorem le_inner_coneAdd_coneAdd (x y x' y' : X) :
    ⟪x, x'⟫ + ⟪x, y'⟫ + (⟪y, x'⟫ + ⟪y, y'⟫) ≤ ⟪x ∔ y, x' ∔ y'⟫ := by
  grw [inner_add_inner_le, inner_add_inner_le, inner_comm x, inner_comm y, inner_add_inner_le,
    inner_comm]

theorem norm_coneAdd_sq (x y : X) : ‖x ∔ y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫ := by
  simp only [← inner_self]
  linarith [inner_coneAdd_self_le x y, le_inner_coneAdd_coneAdd x y x y, inner_comm x y]

theorem inner_self_coneAdd (x y : X) : ⟪x, x ∔ y⟫ = ‖x‖ ^ 2 + ⟪x, y⟫ := by
  have at_x := inner_add_inner_le x x y
  have at_y := inner_add_inner_le y x y
  have at_sum := inner_add_inner_le (x ∔ y) x y
  simp only [inner_self, norm_coneAdd_sq, inner_comm (x ∔ y), inner_comm y x] at at_x at_y at_sum
  linarith

theorem eq_coneAdd_of_norm_sq_add_le_inner {s x y : X}
    (le : ‖s‖ ^ 2 + (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫) ≤ 2 * (⟪s, x⟫ + ⟪s, y⟫)) : s = x ∔ y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by grw [norm_coneAdd_sq, le, inner_add_inner_le])

theorem coneAdd_comm (x y : X) : x ∔ y = y ∔ x := eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
  grw [← le_inner_coneAdd_coneAdd, norm_coneAdd_sq, norm_coneAdd_sq, inner_self, inner_self]
  linarith

theorem eq_coneAdd_of_inner_eq_add {s x y : X} (at_s : ⟪s, s⟫ = ⟪s, x⟫ + ⟪s, y⟫)
    (at_x : ⟪x, s⟫ = ⟪x, x⟫ + ⟪x, y⟫) (at_y : ⟪y, s⟫ = ⟪y, x⟫ + ⟪y, y⟫) : s = x ∔ y := by
  refine eq_coneAdd_of_norm_sq_add_le_inner ?_
  simp only [← inner_self]
  linarith [inner_comm s x, inner_comm s y, inner_comm x y]

theorem smul_coneAdd_smul (a b : ℝ≥0) (x : X) : a • x ∔ b • x = (a + b) • x :=
  .symm <| eq_coneAdd_of_norm_sq_add_le_inner <| by
    simp only [norm_smul, inner_smul_smul, inner_self, NNReal.coe_add]
    exact le_of_eq (by ring)

@[simp] theorem coneAdd_zero (x : X) : x ∔ 0 = x := by
  simpa using smul_coneAdd_smul 1 0 x

@[simp] theorem zero_coneAdd (x : X) : 0 ∔ x = x := by
  rw [coneAdd_comm, coneAdd_zero]

theorem dist_coneAdd_coneAdd_sq_le_add (x y x' y' : X) : dist (x ∔ y) (x' ∔ y') ^ 2 ≤
    dist x x' ^ 2 + dist y y' ^ 2 + 2 * (⟪x, y⟫ - ⟪x', y⟫ - ⟪x, y'⟫ + ⟪x', y'⟫) := by
  simp only [dist_sq_eq, norm_coneAdd_sq]
  linarith [le_inner_coneAdd_coneAdd x y x' y', inner_comm y x']

theorem dist_coneAdd_right_le (x y z : X) : dist (x ∔ z) (y ∔ z) ≤ dist x y :=
  le_of_sq_le_sq (by simpa using dist_coneAdd_coneAdd_sq_le_add x z y z) dist_nonneg

theorem dist_coneAdd_coneAdd_le (x y x' y' : X) :
    dist (x ∔ y) (x' ∔ y') ≤ dist x x' + dist y y' := by
  grw [dist_triangle _ (x' ∔ y), dist_coneAdd_right_le, coneAdd_comm x', coneAdd_comm x',
    dist_coneAdd_right_le]

theorem norm_coneAdd_le (x y : X) : ‖x ∔ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [norm_def, coneAdd_zero] using dist_coneAdd_coneAdd_le x y 0 0

/-- Reshetnyak's quadruple inequality in a CAT(0) cone. -/
theorem inner_sub_sub_add_le_dist_mul_dist (x x' y y' : X) :
    ⟪x, y⟫ - ⟪x', y⟫ - ⟪x, y'⟫ + ⟪x', y'⟫ ≤ dist x x' * dist y y' := by
  refine le_mul_of_forall_two_mul_le_sq_add_sq dist_nonneg dist_nonneg fun t => ?_
  have expansion := (sq_nonneg _).trans (dist_coneAdd_coneAdd_sq_le_add (t • x) y' (t • x') y)
  simp only [dist_smul_smul, inner_smul_left, dist_comm y'] at expansion
  linarith

theorem inner_sub_inner_le (x y y' : X) : ⟪x, y⟫ - ⟪x, y'⟫ ≤ ‖x‖ * dist y y' := by
  simpa [norm_def] using inner_sub_sub_add_le_dist_mul_dist x 0 y y'

theorem inner_le_norm_mul_norm (x y : X) : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := by
  simpa [norm_def] using inner_sub_inner_le x y 0

/-- Two points are opposite when their cone sum is the apex `0`. -/
def IsOpposite (n n' : X) : Prop := n ∔ n' = 0

theorem dist_self_coneAdd (x y : X) : dist x (x ∔ y) = ‖y‖ := by
  rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg y), dist_sq_eq, norm_coneAdd_sq, inner_self_coneAdd]
  ring

theorem IsOpposite.norm_eq {n n' : X} (h : IsOpposite n n') : ‖n'‖ = ‖n‖ :=
  calc ‖n'‖ = dist n (n ∔ n') := (dist_self_coneAdd n n').symm
    _ = ‖n‖ := by rw [h, norm_def]

end CatZeroCone
