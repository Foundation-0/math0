import Init

namespace Cancellation

/-- A two-sided inverse on specified subsets. No constraint on the maps outside them. -/
structure Bijection {X Y : Type} (P : X → Prop) (Q : Y → Prop)
    (f : X → Y) (g : Y → X) : Prop where
  forward : ∀ x, P x → Q (f x) ∧ g (f x) = x
  backward : ∀ y, Q y → P (g y) ∧ f (g y) = y

theorem squareNonneg (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hn hn
    grind

/-- Only the identities needed for the matrix argument. Both concrete instances
    below the root module prove these laws entry by entry over the rationals. -/
structure MatrixLaws (M : Type) where
  mul : M → M → M
  one : M
  two : M
  plus : M → M
  minus : M → M
  neg : M → M
  tr : M → M
  inv : M → M
  det : M → Rat
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  leftId : ∀ x, mul one x = x
  rightId : ∀ x, mul x one = x
  transpose : ∀ x y, tr (mul x y) = mul (tr y) (tr x)
  transposeId : tr one = one
  detMul : ∀ x y, det (mul x y) = det x * det y
  detTwo : det two ≠ 0
  leftInv : ∀ x, det x ≠ 0 → mul (inv x) x = one
  rightInv : ∀ x, det x ≠ 0 → mul x (inv x) = one
  commute : ∀ x, mul (plus x) (minus x) = mul (minus x) (plus x)
  swap : ∀ x y, mul (plus x) y = minus x → mul x (plus y) = minus y
  double : ∀ x y, mul y (plus x) = minus x → mul (plus y) (plus x) = two
  gram : ∀ x, mul (tr (minus x)) (minus x) = mul (tr (plus x)) (plus x) ↔ tr x = neg x
  equalDet : ∀ x, tr x = neg x → det (minus x) = det (plus x)
  regular : ∀ x, tr x = neg x → det (plus x) ≠ 0

namespace MatrixLaws
variable {M : Type} (m : MatrixLaws M)
local infixl:70 " ⊙ " => m.mul

def skew (x : M) := m.tr x = m.neg x
def orthogonal (x : M) := m.tr x ⊙ x = m.one
def rotation (x : M) := m.orthogonal x ∧ m.det x = 1
def offPole (x : M) := m.det (m.plus x) ≠ 0
def cayley (x : M) := m.minus x ⊙ m.inv (m.plus x)
def graph (x y : M) := y ⊙ m.plus x = m.minus x

theorem solve (x : M) (h : m.offPole x) : m.graph x (m.cayley x) := by
  unfold graph cayley
  rw [m.assoc, m.leftInv _ h, m.rightId]

theorem unique (x y : M) (h : m.offPole x) (g : m.graph x y) : m.cayley x = y := by
  unfold cayley
  rw [← show y ⊙ m.plus x = m.minus x from g, m.assoc, m.rightInv _ h, m.rightId]

theorem bothRegular (x y : M) (g : m.graph x y) : m.offPole x ∧ m.offPole y := by
  have hd := congrArg m.det (m.double x y g)
  rw [m.detMul] at hd
  have hn := m.detTwo
  unfold offPole
  grind

/-- This excludes even one-sided solutions, without evaluating division at zero. -/
theorem pole (x : M) : (¬ ∃ y, m.graph x y) ↔ m.det (m.plus x) = 0 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h ⟨_, m.solve x hn⟩
  · rintro hd ⟨y,g⟩
    exact (m.bothRegular x y g).1 hd

theorem flip (x y : M) (g : m.graph x y) : m.graph y x := by
  have h := (m.bothRegular x y g).1
  apply m.swap
  rw [← m.unique x y h g]
  unfold cayley
  rw [← m.assoc, m.commute, m.assoc, m.rightInv _ h, m.rightId]

theorem roundTrip (x : M) (h : m.offPole x) : m.cayley (m.cayley x) = x :=
  m.unique _ _ (m.bothRegular _ _ (m.solve _ h)).2 (m.flip _ _ (m.solve _ h))

theorem gramTransfer (x y : M) (g : m.graph x y) : m.skew x ↔ m.orthogonal y := by
  have h := (m.bothRegular _ _ g).1
  unfold skew orthogonal
  rw [← m.gram, ← show y ⊙ m.plus x = m.minus x from g, m.transpose]
  constructor
  · intro he
    have hr := congrArg (fun z => z ⊙ m.inv (m.plus x)) he
    rw [m.assoc, m.assoc y, m.rightInv _ h, m.rightId, m.assoc (m.tr (m.plus x)) (m.plus x),
        m.rightInv _ h, m.rightId] at hr
    have hl := congrArg (fun z => m.tr (m.inv (m.plus x)) ⊙ z) hr
    rw [← m.assoc, ← m.assoc, ← m.transpose, m.rightInv _ h, m.transposeId, m.leftId] at hl
    exact hl
  · intro he
    rw [m.assoc, ← m.assoc (m.tr y), he, m.leftId]

theorem proper (x y : M) (g : m.graph x y) (s : m.skew x) : m.rotation y := by
  refine ⟨(m.gramTransfer _ _ g).mp s, ?_⟩
  have d := congrArg m.det (show y ⊙ m.plus x = m.minus x from g)
  rw [m.detMul, m.equalDet x s] at d
  have hn := m.regular x s
  grind

theorem dichotomy :
    Bijection m.skew (fun u => m.rotation u ∧ m.offPole u) m.cayley m.cayley ∧
    ∀ u, (¬ ∃ a, m.graph u a) ↔ m.det (m.plus u) = 0 := by
  refine ⟨⟨?_, ?_⟩, m.pole⟩
  · intro a ha
    have h := m.regular a ha
    have g := m.solve a h
    exact ⟨⟨m.proper _ _ g ha, (m.bothRegular _ _ g).2⟩, m.roundTrip a h⟩
  · rintro u ⟨⟨hu,_⟩,h⟩
    exact ⟨(m.gramTransfer _ _ (m.flip _ _ (m.solve u h))).mpr hu, m.roundTrip u h⟩

end MatrixLaws
end Cancellation
