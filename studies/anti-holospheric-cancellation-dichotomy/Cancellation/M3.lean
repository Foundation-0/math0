import Cancellation.Chart

namespace Cancellation.M3

structure Mat where
  a11 : Rat
  a12 : Rat
  a13 : Rat
  a21 : Rat
  a22 : Rat
  a23 : Rat
  a31 : Rat
  a32 : Rat
  a33 : Rat

def one : Mat :=
  ⟨1, 0, 0,
   0, 1, 0,
   0, 0, 1⟩

def two : Mat :=
  ⟨2, 0, 0,
   0, 2, 0,
   0, 0, 2⟩

def tr (x : Mat) : Mat :=
  ⟨x.a11, x.a21, x.a31,
   x.a12, x.a22, x.a32,
   x.a13, x.a23, x.a33⟩

def neg (x : Mat) : Mat :=
  ⟨-x.a11, -x.a12, -x.a13,
   -x.a21, -x.a22, -x.a23,
   -x.a31, -x.a32, -x.a33⟩

def plus (x : Mat) : Mat :=
  ⟨1 + x.a11, x.a12, x.a13,
   x.a21, 1 + x.a22, x.a23,
   x.a31, x.a32, 1 + x.a33⟩

def minus (x : Mat) : Mat :=
  ⟨1 - x.a11, -x.a12, -x.a13,
   -x.a21, 1 - x.a22, -x.a23,
   -x.a31, -x.a32, 1 - x.a33⟩

def scale (r : Rat) (x : Mat) : Mat :=
  ⟨r*x.a11, r*x.a12, r*x.a13,
   r*x.a21, r*x.a22, r*x.a23,
   r*x.a31, r*x.a32, r*x.a33⟩

def mul (x y : Mat) : Mat :=
  ⟨x.a11*y.a11 + x.a12*y.a21 + x.a13*y.a31, x.a11*y.a12 + x.a12*y.a22 + x.a13*y.a32, x.a11*y.a13 + x.a12*y.a23 + x.a13*y.a33,
   x.a21*y.a11 + x.a22*y.a21 + x.a23*y.a31, x.a21*y.a12 + x.a22*y.a22 + x.a23*y.a32, x.a21*y.a13 + x.a22*y.a23 + x.a23*y.a33,
   x.a31*y.a11 + x.a32*y.a21 + x.a33*y.a31, x.a31*y.a12 + x.a32*y.a22 + x.a33*y.a32, x.a31*y.a13 + x.a32*y.a23 + x.a33*y.a33⟩

def det (x : Mat) : Rat :=
  x.a11*((x.a22*x.a33 - x.a23*x.a32)) + x.a12*(-(x.a21*x.a33 - x.a23*x.a31)) + x.a13*((x.a21*x.a32 - x.a22*x.a31))

def adj (x : Mat) : Mat :=
  ⟨(x.a22*x.a33 - x.a23*x.a32), -(x.a12*x.a33 - x.a13*x.a32), (x.a12*x.a23 - x.a13*x.a22),
   -(x.a21*x.a33 - x.a23*x.a31), (x.a11*x.a33 - x.a13*x.a31), -(x.a11*x.a23 - x.a13*x.a21),
   (x.a21*x.a32 - x.a22*x.a31), -(x.a11*x.a32 - x.a12*x.a31), (x.a11*x.a22 - x.a12*x.a21)⟩

def inv (x : Mat) := scale (det x)⁻¹ (adj x)

set_option maxHeartbeats 2000000

theorem detPlus (x : Mat) (h : tr x = neg x) :
    det (plus x) = 1 + x.a12*x.a12 + x.a13*x.a13 + x.a23*x.a23 := by
  simp only [tr, neg, Mat.mk.injEq] at h
  simp only [det, plus]
  grind

def laws : MatrixLaws Mat where
  mul := mul
  one := one
  two := two
  plus := plus
  minus := minus
  neg := neg
  tr := tr
  inv := inv
  det := det
  assoc := by
    intro x y z
    simp only [mul, Mat.mk.injEq]
    grind
  leftId := by
    intro x
    cases x
    simp only [mul, one, Mat.mk.injEq]
    grind
  rightId := by
    intro x
    cases x
    simp only [mul, one, Mat.mk.injEq]
    grind
  transpose := by
    intro x y
    simp only [mul, tr, Mat.mk.injEq]
    grind
  transposeId := rfl
  detMul := by
    intro x y
    simp only [det, mul]
    grind
  detTwo := by simp only [det, two]; grind
  leftInv := by
    intro x h
    have e : mul (inv x) x = scale ((det x)⁻¹ * det x) one := by
      simp only [mul, inv, scale, adj, det, one, Mat.mk.injEq]
      grind
    rw [e, Rat.inv_mul_cancel _ h]
    simp only [scale, one, Mat.mk.injEq]
    grind
  rightInv := by
    intro x h
    have e : mul x (inv x) = scale ((det x)⁻¹ * det x) one := by
      simp only [mul, inv, scale, adj, det, one, Mat.mk.injEq]
      grind
    rw [e, Rat.inv_mul_cancel _ h]
    simp only [scale, one, Mat.mk.injEq]
    grind
  commute := by
    intro x
    simp only [mul, plus, minus, Mat.mk.injEq]
    grind
  swap := by
    intro x y h
    simp only [mul, plus, minus, Mat.mk.injEq] at h ⊢
    grind
  double := by
    intro x y h
    simp only [mul, plus, minus, two, Mat.mk.injEq] at h ⊢
    grind
  gram := by
    intro x
    simp only [mul, tr, plus, minus, neg, Mat.mk.injEq]
    grind
  equalDet := by
    intro x h
    simp only [tr, neg, Mat.mk.injEq] at h
    simp only [det, plus, minus]
    grind
  regular := by
    intro x h
    rw [detPlus x h]
    have := squareNonneg x.a12
    have := squareNonneg x.a13
    have := squareNonneg x.a23
    grind

theorem rotationChart :
    Bijection laws.skew (fun u => laws.rotation u ∧ det (plus u) ≠ 0)
      laws.cayley laws.cayley ∧
    ∀ u, (¬ ∃ a, mul a (plus u) = minus u) ↔ det (plus u) = 0 :=
  laws.dichotomy

def halfTurn : Mat :=
  ⟨-1, 0, 0,
   0, -1, 0,
   0, 0, 1⟩

theorem excluded : laws.rotation halfTurn ∧ ¬ ∃ a, laws.graph halfTurn a := by
  refine ⟨?_, (laws.pole _).mpr (by change det (plus halfTurn) = 0; simp only [det, plus, halfTurn]; grind)⟩
  change mul (tr halfTurn) halfTurn = one ∧ det halfTurn = 1
  simp only [mul, tr, halfTurn, one, det, Mat.mk.injEq]
  grind

end Cancellation.M3
