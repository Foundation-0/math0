import Init

/-
Pure `Init` silicon conservation laws.
Cartan `D_4` / `E_8` mod-2 ramification, signed int32 accumulation,
and Gaussian / Hurwitz / Zorn norm-product preservation under RNS.
-/

namespace SiliconConservationLaws

/-- Drop the `j`-th entry. Column deletion for a Laplace minor. -/
def dropNth {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: dropNth n xs

def mapRows (f : List Int → List Int) : List (List Int) → List (List Int)
  | [] => []
  | r :: rs => f r :: mapRows f rs

def cofSign (j : Nat) : Int :=
  if j % 2 = 0 then 1 else -1

/-- Laplace expansion along one row. `fuelDet` is the determinant one size down.
A zero entry is skipped, so a sparse Cartan matrix walks only its nonzero cofactors. -/
def rowExpand (fuelDet : List (List Int) → Int) : List Int → Nat → List (List Int) → Int
  | [], _, _ => 0
  | a :: as, j, below =>
    if a = 0 then rowExpand fuelDet as (j + 1) below
    else cofSign j * a * fuelDet (mapRows (dropNth j) below) +
      rowExpand fuelDet as (j + 1) below

/-- Fuel is the matrix order. Fuel `0` is the empty determinant `1`, the minor of a 1×1 entry. -/
def detFuel : Nat → List (List Int) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | fuel + 1, row :: below => rowExpand (detFuel fuel) row 0 below

def len {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => len xs + 1

def det (A : List (List Int)) : Int :=
  detFuel (len A) A

/-- Bourbaki `D_4`: branch node in position 2. -/
def cD4 : List (List Int) := [
  [2, -1, 0, 0],
  [-1, 2, -1, -1],
  [0, -1, 2, 0],
  [0, -1, 0, 2]
]

/-- Bourbaki `E_8`: branch from node 5 to node 8. -/
def cE8 : List (List Int) := [
  [2, -1, 0, 0, 0, 0, 0, 0],
  [-1, 2, -1, 0, 0, 0, 0, 0],
  [0, -1, 2, -1, 0, 0, 0, 0],
  [0, 0, -1, 2, -1, 0, 0, 0],
  [0, 0, 0, -1, 2, -1, 0, -1],
  [0, 0, 0, 0, -1, 2, -1, 0],
  [0, 0, 0, 0, 0, -1, 2, 0],
  [0, 0, 0, 0, -1, 0, 0, 2]
]

/-- Integer inverse of `cE8`. Columns are the fundamental-weight coordinates. -/
def cE8Inv : List (List Int) := [
  [2, 3, 4, 5, 6, 4, 2, 3],
  [3, 6, 8, 10, 12, 8, 4, 6],
  [4, 8, 12, 15, 18, 12, 6, 9],
  [5, 10, 15, 20, 24, 16, 8, 12],
  [6, 12, 18, 24, 30, 20, 10, 15],
  [4, 8, 12, 16, 20, 14, 7, 10],
  [2, 4, 6, 8, 10, 7, 4, 5],
  [3, 6, 9, 12, 15, 10, 5, 8]
]

def eye8 : List (List Int) := [
  [1, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1]
]

def dotZip : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotZip as bs

def col : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: rs, j => r.getD j 0 :: col rs j

def mulRow8 (r : List Int) (B : List (List Int)) : List Int :=
  [dotZip r (col B 0), dotZip r (col B 1), dotZip r (col B 2), dotZip r (col B 3),
   dotZip r (col B 4), dotZip r (col B 5), dotZip r (col B 6), dotZip r (col B 7)]

def matMul8 : List (List Int) → List (List Int) → List (List Int)
  | [], _ => []
  | r :: rs, B => mulRow8 r B :: matMul8 rs B

theorem det_cD4 : det cD4 = 4 := by
  decide

theorem det_cE8 : det cE8 = 1 := by
  decide

theorem det_cD4_mod_two : det cD4 % 2 = 0 := by
  rw [det_cD4]
  decide

theorem det_cE8_mod_two : det cE8 % 2 = 1 := by
  rw [det_cE8]
  decide

theorem cE8_mul_inv : matMul8 cE8 cE8Inv = eye8 := by
  decide

theorem cE8_inv_mul : matMul8 cE8Inv cE8 = eye8 := by
  decide

structure I8 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int

def e8C (x : I8) : I8 where
  x0 := 2 * x.x0 - x.x1
  x1 := -x.x0 + 2 * x.x1 - x.x2
  x2 := -x.x1 + 2 * x.x2 - x.x3
  x3 := -x.x2 + 2 * x.x3 - x.x4
  x4 := -x.x3 + 2 * x.x4 - x.x5 - x.x7
  x5 := -x.x4 + 2 * x.x5 - x.x6
  x6 := -x.x5 + 2 * x.x6
  x7 := -x.x4 + 2 * x.x7

def e8B (y : I8) : I8 where
  x0 := 2 * y.x0 + 3 * y.x1 + 4 * y.x2 + 5 * y.x3 + 6 * y.x4 + 4 * y.x5 + 2 * y.x6 + 3 * y.x7
  x1 := 3 * y.x0 + 6 * y.x1 + 8 * y.x2 + 10 * y.x3 + 12 * y.x4 + 8 * y.x5 + 4 * y.x6 + 6 * y.x7
  x2 := 4 * y.x0 + 8 * y.x1 + 12 * y.x2 + 15 * y.x3 + 18 * y.x4 + 12 * y.x5 + 6 * y.x6 + 9 * y.x7
  x3 := 5 * y.x0 + 10 * y.x1 + 15 * y.x2 + 20 * y.x3 + 24 * y.x4 + 16 * y.x5 + 8 * y.x6 + 12 * y.x7
  x4 := 6 * y.x0 + 12 * y.x1 + 18 * y.x2 + 24 * y.x3 + 30 * y.x4 + 20 * y.x5 + 10 * y.x6 + 15 * y.x7
  x5 := 4 * y.x0 + 8 * y.x1 + 12 * y.x2 + 16 * y.x3 + 20 * y.x4 + 14 * y.x5 + 7 * y.x6 + 10 * y.x7
  x6 := 2 * y.x0 + 4 * y.x1 + 6 * y.x2 + 8 * y.x3 + 10 * y.x4 + 7 * y.x5 + 4 * y.x6 + 5 * y.x7
  x7 := 3 * y.x0 + 6 * y.x1 + 9 * y.x2 + 12 * y.x3 + 15 * y.x4 + 10 * y.x5 + 5 * y.x6 + 8 * y.x7

theorem e8_left_inverse (x : I8) : e8B (e8C x) = x := by
  cases x
  simp [e8B, e8C]
  omega

def e8Ker (x : I8) : Prop :=
  let y := e8C x
  y.x0 % 2 = 0 ∧ y.x1 % 2 = 0 ∧ y.x2 % 2 = 0 ∧ y.x3 % 2 = 0 ∧
    y.x4 % 2 = 0 ∧ y.x5 % 2 = 0 ∧ y.x6 % 2 = 0 ∧ y.x7 % 2 = 0

theorem mul_emod_two_of_right (a y : Int) (h : y % 2 = 0) : (a * y) % 2 = 0 := by
  rw [Int.mul_emod, h, Int.mul_zero, Int.zero_emod]

theorem add_emod_two_zero (a b : Int) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    (a + b) % 2 = 0 := by
  rw [Int.add_emod, ha, hb]
  decide

theorem lin8_emod_two
    (c0 c1 c2 c3 c4 c5 c6 c7 y0 y1 y2 y3 y4 y5 y6 y7 : Int)
    (h0 : y0 % 2 = 0) (h1 : y1 % 2 = 0) (h2 : y2 % 2 = 0) (h3 : y3 % 2 = 0)
    (h4 : y4 % 2 = 0) (h5 : y5 % 2 = 0) (h6 : y6 % 2 = 0) (h7 : y7 % 2 = 0) :
    (c0 * y0 + c1 * y1 + c2 * y2 + c3 * y3 + c4 * y4 + c5 * y5 + c6 * y6 + c7 * y7) % 2 = 0 := by
  apply add_emod_two_zero
  · apply add_emod_two_zero
    · apply add_emod_two_zero
      · apply add_emod_two_zero
        · apply add_emod_two_zero
          · apply add_emod_two_zero
            · apply add_emod_two_zero
              · exact mul_emod_two_of_right c0 y0 h0
              · exact mul_emod_two_of_right c1 y1 h1
            · exact mul_emod_two_of_right c2 y2 h2
          · exact mul_emod_two_of_right c3 y3 h3
        · exact mul_emod_two_of_right c4 y4 h4
      · exact mul_emod_two_of_right c5 y5 h5
    · exact mul_emod_two_of_right c6 y6 h6
  · exact mul_emod_two_of_right c7 y7 h7

/-- `E_8` mod 2 is invertible: the radical is trivial, so the form is
nondegenerate over `F_2` and Hensel-liftable. -/
theorem e8_radical_trivial (x : I8) (h : e8Ker x) :
    x.x0 % 2 = 0 ∧ x.x1 % 2 = 0 ∧ x.x2 % 2 = 0 ∧ x.x3 % 2 = 0 ∧
      x.x4 % 2 = 0 ∧ x.x5 % 2 = 0 ∧ x.x6 % 2 = 0 ∧ x.x7 % 2 = 0 := by
  have hinv : e8B (e8C x) = x := e8_left_inverse x
  have hy := h
  simp only [e8Ker] at hy
  have h0 : x.x0 % 2 = 0 := by
    have := lin8_emod_two 2 3 4 5 6 4 2 3
      (e8C x).x0 (e8C x).x1 (e8C x).x2 (e8C x).x3
      (e8C x).x4 (e8C x).x5 (e8C x).x6 (e8C x).x7
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2
    have hx : x.x0 = 2 * (e8C x).x0 + 3 * (e8C x).x1 + 4 * (e8C x).x2 + 5 * (e8C x).x3 +
        6 * (e8C x).x4 + 4 * (e8C x).x5 + 2 * (e8C x).x6 + 3 * (e8C x).x7 := by
      have := congrArg I8.x0 hinv
      simpa [e8B] using this.symm
    rw [hx]; exact this
  have h1 : x.x1 % 2 = 0 := by
    have := lin8_emod_two 3 6 8 10 12 8 4 6
      (e8C x).x0 (e8C x).x1 (e8C x).x2 (e8C x).x3
      (e8C x).x4 (e8C x).x5 (e8C x).x6 (e8C x).x7
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2
    have hx : x.x1 = 3 * (e8C x).x0 + 6 * (e8C x).x1 + 8 * (e8C x).x2 + 10 * (e8C x).x3 +
        12 * (e8C x).x4 + 8 * (e8C x).x5 + 4 * (e8C x).x6 + 6 * (e8C x).x7 := by
      have := congrArg I8.x1 hinv
      simpa [e8B] using this.symm
    rw [hx]; exact this
  have h2 : x.x2 % 2 = 0 := by
    have := lin8_emod_two 4 8 12 15 18 12 6 9
      (e8C x).x0 (e8C x).x1 (e8C x).x2 (e8C x).x3
      (e8C x).x4 (e8C x).x5 (e8C x).x6 (e8C x).x7
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2
    have hx : x.x2 = 4 * (e8C x).x0 + 8 * (e8C x).x1 + 12 * (e8C x).x2 + 15 * (e8C x).x3 +
        18 * (e8C x).x4 + 12 * (e8C x).x5 + 6 * (e8C x).x6 + 9 * (e8C x).x7 := by
      have := congrArg I8.x2 hinv
      simpa [e8B] using this.symm
    rw [hx]; exact this
  have h3 : x.x3 % 2 = 0 := by
    have := lin8_emod_two 5 10 15 20 24 16 8 12
      (e8C x).x0 (e8C x).x1 (e8C x).x2 (e8C x).x3
      (e8C x).x4 (e8C x).x5 (e8C x).x6 (e8C x).x7
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2
    have hx : x.x3 = 5 * (e8C x).x0 + 10 * (e8C x).x1 + 15 * (e8C x).x2 + 20 * (e8C x).x3 +
        24 * (e8C x).x4 + 16 * (e8C x).x5 + 8 * (e8C x).x6 + 12 * (e8C x).x7 := by
      have := congrArg I8.x3 hinv
      simpa [e8B] using this.symm
    rw [hx]; exact this
  have h4 : x.x4 % 2 = 0 := by
    have := lin8_emod_two 6 12 18 24 30 20 10 15
      (e8C x).x0 (e8C x).x1 (e8C x).x2 (e8C x).x3
      (e8C x).x4 (e8C x).x5 (e8C x).x6 (e8C x).x7
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2
    have hx : x.x4 = 6 * (e8C x).x0 + 12 * (e8C x).x1 + 18 * (e8C x).x2 + 24 * (e8C x).x3 +
        30 * (e8C x).x4 + 20 * (e8C x).x5 + 10 * (e8C x).x6 + 15 * (e8C x).x7 := by
      have := congrArg I8.x4 hinv
      simpa [e8B] using this.symm
    rw [hx]; exact this
  have h5 : x.x5 % 2 = 0 := by
    have := lin8_emod_two 4 8 12 16 20 14 7 10
      (e8C x).x0 (e8C x).x1 (e8C x).x2 (e8C x).x3
      (e8C x).x4 (e8C x).x5 (e8C x).x6 (e8C x).x7
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2
    have hx : x.x5 = 4 * (e8C x).x0 + 8 * (e8C x).x1 + 12 * (e8C x).x2 + 16 * (e8C x).x3 +
        20 * (e8C x).x4 + 14 * (e8C x).x5 + 7 * (e8C x).x6 + 10 * (e8C x).x7 := by
      have := congrArg I8.x5 hinv
      simpa [e8B] using this.symm
    rw [hx]; exact this
  have h6 : x.x6 % 2 = 0 := by
    have := lin8_emod_two 2 4 6 8 10 7 4 5
      (e8C x).x0 (e8C x).x1 (e8C x).x2 (e8C x).x3
      (e8C x).x4 (e8C x).x5 (e8C x).x6 (e8C x).x7
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2
    have hx : x.x6 = 2 * (e8C x).x0 + 4 * (e8C x).x1 + 6 * (e8C x).x2 + 8 * (e8C x).x3 +
        10 * (e8C x).x4 + 7 * (e8C x).x5 + 4 * (e8C x).x6 + 5 * (e8C x).x7 := by
      have := congrArg I8.x6 hinv
      simpa [e8B] using this.symm
    rw [hx]; exact this
  have h7 : x.x7 % 2 = 0 := by
    have := lin8_emod_two 3 6 9 12 15 10 5 8
      (e8C x).x0 (e8C x).x1 (e8C x).x2 (e8C x).x3
      (e8C x).x4 (e8C x).x5 (e8C x).x6 (e8C x).x7
      hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2.1 hy.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.2
    have hx : x.x7 = 3 * (e8C x).x0 + 6 * (e8C x).x1 + 9 * (e8C x).x2 + 12 * (e8C x).x3 +
        15 * (e8C x).x4 + 10 * (e8C x).x5 + 5 * (e8C x).x6 + 8 * (e8C x).x7 := by
      have := congrArg I8.x7 hinv
      simpa [e8B] using this.symm
    rw [hx]; exact this
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- Mod-2 radical of the `D_4` Cartan form. -/
def d4Ker (x0 x1 x2 x3 : Int) : Prop :=
  (2 * x0 - x1) % 2 = 0 ∧
    (-x0 + 2 * x1 - x2 - x3) % 2 = 0 ∧
    (-x1 + 2 * x2) % 2 = 0 ∧
    (-x1 + 2 * x3) % 2 = 0

theorem emod_two_two_mul (x : Int) : (2 * x) % 2 = 0 :=
  Int.emod_eq_zero_of_dvd ⟨x, rfl⟩

theorem emod_two_sub (a b : Int) : (a - b) % 2 = (a + b) % 2 := by
  rw [Int.sub_eq_add_neg, Int.add_emod, Int.neg_emod_two, ← Int.add_emod]

theorem d4_row_branch (x0 x1 x2 x3 : Int) :
    (-x0 + 2 * x1 - x2 - x3) % 2 = (x0 + x2 + x3) % 2 := by
  apply (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-x0 + x1 - x2 - x3, ?_⟩
  omega

theorem d4_row_arm (x1 x : Int) : (-x1 + 2 * x) % 2 = x1 % 2 := by
  apply (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-x1 + x, ?_⟩
  omega

theorem d4_row_stem (x0 x1 : Int) : (2 * x0 - x1) % 2 = x1 % 2 := by
  rw [emod_two_sub, Int.add_emod, emod_two_two_mul, Int.zero_add, Int.emod_emod]

theorem emod_two_sum_zero_iff (a b : Int) :
    (a + b) % 2 = 0 ↔ a % 2 = b % 2 := by
  constructor
  · intro h
    rcases Int.emod_two_eq a with ha | ha <;> rcases Int.emod_two_eq b with hb | hb
    · simp [ha, hb]
    · have : (a + b) % 2 = 1 := by
        rw [Int.add_emod, ha, hb]
        decide
      omega
    · have : (a + b) % 2 = 1 := by
        rw [Int.add_emod, ha, hb]
        decide
      omega
    · simp [ha, hb]
  · intro h
    rw [Int.add_emod, h]
    have : b % 2 + b % 2 = 2 * (b % 2) := by omega
    rw [this, emod_two_two_mul]

/-- Every `D_4` mod-2 radical vector is fixed by two free bits `x2, x3`. -/
theorem d4_radical_two_bits (x0 x1 x2 x3 : Int) :
    d4Ker x0 x1 x2 x3 ↔ x1 % 2 = 0 ∧ x0 % 2 = (x2 + x3) % 2 := by
  constructor
  · intro h
    rcases h with ⟨h0, h1, h2, h3⟩
    have hx1 : x1 % 2 = 0 := by
      rw [← d4_row_stem x0 x1]
      exact h0
    have hsum : (x0 + x2 + x3) % 2 = 0 := by
      rw [← d4_row_branch x0 x1 x2 x3]
      exact h1
    have hx0 : x0 % 2 = (x2 + x3) % 2 :=
      (emod_two_sum_zero_iff x0 (x2 + x3)).mp (by simpa [Int.add_assoc] using hsum)
    exact ⟨hx1, hx0⟩
  · intro h
    rcases h with ⟨hx1, hx0⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [d4_row_stem, hx1]
    · rw [d4_row_branch]
      have : (x0 + (x2 + x3)) % 2 = 0 := (emod_two_sum_zero_iff x0 (x2 + x3)).mpr hx0
      simpa [Int.add_assoc] using this
    · rw [d4_row_arm, hx1]
    · rw [d4_row_arm, hx1]

/-- The two-bit parametrization is realized by an explicit `F_2`-basis. -/
theorem d4_radical_basis_span (x0 x1 x2 x3 : Int) (h : d4Ker x0 x1 x2 x3) :
    x0 % 2 = (x2 * 1 + x3 * 1) % 2 ∧
      x1 % 2 = (x2 * 0 + x3 * 0) % 2 ∧
      x2 % 2 = (x2 * 1 + x3 * 0) % 2 ∧
      x3 % 2 = (x2 * 0 + x3 * 1) % 2 := by
  have hbit := (d4_radical_two_bits x0 x1 x2 x3).mp h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hbit.2
  · simpa using hbit.1
  · have : (x2 * 1 + x3 * 0) % 2 = x2 % 2 := by
      simp
    exact this.symm
  · have : (x2 * 0 + x3 * 1) % 2 = x3 % 2 := by
      simp
    exact this.symm

theorem d4_basis_vectors_in_kernel :
    d4Ker 1 0 1 0 ∧ d4Ker 1 0 0 1 ∧ d4Ker (1 + 1) 0 (1 + 0) (0 + 1) ∧ d4Ker 0 0 0 0 := by
  unfold d4Ker
  decide

theorem d4_basis_independent :
    (1 : Int) % 2 ≠ 0 ∧ ((1 : Int) + 0) % 2 ≠ 0 ∧ ((0 : Int) + 1) % 2 ≠ 0 ∧
      ((1 : Int) + 1) % 2 = 0 := by
  decide

def bitOf (mask i : Nat) : Int :=
  if mask / 2 ^ i % 2 = 1 then 1 else 0

def d4MaskInKer (mask : Nat) : Bool :=
  let x0 := bitOf mask 0
  let x1 := bitOf mask 1
  let x2 := bitOf mask 2
  let x3 := bitOf mask 3
  (2 * x0 - x1) % 2 == 0 && (-x0 + 2 * x1 - x2 - x3) % 2 == 0 &&
    (-x1 + 2 * x2) % 2 == 0 && (-x1 + 2 * x3) % 2 == 0

def countD4Ker : Nat → Nat
  | 0 => 0
  | n + 1 => countD4Ker n + if d4MaskInKer n then 1 else 0

theorem d4MaskInKer_iff (mask : Nat) :
    d4MaskInKer mask = true ↔
      d4Ker (bitOf mask 0) (bitOf mask 1) (bitOf mask 2) (bitOf mask 3) := by
  unfold d4MaskInKer d4Ker
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · intro h
    exact ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩

/-- Exactly four residue classes, so the radical has `F_2`-dimension 2. -/
theorem d4_mod2_kernel_card : countD4Ker 16 = 4 := by
  decide

theorem d4_kernel_card_is_two_pow : countD4Ker 16 = 2 ^ 2 := by
  rw [d4_mod2_kernel_card]

/-! ## Signed int32 accumulation -/

/-- Largest `K` with `w * ρ^2 * K < 2^31`. -/
def kMax (ρ w : Nat) : Nat :=
  (2 ^ 31 - 1) / (w * ρ * ρ)

def u32Max : Nat := 2 ^ 32 - 1

theorem kMax_def (ρ w : Nat) : kMax ρ w = (2 ^ 31 - 1) / (w * ρ * ρ) := rfl

/-- Exact repair of the unsigned `16,512` overshoot.
A width-4 dot of uint8 magnitudes (`0..255`), the Zorn coordinate shape,
stays inside signed int32 precisely through batch `K = 8256`. -/
theorem kMax_uint8_width4 : kMax 255 4 = 8256 := by
  decide

theorem kMax_uint8_width4_tight :
    4 * 255 * 255 * 8256 < 2 ^ 31 ∧ 2 ^ 31 ≤ 4 * 255 * 255 * 8257 := by
  decide

theorem u32_overshoot_16512 :
    (u32Max) / (4 * 255 * 255) = 16512 := by
  decide

theorem u32_16512_overflows_s32 :
    2 ^ 31 ≤ 4 * 255 * 255 * 16512 ∧ 4 * 255 * 255 * 16512 < 2 ^ 32 := by
  decide

theorem kMax_threshold (D K : Nat) (hD : 0 < D) :
    D * K < 2 ^ 31 ∧ 2 ^ 31 ≤ D * (K + 1) ↔ K = (2 ^ 31 - 1) / D := by
  let x := 2 ^ 31 - 1
  have hone : 1 ≤ 2 ^ 31 := by decide
  have hdiv : x / D = K ↔ K * D ≤ x ∧ x ≤ K * D + D - 1 := Nat.div_eq_iff hD
  have hsum : K * D + D = D * (K + 1) := by
    rw [Nat.mul_comm K D]
    exact (Nat.mul_succ D K).symm
  constructor
  · rintro ⟨hlt, hge⟩
    have hle0 : D * K ≤ x := Nat.le_sub_one_of_lt hlt
    have hle : K * D ≤ x := by simpa [Nat.mul_comm] using hle0
    have h1 : 1 ≤ D * (K + 1) := Nat.le_trans (by decide : 1 ≤ 2 ^ 31) hge
    have hc : x + 1 = 2 ^ 31 := Nat.sub_add_cancel hone
    have hstep : x + 1 ≤ D * (K + 1) := by simpa [← hc] using hge
    have hsub : x ≤ D * (K + 1) - 1 := (Nat.le_sub_iff_add_le h1).mpr hstep
    have hsub' : x ≤ K * D + D - 1 := by simpa [← hsum] using hsub
    exact (hdiv.mpr ⟨hle, hsub'⟩).symm
  · intro hK
    rcases hdiv.mp hK.symm with ⟨hle, hge⟩
    have hle' : D * K ≤ x := by simpa [Nat.mul_comm] using hle
    have hlt : D * K < 2 ^ 31 := Nat.lt_of_le_sub_one (by decide : 0 < 2 ^ 31) hle'
    have hpossum : 1 ≤ K * D + D := by
      rcases Nat.eq_zero_or_pos (K * D + D) with hz | hp
      · rw [hz] at hge
        have hxle : x ≤ 0 := hge
        exact absurd hxle (Nat.not_le_of_gt (by decide : x > 0))
      · exact Nat.succ_le_of_lt hp
    have h1 : 1 ≤ D * (K + 1) := by simpa [hsum] using hpossum
    have hge' : x ≤ D * (K + 1) - 1 := by simpa [hsum] using hge
    have hbound : x + 1 ≤ D * (K + 1) := (Nat.le_sub_iff_add_le h1).mp hge'
    have hc : x + 1 = 2 ^ 31 := Nat.sub_add_cancel hone
    exact ⟨hlt, by simpa [hc] using hbound⟩

theorem kMax_spec (ρ w : Nat) (hρ : 0 < ρ) (hw : 0 < w) :
    let D := w * ρ * ρ
    D * kMax ρ w < 2 ^ 31 ∧ 2 ^ 31 ≤ D * (kMax ρ w + 1) := by
  intro D
  have hD : 0 < D := by
    have hwr : 0 < w * ρ := Nat.mul_pos hw hρ
    have hD' : 0 < w * ρ * ρ := Nat.mul_pos hwr hρ
    simpa [D] using hD'
  have hK : kMax ρ w = (2 ^ 31 - 1) / D := by
    simp [kMax, D]
  exact (kMax_threshold D (kMax ρ w) hD).mpr hK

/-- Balanced signed lanes `|a|, |b| ≤ 127`. Width 8 is one octonion coordinate,
width 4 a quaternion or Zorn coordinate, width 2 a complex coordinate. -/
theorem kMax_balanced_127 :
    kMax 127 1 = 133144 ∧ kMax 127 2 = 66572 ∧ kMax 127 4 = 33286 ∧ kMax 127 8 = 16643 := by
  decide

/-- Channel-count conservation at radius 127: doubling the lane width
halves the safe batch length exactly. -/
theorem channel_conservation_127 :
    2 * kMax 127 2 = kMax 127 1 ∧
      4 * kMax 127 4 = kMax 127 1 ∧
      8 * kMax 127 8 = kMax 127 1 := by
  decide

theorem kMax_full_int8 :
    kMax 128 2 = 65535 ∧ kMax 128 4 = 32767 ∧ kMax 128 8 = 16383 := by
  decide

theorem k8256_safe_balanced_127_width8 : 8 * 127 * 127 * 8256 < 2 ^ 31 := by
  decide

theorem natAbs_le_of_bounds {a : Int} {n : Nat} (hl : -(n : Int) ≤ a) (hr : a ≤ n) :
    a.natAbs ≤ n := by
  rcases Int.natAbs_eq a with hp | hn
  · rw [hp] at hr
    exact Int.ofNat_le.mp hr
  · rw [hn] at hl
    have : (a.natAbs : Int) ≤ n := by omega
    exact Int.ofNat_le.mp this

theorem prod_bound_127 (a b : Int) (ha0 : -127 ≤ a) (ha1 : a ≤ 127)
    (hb0 : -127 ≤ b) (hb1 : b ≤ 127) :
    -16129 ≤ a * b ∧ a * b ≤ 16129 := by
  have ha : a.natAbs ≤ 127 := natAbs_le_of_bounds ha0 ha1
  have hb : b.natAbs ≤ 127 := natAbs_le_of_bounds hb0 hb1
  have hub : a * b ≤ ((127 * 127 : Nat) : Int) := Int.mul_le_mul_of_natAbs_le ha hb
  have hna : (-a).natAbs ≤ 127 := by simpa using ha
  have hlb : (-a) * b ≤ ((127 * 127 : Nat) : Int) := Int.mul_le_mul_of_natAbs_le hna hb
  have hnum : ((127 * 127 : Nat) : Int) = 16129 := by decide
  constructor
  · have : -(a * b) ≤ 16129 := by
      simpa [hnum, Int.neg_mul] using hlb
    omega
  · simpa [hnum] using hub

theorem prod_bound_int8 (a b : Int) (ha0 : -128 ≤ a) (ha1 : a ≤ 127)
    (hb0 : -128 ≤ b) (hb1 : b ≤ 127) :
    -16384 ≤ a * b ∧ a * b ≤ 16384 := by
  have ha1' : a ≤ 128 := by omega
  have hb1' : b ≤ 128 := by omega
  have ha : a.natAbs ≤ 128 := natAbs_le_of_bounds ha0 ha1'
  have hb : b.natAbs ≤ 128 := natAbs_le_of_bounds hb0 hb1'
  have hub : a * b ≤ ((128 * 128 : Nat) : Int) := Int.mul_le_mul_of_natAbs_le ha hb
  have hna : (-a).natAbs ≤ 128 := by simpa using ha
  have hlb : (-a) * b ≤ ((128 * 128 : Nat) : Int) := Int.mul_le_mul_of_natAbs_le hna hb
  have hnum : ((128 * 128 : Nat) : Int) = 16384 := by decide
  constructor
  · have : -(a * b) ≤ 16384 := by
      simpa [hnum, Int.neg_mul] using hlb
    omega
  · simpa [hnum] using hub

theorem int8_pos_corner : (-128 : Int) * (-128) = 16384 := by
  decide

theorem int8_neg_corner : (-128 : Int) * 127 = -16256 := by
  decide

theorem octonion_lane_fits_s32 (t0 t1 t2 t3 t4 t5 t6 t7 : Int)
    (h0 : -16384 ≤ t0 ∧ t0 ≤ 16384) (h1 : -16384 ≤ t1 ∧ t1 ≤ 16384)
    (h2 : -16384 ≤ t2 ∧ t2 ≤ 16384) (h3 : -16384 ≤ t3 ∧ t3 ≤ 16384)
    (h4 : -16384 ≤ t4 ∧ t4 ≤ 16384) (h5 : -16384 ≤ t5 ∧ t5 ≤ 16384)
    (h6 : -16384 ≤ t6 ∧ t6 ≤ 16384) (h7 : -16384 ≤ t7 ∧ t7 ≤ 16384) :
    -131072 ≤ t0 + t1 + t2 + t3 + t4 + t5 + t6 + t7 ∧
      t0 + t1 + t2 + t3 + t4 + t5 + t6 + t7 ≤ 131072 := by
  omega

theorem full_int8_width8_threshold :
    8 * 16384 * 16383 ≤ 2 ^ 31 - 1 ∧ 2 ^ 31 ≤ 8 * 16384 * 16384 := by
  decide

/-! ## Mixed-radix CRT, modulus `2^8 * ∏ p_i` -/

def natProd : List Nat → Nat
  | [] => 1
  | p :: ps => p * natProd ps

theorem gcd_two_of_odd (n : Nat) (h : n % 2 = 1) : Nat.gcd 2 n = 1 := by
  rw [Nat.gcd_rec, h]
  decide

theorem gcd_256_of_odd (n : Nat) (h : n % 2 = 1) : Nat.gcd 256 n = 1 := by
  have h2 : Nat.gcd 2 n = 1 := gcd_two_of_odd n h
  have hpow : Nat.gcd (2 ^ 8) n = 1 := Nat.gcd_pow_left_of_gcd_eq_one h2
  simpa using hpow

theorem gcd_256_mul (a b : Nat) (ha : Nat.gcd 256 a = 1) (hb : Nat.gcd 256 b = 1) :
    Nat.gcd 256 (a * b) = 1 := by
  have h := Nat.gcd_mul_right_right_of_gcd_eq_one (k := b) ha
  simpa [hb] using h

theorem gcd_256_prod (ps : List Nat) (h : ∀ p, p ∈ ps → p % 2 = 1) :
    Nat.gcd 256 (natProd ps) = 1 := by
  induction ps with
  | nil =>
    simp [natProd]
  | cons p ps ih =>
    have hp : p % 2 = 1 := h p (List.mem_cons_self)
    have hps : ∀ q, q ∈ ps → q % 2 = 1 := fun q hq => h q (List.mem_cons_of_mem p hq)
    simpa [natProd] using gcd_256_mul p (natProd ps) (gcd_256_of_odd p hp) (ih hps)

theorem bezout_of_coprime (a b : Nat) (h : Nat.gcd a b = 1) :
    (a : Int) * (Nat.extendedGcd a b).coeffA + (b : Int) * (Nat.extendedGcd a b).coeffB = 1 := by
  simpa [h] using (Nat.extendedGcd_bezout a b).symm

def crt (m n : Nat) (a b : Int) : Int :=
  let eg := Nat.extendedGcd m n
  a * (n : Int) * eg.coeffB + b * (m : Int) * eg.coeffA

theorem crt_sub_left (m n : Nat) (a b : Int) (h : Nat.gcd m n = 1) :
    crt m n a b - a =
      (m : Int) * (b * (Nat.extendedGcd m n).coeffA - a * (Nat.extendedGcd m n).coeffA) := by
  have hb := bezout_of_coprime m n h
  simp only [crt]
  generalize heg : Nat.extendedGcd m n = eg
  simp only [heg] at hb
  grind

theorem crt_sub_right (m n : Nat) (a b : Int) (h : Nat.gcd m n = 1) :
    crt m n a b - b =
      (n : Int) * ((Nat.extendedGcd m n).coeffB * (a - b)) := by
  have hb := bezout_of_coprime m n h
  simp only [crt]
  generalize heg : Nat.extendedGcd m n = eg
  simp only [heg] at hb
  grind

theorem crt_emod_left (m n : Nat) (a b : Int) (h : Nat.gcd m n = 1) :
    crt m n a b % (m : Int) = a % (m : Int) := by
  have hdvd : (m : Int) ∣ crt m n a b - a := ⟨_, crt_sub_left m n a b h⟩
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hdvd)

theorem crt_emod_right (m n : Nat) (a b : Int) (h : Nat.gcd m n = 1) :
    crt m n a b % (n : Int) = b % (n : Int) := by
  have hdvd : (n : Int) ∣ crt m n a b - b := ⟨_, crt_sub_right m n a b h⟩
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hdvd)

theorem int_dvd_natAbs {m : Nat} {d : Int} (h : (m : Int) ∣ d) : m ∣ d.natAbs := by
  rcases h with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  rw [hk, Int.natAbs_mul, Int.natAbs_natCast]

theorem coprime_mul_int_dvd (m n : Nat) (d : Int) (h : Nat.Coprime m n)
    (hm : (m : Int) ∣ d) (hn : (n : Int) ∣ d) : ((m * n : Nat) : Int) ∣ d := by
  have hm' : m ∣ d.natAbs := int_dvd_natAbs hm
  have hn' : n ∣ d.natAbs := int_dvd_natAbs hn
  have hmul : m * n ∣ d.natAbs := Nat.Coprime.mul_dvd_of_dvd_of_dvd h hm' hn'
  rcases hmul with ⟨k, hk⟩
  have hk' : (d.natAbs : Int) = ((m * n : Nat) : Int) * (k : Int) := by
    exact_mod_cast hk
  have hd : ((m * n : Nat) : Int) ∣ (d.natAbs : Int) := ⟨(k : Int), hk'⟩
  exact (Int.dvd_natAbs).mp hd

theorem crt_unique (m n : Nat) (x y : Int) (h : Nat.Coprime m n)
    (hx : x % (m : Int) = y % (m : Int)) (hy : x % (n : Int) = y % (n : Int)) :
    x % ((m * n : Nat) : Int) = y % ((m * n : Nat) : Int) := by
  have hm : (m : Int) ∣ x - y :=
    Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hx)
  have hn : (n : Int) ∣ x - y :=
    Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hy)
  have hmn : ((m * n : Nat) : Int) ∣ x - y := coprime_mul_int_dvd m n (x - y) h hm hn
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hmn)

/-- Odd prime-power channels are coprime to the `2^8` lane, so a residue pair
reconstructs a unique class modulo `256 * ∏ p_i`. -/
theorem mixed_radix_crt (ps : List Nat) (h : ∀ p, p ∈ ps → p % 2 = 1) (a b : Int) :
    let M := natProd ps
    Nat.gcd 256 M = 1 ∧
      crt 256 M a b % (256 : Int) = a % 256 ∧
      crt 256 M a b % (M : Int) = b % (M : Int) ∧
      ∀ x y : Int,
        x % (256 : Int) = y % 256 → x % (M : Int) = y % (M : Int) →
          x % ((256 * M : Nat) : Int) = y % ((256 * M : Nat) : Int) := by
  intro M
  have hgcd : Nat.gcd 256 M = 1 := gcd_256_prod ps h
  refine ⟨hgcd, crt_emod_left 256 M a b hgcd, crt_emod_right 256 M a b hgcd, ?_⟩
  intro x y hx hy
  exact crt_unique 256 M x y hgcd hx hy

/-! ## Gaussian, Hurwitz, Zorn norms -/

structure Gauss where
  re : Int
  im : Int

def Gauss.mul (x y : Gauss) : Gauss where
  re := x.re * y.re - x.im * y.im
  im := x.re * y.im + x.im * y.re

def Gauss.norm (x : Gauss) : Int :=
  x.re * x.re + x.im * x.im

def Gauss.reduce (m : Int) (x : Gauss) : Gauss where
  re := x.re % m
  im := x.im % m

theorem gauss_norm_mul (x y : Gauss) : (x.mul y).norm = x.norm * y.norm := by
  cases x
  cases y
  simp only [Gauss.mul, Gauss.norm]
  grind

structure Quat where
  a : Int
  b : Int
  c : Int
  d : Int

def Quat.mul (p q : Quat) : Quat where
  a := p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d
  b := p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c
  c := p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b
  d := p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a

def Quat.normSq (p : Quat) : Int :=
  p.a * p.a + p.b * p.b + p.c * p.c + p.d * p.d

/-- Doubled Hurwitz coordinates: all even, or all odd. -/
def Quat.hurwitz (p : Quat) : Prop :=
  p.a % 2 = p.b % 2 ∧ p.b % 2 = p.c % 2 ∧ p.c % 2 = p.d % 2

def Quat.halve (p : Quat) : Quat where
  a := p.a / 2
  b := p.b / 2
  c := p.c / 2
  d := p.d / 2

def Quat.hurwitzNorm (p : Quat) : Int :=
  p.normSq / 4

def Quat.reduce (m : Int) (p : Quat) : Quat where
  a := p.a % m
  b := p.b % m
  c := p.c % m
  d := p.d % m

theorem quat_norm_mul (p q : Quat) : (p.mul q).normSq = p.normSq * q.normSq := by
  cases p
  cases q
  simp only [Quat.mul, Quat.normSq]
  grind

theorem mul_emod_two_of_left (a b : Int) (h : a % 2 = 0) : (a * b) % 2 = 0 := by
  rw [Int.mul_emod, h, Int.zero_mul, Int.zero_emod]

theorem mul_emod_two_odd (a b : Int) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a * b) % 2 = 1 := by
  rw [Int.mul_emod, ha, hb]
  decide

theorem signed_sum_emod_two (p q r s : Int) :
    (p - q - r - s) % 2 = (p + q + r + s) % 2 := by
  have dec (a : Int) : a = a % 2 + 2 * (a / 2) := by
    simpa [Int.mul_comm] using (Int.emod_add_ediv_mul a 2).symm
  have add2 (s k : Int) : (s + 2 * k) % 2 = s % 2 := by
    rw [Int.add_emod, Int.mul_emod, show (2 : Int) % 2 = 0 from by decide,
      Int.zero_mul, Int.zero_emod, Int.add_zero, Int.emod_emod]
  have hL : p - q - r - s = p + (-q) + (-r) + (-s) := by omega
  have hsum :
      p + (-q) + (-r) + (-s) =
        p % 2 + (-q) % 2 + (-r) % 2 + (-s) % 2 +
          2 * (p / 2 + (-q) / 2 + (-r) / 2 + (-s) / 2) := by
    rw [dec p, dec (-q), dec (-r), dec (-s)]
    omega
  have hR :
      p + q + r + s =
        p % 2 + q % 2 + r % 2 + s % 2 + 2 * (p / 2 + q / 2 + r / 2 + s / 2) := by
    rw [dec p, dec q, dec r, dec s]
    omega
  rw [hL, hsum, add2, hR, add2, Int.neg_emod_two, Int.neg_emod_two, Int.neg_emod_two]

theorem plus_signed_emod_two (p q r s : Int) :
    (p + q + r - s) % 2 = (p + q + r + s) % 2 := by
  have dec (a : Int) : a = a % 2 + 2 * (a / 2) := by
    simpa [Int.mul_comm] using (Int.emod_add_ediv_mul a 2).symm
  have add2 (s k : Int) : (s + 2 * k) % 2 = s % 2 := by
    rw [Int.add_emod, Int.mul_emod, show (2 : Int) % 2 = 0 from by decide,
      Int.zero_mul, Int.zero_emod, Int.add_zero, Int.emod_emod]
  have hL : p + q + r - s = p + q + r + (-s) := by omega
  have hsum :
      p + q + r + (-s) =
        p % 2 + q % 2 + r % 2 + (-s) % 2 +
          2 * (p / 2 + q / 2 + r / 2 + (-s) / 2) := by
    rw [dec p, dec q, dec r, dec (-s)]
    omega
  have hR :
      p + q + r + s =
        p % 2 + q % 2 + r % 2 + s % 2 + 2 * (p / 2 + q / 2 + r / 2 + s / 2) := by
    rw [dec p, dec q, dec r, dec s]
    omega
  rw [hL, hsum, add2, hR, add2, Int.neg_emod_two]


theorem decompose2 (a : Int) : a = a % 2 + 2 * (a / 2) := by
  simpa [Int.mul_comm] using (Int.emod_add_ediv_mul a 2).symm

theorem add_two_mul_mod2 (s k : Int) : (s + 2 * k) % 2 = s % 2 := by
  rw [Int.add_emod, Int.mul_emod, show (2 : Int) % 2 = 0 from by decide,
    Int.zero_mul, Int.zero_emod, Int.add_zero, Int.emod_emod]

theorem sum4_mod2_bits (a b c d : Int) :
    (a + b + c + d) % 2 = (a % 2 + b % 2 + c % 2 + d % 2) % 2 := by
  have hsum :
      a + b + c + d =
        a % 2 + b % 2 + c % 2 + d % 2 + 2 * (a / 2 + b / 2 + c / 2 + d / 2) := by
    rw [decompose2 a, decompose2 b, decompose2 c, decompose2 d]
    omega
  rw [hsum, add_two_mul_mod2]

theorem four_copies_even (t : Int) : (t + t + t + t) % 2 = 0 := by
  have : t + t + t + t = 2 * (t + t) := by omega
  rw [this, Int.mul_emod, show (2 : Int) % 2 = 0 from by decide, Int.zero_mul, Int.zero_emod]

theorem sub_add_add_mod2 (a b c d : Int) :
    (a - b + c + d) % 2 = (a + b + c + d) % 2 := by
  have hL : a - b + c + d = a + -b + c + d := by omega
  rw [hL, sum4_mod2_bits a (-b) c d, sum4_mod2_bits a b c d, Int.neg_emod_two b]

theorem add_sub_add_mod2 (a b c d : Int) :
    (a + b - c + d) % 2 = (a + b + c + d) % 2 := by
  have hL : a + b - c + d = a + b + -c + d := by omega
  rw [hL, sum4_mod2_bits a b (-c) d, sum4_mod2_bits a b c d, Int.neg_emod_two c]

/-- A Hurwitz product, in doubled coordinates, is componentwise even. -/
theorem hurwitz_product_even (p q : Quat) (hp : p.hurwitz) (hq : q.hurwitz) :
    let r := p.mul q
    r.a % 2 = 0 ∧ r.b % 2 = 0 ∧ r.c % 2 = 0 ∧ r.d % 2 = 0 := by
  intro r
  have pb : p.b % 2 = p.a % 2 := hp.1.symm
  have pc : p.c % 2 = p.a % 2 := by
    have t := hp.2.1.symm
    rwa [pb] at t
  have pd : p.d % 2 = p.a % 2 := by
    have t := hp.2.2.symm
    rwa [pc] at t
  have qb : q.b % 2 = q.a % 2 := hq.1.symm
  have qc : q.c % 2 = q.a % 2 := by
    have t := hq.2.1.symm
    rwa [qb] at t
  have qd : q.d % 2 = q.a % 2 := by
    have t := hq.2.2.symm
    rwa [qc] at t
  let t := p.a * q.a
  have bit (u v : Int) (hu : u % 2 = p.a % 2) (hv : v % 2 = q.a % 2) :
      (u * v) % 2 = t % 2 := by
    rw [Int.mul_emod, hu, hv, ← Int.mul_emod]
  have sum0 (a b c d : Int) (ha : a % 2 = t % 2) (hb : b % 2 = t % 2)
      (hc : c % 2 = t % 2) (hd : d % 2 = t % 2) : (a + b + c + d) % 2 = 0 := by
    rw [sum4_mod2_bits, ha, hb, hc, hd, ← sum4_mod2_bits, four_copies_even]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show r.a = p.a * q.a - p.b * q.b - p.c * q.c - p.d * q.d from rfl, signed_sum_emod_two]
    exact sum0 (p.a * q.a) (p.b * q.b) (p.c * q.c) (p.d * q.d)
      (bit p.a q.a rfl rfl) (bit p.b q.b pb qb) (bit p.c q.c pc qc) (bit p.d q.d pd qd)
  · rw [show r.b = p.a * q.b + p.b * q.a + p.c * q.d - p.d * q.c from rfl, plus_signed_emod_two]
    exact sum0 (p.a * q.b) (p.b * q.a) (p.c * q.d) (p.d * q.c)
      (bit p.a q.b rfl qb) (bit p.b q.a pb rfl) (bit p.c q.d pc qd) (bit p.d q.c pd qc)
  · rw [show r.c = p.a * q.c - p.b * q.d + p.c * q.a + p.d * q.b from rfl, sub_add_add_mod2]
    exact sum0 (p.a * q.c) (p.b * q.d) (p.c * q.a) (p.d * q.b)
      (bit p.a q.c rfl qc) (bit p.b q.d pb qd) (bit p.c q.a pc rfl) (bit p.d q.b pd qb)
  · rw [show r.d = p.a * q.d + p.b * q.c - p.c * q.b + p.d * q.a from rfl, add_sub_add_mod2]
    exact sum0 (p.a * q.d) (p.b * q.c) (p.c * q.b) (p.d * q.a)
      (bit p.a q.d rfl qd) (bit p.b q.c pb qc) (bit p.c q.b pc qb) (bit p.d q.a pd rfl)

theorem hurwitz_mul_closed (p q : Quat) (hp : p.hurwitz) (hq : q.hurwitz) :
    (p.mul q).hurwitz := by
  have h := hurwitz_product_even p q hp hq
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1, h.2.1]
  · rw [h.2.1, h.2.2.1]
  · rw [h.2.2.1, h.2.2.2]

theorem sq_four (a : Int) (h : a % 2 = 0) :
    a * a = 4 * ((a / 2) * (a / 2)) := by
  have ha : a = 2 * (a / 2) := (Int.mul_ediv_cancel_of_dvd (Int.dvd_of_emod_eq_zero h)).symm
  rw [ha]
  grind

theorem odd_sq_mod4 (a : Int) (h : a % 2 = 1) :
    a * a = 4 * ((a / 2) * (a / 2) + a / 2) + 1 := by
  have ha : a = 1 + 2 * (a / 2) := by
    have hsplit := (Int.emod_add_ediv_mul a 2).symm
    rw [h] at hsplit
    simpa [Int.mul_comm] using hsplit
  rw [ha]
  grind

theorem dvd4_of_hurwitz (p : Quat) (h : p.hurwitz) : (4 : Int) ∣ p.normSq := by
  rcases Int.emod_two_eq p.a with he | ho
  · have ha : p.a % 2 = 0 := he
    have hb : p.b % 2 = 0 := by
      have t := h.1.symm
      rwa [ha] at t
    have hc : p.c % 2 = 0 := by
      have t := h.2.1.symm
      rwa [hb] at t
    have hd : p.d % 2 = 0 := by
      have t := h.2.2.symm
      rwa [hc] at t
    refine ⟨(p.a / 2) * (p.a / 2) + (p.b / 2) * (p.b / 2) +
        (p.c / 2) * (p.c / 2) + (p.d / 2) * (p.d / 2), ?_⟩
    simp only [Quat.normSq]
    rw [sq_four p.a ha, sq_four p.b hb, sq_four p.c hc, sq_four p.d hd]
    grind
  · have ha : p.a % 2 = 1 := ho
    have hb : p.b % 2 = 1 := by
      have t := h.1.symm
      rwa [ha] at t
    have hc : p.c % 2 = 1 := by
      have t := h.2.1.symm
      rwa [hb] at t
    have hd : p.d % 2 = 1 := by
      have t := h.2.2.symm
      rwa [hc] at t
    refine ⟨(p.a / 2) * (p.a / 2) + p.a / 2 + ((p.b / 2) * (p.b / 2) + p.b / 2) +
        ((p.c / 2) * (p.c / 2) + p.c / 2) + ((p.d / 2) * (p.d / 2) + p.d / 2) + 1, ?_⟩
    simp only [Quat.normSq]
    rw [odd_sq_mod4 p.a ha, odd_sq_mod4 p.b hb, odd_sq_mod4 p.c hc, odd_sq_mod4 p.d hd]
    grind

theorem hurwitz_norm_sq_eq (p : Quat) (h : p.hurwitz) :
    p.normSq = 4 * p.hurwitzNorm := by
  simpa [Quat.hurwitzNorm] using (Int.mul_ediv_cancel_of_dvd (dvd4_of_hurwitz p h)).symm

theorem normSq_halve (p : Quat) (ha : p.a % 2 = 0) (hb : p.b % 2 = 0)
    (hc : p.c % 2 = 0) (hd : p.d % 2 = 0) :
    (p.halve).normSq = p.normSq / 4 := by
  have hsum : p.normSq = 4 * (p.halve).normSq := by
    simp only [Quat.normSq, Quat.halve]
    rw [sq_four p.a ha, sq_four p.b hb, sq_four p.c hc, sq_four p.d hd]
    grind
  have hcancel : (4 * (p.halve).normSq) / 4 = (p.halve).normSq :=
    Int.mul_ediv_cancel_left _ (by decide : (4 : Int) ≠ 0)
  rw [← hsum] at hcancel
  exact hcancel.symm

/-- Doubled Hurwitz coordinates `p, q` multiply to `p.mul q`.
The product of the Hurwitz integers `p / 2` and `q / 2` has doubled coordinates
`halve (p.mul q)`, and the norm `Q / 4` multiplies. -/
theorem hurwitzNorm_multiplicative (p q : Quat) (hp : p.hurwitz) (hq : q.hurwitz) :
    (Quat.halve (p.mul q)).hurwitzNorm = p.hurwitzNorm * q.hurwitzNorm := by
  have he := hurwitz_product_even p q hp hq
  have hr : (p.mul q).normSq = p.normSq * q.normSq := quat_norm_mul p q
  have hhalf := normSq_halve (p.mul q) he.1 he.2.1 he.2.2.1 he.2.2.2
  have hp4 := hurwitz_norm_sq_eq p hp
  have hq4 := hurwitz_norm_sq_eq q hq
  have h16 : (p.mul q).normSq = 16 * (p.hurwitzNorm * q.hurwitzNorm) := by
    rw [hr, hp4, hq4]
    grind
  have h4 : (p.mul q).normSq / 4 = 4 * (p.hurwitzNorm * q.hurwitzNorm) := by
    have : (p.mul q).normSq = 4 * (4 * (p.hurwitzNorm * q.hurwitzNorm)) := by
      rw [h16]
      grind
    rw [this]
    exact Int.mul_ediv_cancel_left _ (by decide : (4 : Int) ≠ 0)
  rw [Quat.hurwitzNorm, hhalf, h4]
  exact Int.mul_ediv_cancel_left _ (by decide : (4 : Int) ≠ 0)

/-! ## Zorn split-octonion -/

structure V3 where
  x : Int
  y : Int
  z : Int

def V3.add (u v : V3) : V3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩

def V3.sub (u v : V3) : V3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def V3.smul (a : Int) (u : V3) : V3 := ⟨a * u.x, a * u.y, a * u.z⟩

def V3.dot (u v : V3) : Int := u.x * v.x + u.y * v.y + u.z * v.z

def V3.cross (u v : V3) : V3 where
  x := u.y * v.z - u.z * v.y
  y := u.z * v.x - u.x * v.z
  z := u.x * v.y - u.y * v.x

def V3.reduce (m : Int) (u : V3) : V3 := ⟨u.x % m, u.y % m, u.z % m⟩

structure Zorn where
  a : Int
  b : Int
  u : V3
  v : V3

/-- Split-octonion product with `N = a*b - u·v` multiplicative.
`U = a w + d u + v × x` and `V = c v + b x - u × w`. -/
def Zorn.mul (p q : Zorn) : Zorn where
  a := p.a * q.a + V3.dot p.u q.v
  b := p.b * q.b + V3.dot p.v q.u
  u := (V3.smul p.a q.u).add ((V3.smul q.b p.u).add (V3.cross p.v q.v))
  v := (V3.smul q.a p.v).add ((V3.smul p.b q.v).sub (V3.cross p.u q.u))

def Zorn.norm (p : Zorn) : Int := p.a * p.b - V3.dot p.u p.v

def Zorn.reduce (m : Int) (p : Zorn) : Zorn where
  a := p.a % m
  b := p.b % m
  u := p.u.reduce m
  v := p.v.reduce m

theorem zorn_norm_mul (p q : Zorn) : (p.mul q).norm = p.norm * q.norm := by
  rcases p with ⟨a, b, ⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩⟩
  rcases q with ⟨c, d, ⟨w1, w2, w3⟩, ⟨x1, x2, x3⟩⟩
  simp only [Zorn.mul, Zorn.norm, V3.dot, V3.cross, V3.add, V3.sub, V3.smul]
  grind

/-! ## RNS reduction, modulus `m > 0` -/

theorem coord_mod_range (m a : Int) (hm : 0 < m) : 0 ≤ a % m ∧ a % m < m :=
  ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a hm⟩

theorem mul_mod_reduce (m a b : Int) : (a % m) * (b % m) % m = (a * b) % m := by
  rw [← Int.mul_emod]

theorem add2_mod (m a b : Int) : (a + b) % m = (a % m + b % m) % m :=
  Int.add_emod a b m

theorem add3_mod (m a b c : Int) :
    (a + b + c) % m = (a % m + b % m + c % m) % m := by
  have h1 : (a + b) % m = (a % m + b % m) % m := Int.add_emod a b m
  have h2 : (a + b + c) % m = ((a + b) % m + c % m) % m := Int.add_emod (a + b) c m
  rw [h2, h1, Int.emod_add_emod]

theorem add4_mod (m a b c d : Int) :
    (a + b + c + d) % m = (a % m + b % m + c % m + d % m) % m := by
  have h3 := add3_mod m a b c
  rw [Int.add_emod (a + b + c) d m, h3, Int.emod_add_emod]

theorem sub_mod_reduce (m a b : Int) : (a % m - b % m) % m = (a - b) % m := by
  rw [Int.emod_sub_emod, Int.sub_emod_emod]

theorem gauss_norm_reduce (m : Int) (x : Gauss) :
    (x.reduce m).norm % m = x.norm % m := by
  simp only [Gauss.reduce, Gauss.norm]
  have hr := mul_mod_reduce m x.re x.re
  have hi := mul_mod_reduce m x.im x.im
  rw [add2_mod, hr, hi, ← add2_mod]

theorem quat_norm_reduce (m : Int) (p : Quat) :
    (p.reduce m).normSq % m = p.normSq % m := by
  simp only [Quat.reduce, Quat.normSq]
  have ha := mul_mod_reduce m p.a p.a
  have hb := mul_mod_reduce m p.b p.b
  have hc := mul_mod_reduce m p.c p.c
  have hd := mul_mod_reduce m p.d p.d
  rw [add4_mod, ha, hb, hc, hd, ← add4_mod]

theorem v3_dot_reduce (m : Int) (u v : V3) :
    (V3.dot (u.reduce m) (v.reduce m)) % m = V3.dot u v % m := by
  simp only [V3.reduce, V3.dot]
  have hx := mul_mod_reduce m u.x v.x
  have hy := mul_mod_reduce m u.y v.y
  have hz := mul_mod_reduce m u.z v.z
  rw [add3_mod, hx, hy, hz, ← add3_mod]

theorem zorn_norm_reduce (m : Int) (p : Zorn) :
    (p.reduce m).norm % m = p.norm % m := by
  have hdot := v3_dot_reduce m p.u p.v
  have hmul := mul_mod_reduce m p.a p.b
  simp only [Zorn.reduce, Zorn.norm]
  calc
    ((p.a % m) * (p.b % m) - V3.dot (p.u.reduce m) (p.v.reduce m)) % m
        = (((p.a % m) * (p.b % m)) % m - (V3.dot (p.u.reduce m) (p.v.reduce m)) % m) % m :=
          (sub_mod_reduce m ((p.a % m) * (p.b % m)) (V3.dot (p.u.reduce m) (p.v.reduce m))).symm
    _ = ((p.a * p.b) % m - (V3.dot p.u p.v) % m) % m := by rw [hmul, hdot]
    _ = (p.a * p.b - V3.dot p.u p.v) % m :=
          sub_mod_reduce m (p.a * p.b) (V3.dot p.u p.v)

theorem gauss_rns (m : Int) (hm : 0 < m) (x y : Gauss) :
    0 ≤ (x.reduce m).re ∧ (x.reduce m).re < m ∧
      0 ≤ (x.reduce m).im ∧ (x.reduce m).im < m ∧
      ((x.mul y).reduce m).norm % m = ((x.reduce m).norm * (y.reduce m).norm) % m := by
  have hre := coord_mod_range m x.re hm
  have him := coord_mod_range m x.im hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Gauss.reduce] using hre.1
  · simpa [Gauss.reduce] using hre.2
  · simpa [Gauss.reduce] using him.1
  · simpa [Gauss.reduce] using him.2
  · rw [gauss_norm_reduce, gauss_norm_mul, Int.mul_emod,
      ← gauss_norm_reduce m x, ← gauss_norm_reduce m y, ← Int.mul_emod]

theorem quat_rns (m : Int) (hm : 0 < m) (p q : Quat) :
    0 ≤ (p.reduce m).a ∧ (p.reduce m).a < m ∧
      0 ≤ (p.reduce m).b ∧ (p.reduce m).b < m ∧
      0 ≤ (p.reduce m).c ∧ (p.reduce m).c < m ∧
      0 ≤ (p.reduce m).d ∧ (p.reduce m).d < m ∧
      ((p.mul q).reduce m).normSq % m = ((p.reduce m).normSq * (q.reduce m).normSq) % m := by
  have ha := coord_mod_range m p.a hm
  have hb := coord_mod_range m p.b hm
  have hc := coord_mod_range m p.c hm
  have hd := coord_mod_range m p.d hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Quat.reduce] using ha.1
  · simpa [Quat.reduce] using ha.2
  · simpa [Quat.reduce] using hb.1
  · simpa [Quat.reduce] using hb.2
  · simpa [Quat.reduce] using hc.1
  · simpa [Quat.reduce] using hc.2
  · simpa [Quat.reduce] using hd.1
  · simpa [Quat.reduce] using hd.2
  · rw [quat_norm_reduce, quat_norm_mul, Int.mul_emod,
      ← quat_norm_reduce m p, ← quat_norm_reduce m q, ← Int.mul_emod]

theorem zorn_rns (m : Int) (hm : 0 < m) (p q : Zorn) :
    0 ≤ (p.reduce m).a ∧ (p.reduce m).a < m ∧
      0 ≤ (p.reduce m).b ∧ (p.reduce m).b < m ∧
      0 ≤ (p.reduce m).u.x ∧ (p.reduce m).u.x < m ∧
      0 ≤ (p.reduce m).u.y ∧ (p.reduce m).u.y < m ∧
      0 ≤ (p.reduce m).u.z ∧ (p.reduce m).u.z < m ∧
      0 ≤ (p.reduce m).v.x ∧ (p.reduce m).v.x < m ∧
      0 ≤ (p.reduce m).v.y ∧ (p.reduce m).v.y < m ∧
      0 ≤ (p.reduce m).v.z ∧ (p.reduce m).v.z < m ∧
      ((p.mul q).reduce m).norm % m = ((p.reduce m).norm * (q.reduce m).norm) % m := by
  have ha := coord_mod_range m p.a hm
  have hb := coord_mod_range m p.b hm
  have hux := coord_mod_range m p.u.x hm
  have huy := coord_mod_range m p.u.y hm
  have huz := coord_mod_range m p.u.z hm
  have hvx := coord_mod_range m p.v.x hm
  have hvy := coord_mod_range m p.v.y hm
  have hvz := coord_mod_range m p.v.z hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Zorn.reduce] using ha.1
  · simpa [Zorn.reduce] using ha.2
  · simpa [Zorn.reduce] using hb.1
  · simpa [Zorn.reduce] using hb.2
  · simpa [Zorn.reduce, V3.reduce] using hux.1
  · simpa [Zorn.reduce, V3.reduce] using hux.2
  · simpa [Zorn.reduce, V3.reduce] using huy.1
  · simpa [Zorn.reduce, V3.reduce] using huy.2
  · simpa [Zorn.reduce, V3.reduce] using huz.1
  · simpa [Zorn.reduce, V3.reduce] using huz.2
  · simpa [Zorn.reduce, V3.reduce] using hvx.1
  · simpa [Zorn.reduce, V3.reduce] using hvx.2
  · simpa [Zorn.reduce, V3.reduce] using hvy.1
  · simpa [Zorn.reduce, V3.reduce] using hvy.2
  · simpa [Zorn.reduce, V3.reduce] using hvz.1
  · simpa [Zorn.reduce, V3.reduce] using hvz.2
  · rw [zorn_norm_reduce, zorn_norm_mul, Int.mul_emod,
      ← zorn_norm_reduce m p, ← zorn_norm_reduce m q, ← Int.mul_emod]

/-- Width 2 is one complex lane, width 4 one quaternion or Zorn coordinate,
width 8 one full octonion bilinear lane. At radius 127 the safe batch halves exactly. -/
theorem channel_width_scaling_127 :
    kMax 127 2 = 2 * kMax 127 4 ∧ kMax 127 4 = 2 * kMax 127 8 ∧ kMax 127 8 = 16643 := by
  decide

theorem kMax_safe (ρ w K : Nat) (hρ : 0 < ρ) (hw : 0 < w) (hK : K ≤ kMax ρ w) :
    w * ρ * ρ * K < 2 ^ 31 := by
  have spec := kMax_spec ρ w hρ hw
  have hlt : w * ρ * ρ * kMax ρ w < 2 ^ 31 := by
    simpa using spec.1
  have hmul : w * ρ * ρ * K ≤ w * ρ * ρ * kMax ρ w := Nat.mul_le_mul_left _ hK
  exact Nat.lt_of_le_of_lt hmul hlt

end SiliconConservationLaws
