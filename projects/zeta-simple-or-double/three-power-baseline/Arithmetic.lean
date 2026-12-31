/- Independent arithmetic certificate. Lean 4.35.0, only Init.
   No analytic input, and no assertions about an actual zero set. -/
namespace MultiplicityArithmetic

def low (m : Nat) := if m ≤ 2 then m else 0

theorem pointwise (m : Nat) : 3*m ≤ 2*low m + m*m := by
  unfold low
  split
  · have : m ≤ m*m := by
      cases m with
      | zero => decide
      | succ m => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
    omega
  · have h := Nat.mul_le_mul_right m (show 3 ≤ m by omega)
    omega

def total (f : Nat → Nat) (xs : List Nat) := (xs.map f).sum

theorem summed (xs : List Nat) :
    3 * xs.sum ≤ 2 * total low xs + total (fun m => m*m) xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    have h := pointwise x
    omega

theorem benchmark (xs : List Nat)
    (cap : 1250 * total (fun m => m*m) xs ≤ 1651 * xs.sum) :
    2099 * xs.sum ≤ 2500 * total low xs := by
  have h := summed xs
  omega

theorem threshold (xs : List Nat) (cap : 133253 * total (fun m => m*m) xs < 139471 * xs.sum) :
    130144 * xs.sum < 133253 * total low xs := by
  have h := summed xs
  omega

theorem sharp (a b : Nat) :
    3 * (a + 3*b) = 2*a + (a + 9*b) := by omega

-- With t = n/d the following is the numerator identity after clearing
-- 21772800 * 1864813 * d² in the four-detector optimality statement.
theorem squareIdentity (n d : Int) :
    21772800*1821503*d*d -
      1864813*(806400*19*d*d + 6720*991*n*d - 1864813*n*n) =
      (1864813*n-3329760*d)^2 := by
  grind

def t : Rat := 3329760/1864813
def d1 : Rat := (1-t)*3/4+t/64
def d2 : Rat := (1-t)*2/3-t/180
def d3 : Rat := (1-t)*5/8-t/64
def d4 : Rat := (1-t)*3/5-3*t/140
def w1 : Rat := -741600/1864813
def w2 : Rat := -689295/1864813
def w4 : Rat := 104055/1864813
def sigma : Rat := (1-t)^2 - 1 + t*(1-t)/3 + t^2/12

theorem normalEquations :
    13*w1/16 + 3*w2/4 + 7*w4/10 = d1 ∧
    3*(w1+w2+w4)/4 = d2 ∧
    23*w1/32 + 3*w2/4 + 19*w4/24 = d3 ∧
    7*w1/10 + 3*w2/4 + 577*w4/700 = d4 := by decide +kernel

theorem strict :
    w1*d1 + w2*d2 + w4*d4 - sigma = 1821503/1864813 ∧
    (130144 : Rat)/133253 < 1821503/1864813 := by decide +kernel
-- t = u/v. Multiply the j-th normal equation by 8640*v*120*(j+1)*(j+3).
-- This identity holds for every index, with no cutoff on the polynomial degree.
theorem residualZero (j u v : Int) :
    (11520*v-8376*u) * (15*(5*j+8)*(j+3)) +
    (362*u-3840*v) * (90*(j+1)*(j+3)) +
    270*u * (10*(j+1)*(j+3) + 80*j*(j+1) + 36*(j+2)*(j+3)) =
    8640 * (60*(v-u)*(j+2)*(j+3) - 5*u*((j+1)*(j+3)-2*(j+3)-3)) := by
  grind
end MultiplicityArithmetic
#print axioms MultiplicityArithmetic.benchmark
#print axioms MultiplicityArithmetic.squareIdentity
#print axioms MultiplicityArithmetic.normalEquations
#print axioms MultiplicityArithmetic.strict
#print axioms MultiplicityArithmetic.residualZero
