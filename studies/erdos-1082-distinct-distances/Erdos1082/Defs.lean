/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

@[expose] public section

/-!
# Erdős Problem 1082: arithmetic core of the bound `D(P) > 79n/234`

Self-contained specification. For `n` planar points with no three collinear and `k` distinct
distances, the written proof reduces `79n < 234k` to six finite tables and a chain of scalar
inequalities over an ordered ring. This file states exactly what is formalised:

* `Ceiling`: the exact tests showing that no reweighting of the earlier scalar argument passes
  `k > 36n/107`, the simultaneous witness at `(107, 36)`, and the tests for `k > 106n/315`;
* `Scalar`: the passage from the cleared inequalities (10)–(12) to the test (14) and the
  charges (15);
* `Tail`: the six terminal tables, the prefix induction, and `79n < 234k` conditional on the
  rounding `3k ≥ n + 1` and the stated geometric premises `Tail.inputs`;
* `Projection`: the earlier scalar projection, endpoint and rejection steps.

The point-set geometry that supplies `Tail.inputs` is written mathematics and is not
formalised here.
-/

namespace Erdos1082

/-! ## Ceiling of the earlier scalar argument -/

namespace Ceiling

/-- Exact lower test for one table of cutoffs, all in natural numbers. `k` is twice the
    coefficient on the distance budget `e` (`k = 12` for the earlier weighting, `k = 11` after
    the four-point affine inequality). With `d = 0` the uniform bound for the indicated test is
    used. The accumulator `used` is the budget consumed by earlier cutoffs. -/
def check (k n m d bias bonus j prev used : Nat) : List Nat → Bool
 | [] =>
   let base := n*n*m*81*107*11025
   let b := if d = 0 then (if k = 12 then base/107 else 106*(base/11025)) else (d*(n+2)+3)*m*81*107*11025
   decide (b < used)
 | i :: xs =>
   let base := n*n*m*81*107*11025
   let b := if d = 0 then (if k = 12 then base/107 else 106*(base/11025)) else (d*(n+2)+3)*m*81*107*11025
   let q := if d = 0 then (if k = 12 then base/81 else 4*(base/315)) else (d+1)*n*m*81*107*11025
   let t := j+bias
   let g := n-t
   let w := 4*(m+i)^2
   let s := w*g*base
   let y := w*n*(b-used)
   let e := w*n*b
   let p := w*g*q+t*(s/n)
   let u := g*(s/(4*n))-i*(s/m)
   let v := g*base*(m-i)^2-(t*(s/(4*n))+8*m*(m+i)*n*(b-used))
   let L := max u v - p
   let z := 2*g*(p+3*e+2*y)-(2*g-9*t)*L
   decide (i < prev ∧ 4*i ≤ m ∧ used ≤ b ∧ 9*t < 2*g ∧ 0 < L ∧
     (4*g*g-(12*g*t+3*t*t))*L*L > 2*g*g*((k*e+2*y)*L+2*i*(s/m)*y)+z*z) &&
     check k n m d bias bonus (j+1) i (used+(i+bonus)*n*81*107*11025) xs

/-- Simultaneous assignment at `(n, k) = (107, 36)`. Quantities `L, p, y, e, w, A` have
    denominator `s`, `V` has denominator `s²`, and both `r` and the gap use denominator `8g²Ls`.
    `V` is expanded so that no negative intermediate is truncated. -/
def witness (j h : Nat) : List Nat → Bool
 | [] => decide (h = 0 ∧ j = 11)
 | i :: xs =>
   let n := 107
   let g := n-j
   let base := n*n*g
   let b := 4*(n+i)^2
   let s := b*g*base
   let e := b*n*112*g
   let y := b*n*h*g
   let p := (2+j)*(s/n)
   let L := max (g*(s/(4*n))-i*(s/n))
      (g*base*(n-i)^2-(j*(s/(4*n))+8*n*(n+i)*n*h*g)) - p
   let w := min (p+2*y) (2*(p+3*e+2*y)-(2*g-9*j)*(L/g))
   let A := L+w-y
   let vu := w*(p+2*y)+i*(s/n)*y
   let vw := w*w+y*y
   let r1 := 4*g*A*(n*L-g*e)
   let r2 := (g*w+j*L)^2
   decide (i ≤ h ∧ 4*i ≤ n ∧ 9*j < 2*g ∧ 0 < L ∧ L%g = 0 ∧
     80*y < s ∧ 0 < A ∧ vw ≤ vu ∧ g*e ≤ n*L ∧ r2 ≤ r1 ∧
     3*(r1-r2) < (8*g*(g+3*j)*A+12*g*g*e)*L+4*g*g*(vu-vw)) &&
     witness (j+1) (h-i) xs

end Ceiling

/-! ## Successive-deletion tail -/

namespace Tail

/-- Grid of the table: charges are recorded as floors of `100000` times the true value. -/
def precision : Nat := 100000

/-- One table entry: a radius numerator and a charge numerator. -/
abbrev Step := Nat × Nat

/-- Tests (14) and (15) of the written proof for one deletion step. With `g/M = f`,
    `j/M = ρ`, `b0/base = b` and `paid/base = b - H`, the values `L, a, Y, E, P` are the
    numerators of `L, a, y, e, Q + ρ` over the denominator `s`, and `C` is `4g²c`.
    Truncated subtraction for the positive part of the loss is intentional. -/
def step (d n M i paid prev : Nat) (r : Step) : Bool :=
  let j := if d = 6 then i+1 else i
  let g := M-j
  let base := n*n*M*precision
  let b0 := (d*(n+2)+3)*M*precision
  let s := 4*g*base
  let Y := 4*M*(b0-paid)
  let E := 4*M*b0
  let L := r.1 * (4*g*n*n*M)
  let a := r.2 * (4*g*n*n*M)
  let P := 4*g*n*precision*((d+1)*M+n*j)
  let f := 4*g*g*n*n*precision
  let C := 4*g*g - (12*g*j+3*j*j)
  let z := 2*g*(P+5*Y) - (2*g-9*j)*L
  let u := f - 4*(L+P)
  decide (j < M ∧ 15*j ≤ 2*g ∧ paid ≤ b0 ∧ 0 < r.2 ∧ r.2 ≤ prev ∧
    0 < L ∧ 4*L*M*M ≤ f*(M-2*j)^2 ∧ Y ≤ 2*L ∧
    2*(5*g-3*j)*(2*L-Y) ≥ g*(s+32*Y) ∧
    (C-6*g*j)*(2*L-Y) ≥ 4*g*g*(2*E+5*Y) ∧
    C*L^2 + 16*g*g*Y^2 > 4*g*(2*g*E+(5*g-3*j)*Y)*L+z^2 ∧
    4*(L+P) ≤ f ∧
    (4*a ≤ u ∨ 6*a+f ≤ 4*u+2*Y ∨ 4*a+2*f ≤ 5*u+4*Y ∨ a+f ≤ 2*u+2*Y))

/-- Mass still available to the surviving rows after `i` deletions. -/
def floorMass (d n i : Nat) : Nat :=
  let h := n - (2*((n+d)/3)+1+i)
  (h-1)*(3-d) + (if 0 < h then 2-d else 0)

/-- Run the table: every step must pass and the last prefix must exceed the budget. -/
def check (d n M i paid prev : Nat) : List Step → Bool
 | [] => decide ((d*(n+2)+3)*M*precision < paid + floorMass d n i*M*precision)
 | r::rs => step d n M i paid prev r &&
    check d n M (i+1) (paid+r.2*n*n) r.2 rs

/-- A table is valid for the class `d = 3k - n` when it passes from the empty prefix. -/
def valid (d n M : Nat) (xs : List Step) : Bool := check d n M 0 0 precision xs

def row1 : List Step := [(8515,21253),(8054,18256),(7861,14739)]
def row2 : List Step := [(8301,25243),(7878,23542),(7541,21420),(7295,19690),(7122,18094),(7018,16316),(6985,14352),(7032,12179),(7168,9773),(7408,8515),(7716,7411),(8091,6240)]
def row3 : List Step := [(8275,26376),(7947,25451),(7658,24334),(7407,23031),(7195,21538),(7024,20211),(6889,19189),(6784,18089),(6710,16907),(6668,15641),(6660,14287),(6689,12835),(6758,11279),(6871,9608),(7033,8778),(7225,8052),(7446,7297),(7699,6510),(7986,5689),(8311,4830),(8678,3928)]
def row4 : List Step := [(8189,27378),(7924,26788),(7677,26110),(7449,25338),(7242,24464),(7055,23492),(6889,22417),(6745,21235),(6623,20249),(6522,19488),(6436,18688),(6367,17844),(6315,16955),(6280,16021),(6264,15038),(6268,14003),(6292,12915),(6339,11767),(6410,10556),(6507,9336),(6631,8814),(6770,8277),(6925,7724)]
def row5 : List Step := [(8225,27473),(8010,27006),(7802,26505),(7608,25935),(7426,25307),(7258,24609),(7104,23843),(6963,23014),(6835,22122),(6723,21151),(6625,20335),(6541,19730),(6467,19099),(6403,18441),(6351,17752),(6309,17037),(6279,16290),(6262,15509),(6256,14699),(6264,13853),(6286,12970),(6322,12051),(6374,11089),(6442,10086),(6528,9241),(6630,8818),(6742,8386),(6864,7943),(6996,7491)]
def row6 : List Step := [(8253,26828),(8152,26582),(8052,26331),(7956,26061),(7863,25776),(7774,25471),(7687,25157),(7605,24818),(7525,24469),(7449,24101),(7376,23718),(7307,23315),(7241,22898),(7179,22461),(7121,22005),(7066,21534),(7014,21049),(6967,20571),(6923,20284),(6882,19989),(6843,19689),(6807,19381),(6774,19065),(6743,18744),(6715,18415),(6689,18081),(6667,17736),(6647,17386),(6630,17029),(6615,16666),(6604,16292),(6596,15911),(6590,15524),(6588,15127),(6589,14722),(6593,14310),(6600,13889),(6611,13458),(6626,13016),(6644,12567),(6665,12110),(6691,11639),(6720,11161),(6753,10673),(6791,10171),(6833,9659),(6879,9281),(6929,9075),(6981,8867),(7035,8656),(7092,8443),(7151,8228),(7213,8010),(7278,7788),(7345,7565),(7415,7339),(7488,7110),(7563,6878),(7642,6643),(7723,6406),(7808,6165),(7896,5920),(7987,5673),(8082,5422),(8179,5169),(8281,4910),(8386,4649),(8495,4384),(8608,4115),(8725,3841),(8846,3564),(8972,3282)]

/-- Total of the first `i` block charges, rounded down to the table grid one block at a time
    and expressed in units of `1/(M n² precision)`. -/
def prefixCost (cost : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => prefixCost cost n i + cost i * n*n

/-- The two premises the written geometric argument supplies for a row: the budget cap on
    every prefix, and the single-step charge (for the uniform row, the minimum on block `i`),
    given the previous block lower bound `prev` and a lower bound `paid` for the prefix. -/
def feasible (d n M : Nat) : Prop :=
  ∃ cost : Nat → Nat,
    (∀ i, i ≤ M → prefixCost cost n i + floorMass d n i*M*precision ≤
        (d*(n+2)+3)*M*precision) ∧
    (∀ i paid prev r, paid ≤ prefixCost cost n i →
       (i = 0 ∨ prev ≤ cost (i-1)) → step d n M i paid prev r = true → r.2 ≤ cost i)

/-- Geometric inputs for `n` points and `k` distances, one per order class `d = 3k - n`. -/
def inputs (n k : Nat) : Prop :=
  (3*k = n+1 → 80 ≤ n → feasible 1 80 80) ∧
  (3*k = n+2 → 157 ≤ n → feasible 2 157 157) ∧
  (3*k = n+3 → 234 ≤ n → feasible 3 234 234) ∧
  (3*k = n+4 → 314 ≤ n → feasible 4 314 314) ∧
  (3*k = n+5 → 390 ≤ n → feasible 5 390 390) ∧
  (n+6 ≤ 3*k → 468 ≤ n → n ≥ 78*(3*k-n) → feasible 6 468 800)

end Tail

end Erdos1082
