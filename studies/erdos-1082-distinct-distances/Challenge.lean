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

namespace Ceiling

/-- The four lower tests below the earlier coefficient: at each order the cutoffs exhaust the budget before the weighting can certify `k > 36n/107`. -/
theorem pass110 :
    check 12 110 110 1 0 1 0 110 0 [19,18,17,15,13,11,8,6,3] = true :=
  by sorry

theorem pass113 :
    check 12 113 1000 1 0 0 0 1000 0 [185,173,161,146,128,108,86,63] = true :=
  by sorry

theorem pass217 :
    check 12 217 1000 2 0 0 0 1000 0 [190,184,178,171,165,159,151,142,132,121,110,99,87,75,63,51] = true :=
  by sorry

theorem pass500 :
    check 12 500 10000 0 1 0 0 10000 0 [1875,1848,1822,1795,1768,1741,1714,1687,1660,1633,1604,1573,1539,1504,1466,1427,1386,1343,1299,1254,1208,1161,1113,1065,1015,965,914,863,812,760,707,655,602,549,495,442,388,334,280,226,172,118] = true :=
  by sorry

/-- The same tests after the four-point affine inequality lowers the excess price from `3/2` to `5/4` (`k = 11`), giving `k > 106n/315`. -/
theorem affine107 :
    check 11 107 107 1 0 1 0 107 0 [19,18,16,14,12,10,7,5,2,0] = true :=
  by sorry

theorem affine211 :
    check 11 211 211 2 0 1 0 211 0 [40,39,38,36,35,33,31,29,27,25,23,20,17,15,12] = true :=
  by sorry

theorem affine214 :
    check 11 214 214 2 0 1 0 214 0 [41,40,39,37,36,35,33,31,29,26,24,21,19,16] = true :=
  by sorry

theorem affine800 :
    check 11 800 10000 0 1 0 0 10000 0 [1915,1899,1883,1867,1851,1834,1818,1802,1786,1770,1753,1737,1721,1704,1687,1669,1650,1630,1609,1587,1565,1542,1518,1493,1468,1442,1415,1388,1361,1333,1304,1276,1246,1217,1187,1157,1126,1095,1064,1033,1001,969,937,905,873,840,808,775,742,709,676,643,609,576,543,509,476,442,408,374,341,307,273,239,205,171,137,103] = true :=
  by sorry

/-- The simultaneous witness at `(n, k) = (107, 36)`: all eleven threshold cutoffs hold at once, so no reweighting of the earlier scalar system passes `36/107`. -/
theorem dual :
    witness 0 112 [20,19,17,15,13,11,8,5,3,1,0] = true :=
  by sorry

end Ceiling

namespace Scalar

open Lean Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- Equations (10)–(12) imply (13). With the scaling of the written proof, `v` is `F²V`, `r` is `F²λ tr(UM)` and `a` is `FA`; all denominators are cleared and the conclusion is four times the polynomial in (13). -/
theorem weighted :
    ∀ (l j w p E Y F T a v r : R),
    a = l+w-j →
    4*v ≤ 4*p*(w-j) - 4*(w-j)*(w-j) + 4*(p+l)*j + (F-4*l)*(Y-j) →
    6*r ≤ 2*(1+3*T)*a*l + 2*E*l + v →
    4*a*((1+T)*l-j) - (w+l*T)*(w+l*T) ≤ 8*r →
    (4-12*T-3*T*T)*l*l - 4*(2*E+(5-3*T)*j)*l + 16*j*j - (F-4*l)*(Y-j)
      + ((4-18*T)*l-20*j-4*p)*w + w*w ≤ 0 :=
  by sorry

/-- Monotone replacements and completion of the square in (13). `P` is `Q + ρ` and `D` is `D_*` from the test. -/
theorem reduce :
    ∀ (l j w p E Y F T S e y L P D : R),
    (4-12*T-3*T*T)*l*l - 4*(2*E+(5-3*T)*j)*l + 16*j*j
        - (F-4*l)*(Y-j) + ((4-18*T)*l-20*j-4*p)*w + w*w ≤ 0 →
    F ≤ 1 → 4*l ≤ F → 0 ≤ j → j ≤ Y → Y ≤ y → y ≤ l → 2*L-(y-j) ≤ 2*l →
    E ≤ e → p ≤ P → 0 ≤ T → T ≤ S → 15*S ≤ 2 → 0 ≤ w →
    2*P+10*y-(2-9*S)*L ≤ 2*D →
    (4-12*S-3*S*S)*l*l - 4*(2*e+(5-3*S)*j)*l + 16*j*j
      - (1-4*l)*(y-j) - 4*D*D ≤ 0 :=
  by sorry

/-- Replace `l` by a lower bound `B`. Here `C` is four times `c` in (14) and `K` is `5 − 3S`. -/
theorem monotone :
    ∀ (C K B l e j y D : R),
    0 ≤ C → K ≤ 5 → 0 ≤ j → j ≤ y → B ≤ l → 4*(2*e+5*y) ≤ 2*C*B →
    C*l*l - 4*(2*e+K*j)*l + 16*j*j - (1-4*l)*(y-j) - 4*D*D ≤ 0 →
    C*B*B - 4*(2*e+K*j)*B + 16*j*j - (1-4*B)*(y-j) - 4*D*D ≤ 0 :=
  by sorry

/-- Compare with the strict table test by shifting `B` to `L` and `j` to `y`. -/
theorem shift :
    ∀ (C K B L e j y D d : R),
    C ≤ 4 → 0 ≤ K → 0 ≤ e → 0 ≤ j → y = j+2*d → L = B+d → 0 ≤ d → 0 ≤ B →
    1+32*y ≤ 2*K*(2*L-y) →
    C*B*B - 4*(2*e+K*j)*B + 16*j*j - (1-4*B)*(y-j) - 4*D*D ≤ 0 →
    4*(2*e+K*y)*L + 4*D*D < C*L*L + 16*y*y → False :=
  by sorry

/-- Test (14) forces `l < L − (y − j)/2`, using (13) only when `l > 0`. Here `d` is `(y − j)/2`, `P` is `Q + ρ` and `D` is `D_*`. -/
theorem test :
    ∀ (l j w p E Y F T S e y L P D d : R),
    (0 < l → (4-12*T-3*T*T)*l*l - 4*(2*E+(5-3*T)*j)*l + 16*j*j
        - (F-4*l)*(Y-j) + ((4-18*T)*l-20*j-4*p)*w + w*w ≤ 0) →
    F ≤ 1 → 4*l ≤ F → 0 ≤ j → j ≤ Y → Y ≤ y → 0 ≤ e → E ≤ e → p ≤ P → 0 ≤ T →
    T ≤ S → 0 ≤ w → y = j+2*d → 15*S ≤ 2 →
    1+32*y ≤ 2*(5-3*S)*(2*L-y) →
    4*(2*e+5*y) ≤ (4-12*S-3*S*S-6*S)*(2*L-y) →
    2*P+10*y-(2-9*S)*L ≤ 2*D →
    4*(2*e+(5-3*S)*y)*L+4*D*D < (4-12*S-3*S*S)*L*L+16*y*y →
    l < L-d :=
  by sorry

/-- The four supporting lines of the integer row cost combine into the charges (15). `r` is `c_v/n` and `P` is `Q + ρ`. -/
theorem charge :
    ∀ (r U W F f p P l L j y Y u : R),
    4*U = F-4*l-4*p → 2*W ≤ F-2*U+2*Y-4*j → 4*u = f-4*L-4*P → p ≤ P → f ≤ F →
    j ≤ y → Y ≤ y → 2*l < 2*L-y+j →
    U ≤ r → 7*U-W ≤ 3*r → 4*U-W ≤ r → 6*U-2*W ≤ r →
    u < r ∧ 16*u-f+2*y < 6*r ∧ 10*u-f+2*y < 2*r ∧ 8*u-f+2*y < r :=
  by sorry

end Scalar

namespace Tail

/-- The six terminal tables pass, one per order class `d = 3k - n = 1, …, 5` and the uniform class `d ≥ 6`. -/
theorem pass1 :
    valid 1 80 80 row1 = true :=
  by sorry

theorem pass2 :
    valid 2 157 157 row2 = true :=
  by sorry

theorem pass3 :
    valid 3 234 234 row3 = true :=
  by sorry

theorem pass4 :
    valid 4 314 314 row4 = true :=
  by sorry

theorem pass5 :
    valid 5 390 390 row5 = true :=
  by sorry

theorem pass6 :
    valid 6 468 800 row6 = true :=
  by sorry

/-- A valid table excludes the geometric premises for its row, by induction on the prefix. -/
theorem exclude :
    ∀ (d n M : Nat) (xs : List Step), valid d n M xs = true → ¬ feasible d n M :=
  by sorry

/-- The tail closure: if `3k ≥ n + 1` and the geometric premises hold for `n` points with `k` distances, then `79n < 234k`. The premises are supplied by the written proof, not by Lean. -/
theorem bound :
    ∀ (n k : Nat), n+1 ≤ 3*k → inputs n k → 79*n < 234*k :=
  by sorry

end Tail

namespace Projection

open Lean Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- The earlier scalar projection: baseline (2), (4), (5) give (6) after clearing denominators. -/
theorem weighted :
    ∀ (A l B r T V q u j h Z d : R),
    0 < l → 0 ≤ B → 0 ≤ j → 0 ≤ T → -j ≤ h → A = l+h →
    4*A*(l*(1+T)-B) - (h+j+l*T)*(h+j+l*T) ≤ 8*l*r →
    V ≤ q*h - h*h + (q+u)*j →
    6*l*r ≤ l*(2*(1+3*T)*A+3*Z)+V →
    B ≤ Z →
    2*q+6*Z+4*j-(2-9*T)*l ≤ 2*d →
    (4-12*T-3*T*T)*l*l ≤ 4*((6*Z+j)*l + u*j + d*d) :=
  by sorry

/-- Endpoint implication of the earlier argument. -/
theorem endpoint :
    ∀ (D U M E : R), 1 ≤ 4*D →
    (D-M)*(1+U)*(1-U) ≤ 2*U*D*(1-U)+2*(U*M+E)*(1+U) →
    (1-U)*(1-U) ≤ 4*M*(1+U)*(1+U) + 8*E*(1+U) :=
  by sorry

/-- Interval rejection: a strict quadratic gap at `L` rules out every admissible radius `r ≥ L`. -/
theorem reject :
    ∀ (L r c C b B d D : R),
    0 < L → L ≤ r → c ≤ C → B ≤ b → D ≤ d → 0 ≤ d → 0 ≤ c →
    b*L+d < c*L*L → C*r*r ≤ B*r+D → False :=
  by sorry

end Projection

end Erdos1082
