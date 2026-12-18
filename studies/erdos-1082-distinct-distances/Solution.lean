/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import Erdos1082.Defs
import Erdos1082.Internal.Ceiling
import Erdos1082.Internal.Scalar
import Erdos1082.Internal.Tail
import Erdos1082.Internal.Projection

@[expose] public section

/-!
# Solution: arithmetic core of the bound `D(P) > 79n/234`

Discharges every theorem of `Challenge.lean` from the proof modules under `Erdos1082/Internal/`.
-/

namespace Erdos1082

namespace Ceiling

/-- The four lower tests below the earlier coefficient: at each order the cutoffs exhaust the budget before the weighting can certify `k > 36n/107`. -/
theorem pass110 :
    check 12 110 110 1 0 1 0 110 0 [19,18,17,15,13,11,8,6,3] = true :=
  Internal.Ceiling.pass110

theorem pass113 :
    check 12 113 1000 1 0 0 0 1000 0 [185,173,161,146,128,108,86,63] = true :=
  Internal.Ceiling.pass113

theorem pass217 :
    check 12 217 1000 2 0 0 0 1000 0 [190,184,178,171,165,159,151,142,132,121,110,99,87,75,63,51] = true :=
  Internal.Ceiling.pass217

theorem pass500 :
    check 12 500 10000 0 1 0 0 10000 0 [1875,1848,1822,1795,1768,1741,1714,1687,1660,1633,1604,1573,1539,1504,1466,1427,1386,1343,1299,1254,1208,1161,1113,1065,1015,965,914,863,812,760,707,655,602,549,495,442,388,334,280,226,172,118] = true :=
  Internal.Ceiling.pass500

/-- The same tests after the four-point affine inequality lowers the excess price from `3/2` to `5/4` (`k = 11`), giving `k > 106n/315`. -/
theorem affine107 :
    check 11 107 107 1 0 1 0 107 0 [19,18,16,14,12,10,7,5,2,0] = true :=
  Internal.Ceiling.affine107

theorem affine211 :
    check 11 211 211 2 0 1 0 211 0 [40,39,38,36,35,33,31,29,27,25,23,20,17,15,12] = true :=
  Internal.Ceiling.affine211

theorem affine214 :
    check 11 214 214 2 0 1 0 214 0 [41,40,39,37,36,35,33,31,29,26,24,21,19,16] = true :=
  Internal.Ceiling.affine214

theorem affine800 :
    check 11 800 10000 0 1 0 0 10000 0 [1915,1899,1883,1867,1851,1834,1818,1802,1786,1770,1753,1737,1721,1704,1687,1669,1650,1630,1609,1587,1565,1542,1518,1493,1468,1442,1415,1388,1361,1333,1304,1276,1246,1217,1187,1157,1126,1095,1064,1033,1001,969,937,905,873,840,808,775,742,709,676,643,609,576,543,509,476,442,408,374,341,307,273,239,205,171,137,103] = true :=
  Internal.Ceiling.affine800

/-- The simultaneous witness at `(n, k) = (107, 36)`: all eleven threshold cutoffs hold at once, so no reweighting of the earlier scalar system passes `36/107`. -/
theorem dual :
    witness 0 112 [20,19,17,15,13,11,8,5,3,1,0] = true :=
  Internal.Ceiling.dual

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
  Internal.Scalar.weighted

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
  Internal.Scalar.reduce

/-- Replace `l` by a lower bound `B`. Here `C` is four times `c` in (14) and `K` is `5 − 3S`. -/
theorem monotone :
    ∀ (C K B l e j y D : R),
    0 ≤ C → K ≤ 5 → 0 ≤ j → j ≤ y → B ≤ l → 4*(2*e+5*y) ≤ 2*C*B →
    C*l*l - 4*(2*e+K*j)*l + 16*j*j - (1-4*l)*(y-j) - 4*D*D ≤ 0 →
    C*B*B - 4*(2*e+K*j)*B + 16*j*j - (1-4*B)*(y-j) - 4*D*D ≤ 0 :=
  Internal.Scalar.monotone

/-- Compare with the strict table test by shifting `B` to `L` and `j` to `y`. -/
theorem shift :
    ∀ (C K B L e j y D d : R),
    C ≤ 4 → 0 ≤ K → 0 ≤ e → 0 ≤ j → y = j+2*d → L = B+d → 0 ≤ d → 0 ≤ B →
    1+32*y ≤ 2*K*(2*L-y) →
    C*B*B - 4*(2*e+K*j)*B + 16*j*j - (1-4*B)*(y-j) - 4*D*D ≤ 0 →
    4*(2*e+K*y)*L + 4*D*D < C*L*L + 16*y*y → False :=
  Internal.Scalar.shift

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
  Internal.Scalar.test

/-- The four supporting lines of the integer row cost combine into the charges (15). `r` is `c_v/n` and `P` is `Q + ρ`. -/
theorem charge :
    ∀ (r U W F f p P l L j y Y u : R),
    4*U = F-4*l-4*p → 2*W ≤ F-2*U+2*Y-4*j → 4*u = f-4*L-4*P → p ≤ P → f ≤ F →
    j ≤ y → Y ≤ y → 2*l < 2*L-y+j →
    U ≤ r → 7*U-W ≤ 3*r → 4*U-W ≤ r → 6*U-2*W ≤ r →
    u < r ∧ 16*u-f+2*y < 6*r ∧ 10*u-f+2*y < 2*r ∧ 8*u-f+2*y < r :=
  Internal.Scalar.charge

end Scalar

namespace Tail

/-- The six terminal tables pass, one per order class `d = 3k - n = 1, …, 5` and the uniform class `d ≥ 6`. -/
theorem pass1 :
    valid 1 80 80 row1 = true :=
  Internal.Tail.pass1

theorem pass2 :
    valid 2 157 157 row2 = true :=
  Internal.Tail.pass2

theorem pass3 :
    valid 3 234 234 row3 = true :=
  Internal.Tail.pass3

theorem pass4 :
    valid 4 314 314 row4 = true :=
  Internal.Tail.pass4

theorem pass5 :
    valid 5 390 390 row5 = true :=
  Internal.Tail.pass5

theorem pass6 :
    valid 6 468 800 row6 = true :=
  Internal.Tail.pass6

/-- A valid table excludes the geometric premises for its row, by induction on the prefix. -/
theorem exclude :
    ∀ (d n M : Nat) (xs : List Step), valid d n M xs = true → ¬ feasible d n M :=
  Internal.Tail.exclude

/-- The tail closure: if `3k ≥ n + 1` and the geometric premises hold for `n` points with `k` distances, then `79n < 234k`. The premises are supplied by the written proof, not by Lean. -/
theorem bound :
    ∀ (n k : Nat), n+1 ≤ 3*k → inputs n k → 79*n < 234*k :=
  Internal.Tail.bound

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
  Internal.Projection.weighted

/-- Endpoint implication of the earlier argument. -/
theorem endpoint :
    ∀ (D U M E : R), 1 ≤ 4*D →
    (D-M)*(1+U)*(1-U) ≤ 2*U*D*(1-U)+2*(U*M+E)*(1+U) →
    (1-U)*(1-U) ≤ 4*M*(1+U)*(1+U) + 8*E*(1+U) :=
  Internal.Projection.endpoint

/-- Interval rejection: a strict quadratic gap at `L` rules out every admissible radius `r ≥ L`. -/
theorem reject :
    ∀ (L r c C b B d D : R),
    0 < L → L ≤ r → c ≤ C → B ≤ b → D ≤ d → 0 ≤ d → 0 ≤ c →
    b*L+d < c*L*L → C*r*r ≤ B*r+D → False :=
  Internal.Projection.reject

end Projection

end Erdos1082
