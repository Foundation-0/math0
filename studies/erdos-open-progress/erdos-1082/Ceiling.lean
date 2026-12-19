prelude
import Init.Data.List.Basic
import Init.Omega
namespace Ceiling

/-- The four lower certificates of CEILING.md. Parameter k is twice the coefficient on e.
    With d=0 use the uniform bound for the indicated test. Everything is in natural numbers. -/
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

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
theorem pass110 : check 12 110 110 1 0 1 0 110 0 [19,18,17,15,13,11,8,6,3] = true := by decide +kernel
theorem pass113 : check 12 113 1000 1 0 0 0 1000 0 [185,173,161,146,128,108,86,63] = true := by decide +kernel
theorem pass217 : check 12 217 1000 2 0 0 0 1000 0 [190,184,178,171,165,159,151,142,132,121,110,99,87,75,63,51] = true := by decide +kernel
theorem pass500 : check 12 500 10000 0 1 0 0 10000 0 [1875,1848,1822,1795,1768,1741,1714,1687,1660,1633,1604,1573,1539,1504,1466,1427,1386,1343,1299,1254,1208,1161,1113,1065,1015,965,914,863,812,760,707,655,602,549,495,442,388,334,280,226,172,118] = true := by decide +kernel

theorem affine107 : check 11 107 107 1 0 1 0 107 0 [19,18,16,14,12,10,7,5,2,0] = true := by decide +kernel
theorem affine211 : check 11 211 211 2 0 1 0 211 0 [40,39,38,36,35,33,31,29,27,25,23,20,17,15,12] = true := by decide +kernel
theorem affine214 : check 11 214 214 2 0 1 0 214 0 [41,40,39,37,36,35,33,31,29,26,24,21,19,16] = true := by decide +kernel
theorem affine800 : check 11 800 10000 0 1 0 0 10000 0 [1915,1899,1883,1867,1851,1834,1818,1802,1786,1770,1753,1737,1721,1704,1687,1669,1650,1630,1609,1587,1565,1542,1518,1493,1468,1442,1415,1388,1361,1333,1304,1276,1246,1217,1187,1157,1126,1095,1064,1033,1001,969,937,905,873,840,808,775,742,709,676,643,609,576,543,509,476,442,408,374,341,307,273,239,205,171,137,103] = true := by decide +kernel
#print axioms affine800

/-- The assignment at (107,36). Quantities L,p,y,e,w,A have denominator s.
    V has denominator s². Both r and the gap use denominator 8g²Ls.
    V is expanded so no negative intermediate h is truncated. -/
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

theorem dual : witness 0 112 [20,19,17,15,13,11,8,5,3,1,0] = true := by decide +kernel
#print axioms dual
#print axioms pass500
end Ceiling
