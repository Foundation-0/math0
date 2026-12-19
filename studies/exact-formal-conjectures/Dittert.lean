prelude
import Init.Data.Int.Basic

/- Shift the defect Hessian by −I/32 and clear denominators by 32d.
   Positive factors from the squared lengths of the contrasts are omitted. -/
namespace Dittert

def uniform (n f : Nat) : Nat × Nat :=
  let d := n^(n-2)
  (n*(32*(n*d - (n-1)*f) - d), 32*f-d)

/-- The row and column modes each occur n−1 times, the mixed mode (n−1)² times. -/
theorem uniformMinors :
    uniform 3 1 = (663,29) ∧ uniform 4 2 = (7360,48) ∧
    uniform 5 6 = (95535,67) := ⟨rfl,rfl,rfl⟩

/-- In each two-dimensional block retain the first pivot and determinant.
    The last entry is the shifted mixed mode, omitted for the flat ridge. -/
def face (n f : Nat) : Int × Int × Int × Int × Int :=
  let k := n-2
  let m : Int := (n : Int)-1
  let d := m^(2*k)
  let a : Int := f*k^k
  let b : Int := f*m*(k : Int)^(k-1)
  let c := if n = 3 then 0 else (m-2)^2*m^2*(k : Int)^(k-2)
  let loss := 2*b*m^3*k - c*m^2*(k : Int)^2
  let x := 32*(d*m^3*n-loss)-d*m^2*n
  let y := 32*(a*m^4-loss)-d*m^2
  let u := 31*d
  let v := 32*m*(d-b)
  let w := 32*(d*m^2-m*k*c)-m*d
  (x, x*x-y*y, u, u*w-v*v, 32*c-d)

theorem faceMinors :
    face 3 1 = (2000,3721216,124,46112,-4) ∧
    face 4 2 = (245916,60351535647,2511,9750051,207) ∧
    face 5 6 = (39845888,1587436824035328,126976,8194621440,2048) :=
  ⟨rfl,rfl,rfl⟩

/-- Clear denominators in 32 n times the Hessian error bound.
    width is two on the order-three face and one elsewhere. -/
def error (n f width : Nat) : Nat :=
  let k := n-2
  let m := n-1
  32*n*k*width*(2*n*n*m*9^(k-1) + m*m*f*5^(k-1))

def scale (n : Nat) := 8^(n-3)*2^(2*n+8)

theorem boxMargins :
    error 3 1 1 * 64 = 15 * scale 3 ∧ error 3 1 2 < scale 3 ∧
    error 4 2 1 * 1024 = 477 * scale 4 ∧ error 4 2 1 < scale 4 ∧
    error 5 6 1 * 65536 = 34875 * scale 5 ∧ error 5 6 1 < scale 5 := by
  decide

/-- After clearing a common denominator, a separation satisfying any of
    the four contraction bounds must vanish. -/
theorem noSecondRoot (r : Nat)
    (h : scale 3*r ≤ error 3 1 1*r ∨ scale 3*r ≤ error 3 1 2*r ∨
         scale 4*r ≤ error 4 2 1*r ∨ scale 5*r ≤ error 5 6 1*r) : r = 0 := by
  cases r with
  | zero => rfl
  | succ t =>
    have reject (a b : Nat) (lt : a < b) (le : b*(t+1) ≤ a*(t+1)) : False := by
      rw [Nat.mul_succ, Nat.mul_succ] at le
      have step := Nat.mul_le_mul_right t (Nat.le_of_lt lt)
      have bad := Nat.lt_of_le_of_lt (Nat.add_le_add_right step a) (Nat.add_lt_add_left lt (b*t))
      exact Nat.not_lt_of_ge le bad
    exact False.elim (h.elim (reject _ _ (by decide)) fun h₁ =>
      h₁.elim (reject _ _ (by decide)) fun h₂ =>
        h₂.elim (reject _ _ (by decide)) (reject _ _ (by decide)))

/-- The face permanent is k! (k / (n−1)²)^k, where k = n−2. -/
def gap (n f p q : Nat) : Prop :=
  let k := n-2
  let d := (n-1)^(2*k)
  q*(f*k^k*n^n) = q*(n*(n-1)*f*d) + p*d*n^n

theorem faceGaps : gap 3 1 1 36 ∧ gap 4 2 13 2592 ∧ gap 5 6 1473 1280000 :=
  ⟨rfl,rfl,rfl⟩

/-- Twice the entrywise derivative bound times the inward step, compared
    to the exact gap after clearing denominators. -/
def inside (n f p q : Nat) : Bool :=
  let m := n-1
  2*q*(2*9^m + f*5^m) < p*8^m*2^(2*n+8)

theorem inwardMargins :
    inside 3 2 1 36 = true ∧ inside 4 6 13 2592 = true ∧
    inside 5 24 1473 1280000 = true := ⟨rfl, rfl, rfl⟩

/-- With denominator 4q the order-three lower square has diagonal u
    and off-diagonal v. Its fringe and interior cofactors coincide. -/
theorem flatRidge (u v q : Nat) (h : u+v = 2*q) :
    (2*q)*(u+v) = (2*q)*(2*q) ∧
    (2*q)*(v+u) = (2*q)*(2*q) ∧
    (2*q)*(2*q)*((u+v)+(v+u)) = (2*q)*(2*q)*(4*q) := by
  have twice : 2*q + 2*q = 4*q := by
    rw [Nat.mul_comm 2 q, Nat.mul_comm 4 q]
    exact (Nat.mul_add q 2 2).symm
  rw [Nat.add_comm v u, h, twice]
  exact ⟨rfl, rfl, rfl⟩

/-- The two perturbed products in order four have denominator 2^60.
    The integer remainder 1 falls strictly inside even the narrower rounding
    half-interval at 1/16, of width 2^(-58). -/
theorem hiddenQuadratic :
    let d : Nat := 2^28
    (d+1)^2 = (d^2+2*d)+1 ∧ (d-1)^2 + 2*d = d^2+1 ∧
    1*2^58 < 2^60 ∧ 2*(d+1)^2 + 2*(d-1)^2 = 4*d^2 + 4 := by
  decide

#print axioms uniformMinors
#print axioms faceMinors
#print axioms boxMargins
#print axioms noSecondRoot
#print axioms faceGaps
#print axioms inwardMargins
#print axioms flatRidge
#print axioms hiddenQuadratic
end Dittert
