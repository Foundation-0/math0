import Init

/-!
A rational lower envelope for the six-block estimate with a constant
second-coordinate retention factor. The refined slice estimate has a
different objective. No restriction on other auxiliary forms is implicit.
-/

namespace WittWall.Envelope

def bins : List (Nat × Nat) := [(0,10),(10,20),(20,30),(30,50),(50,100)]

/-- Lower endpoints for A and B in units of 1/10000. -/
def poleCoeff (i : Nat) : Nat :=
  10000 + ((List.range' 1 23).map fun j => 30000*i^j / ((j+1)*80^j)).sum

def trimCoeff (i : Nat) : Nat :=
  let den := 1131*i*i
  20000 - ((243*80+200*i)*80*10000+den-1)/den

/-- Chord of (A+B)q - (A+2B)q²/4. With slope C and intercept O
the test is C(1+O+O²/2) divided by the upper endpoint of z². -/
def score (i l r : Nat) : Nat :=
  let a := poleCoeff i
  let b := trimCoeff i
  let c := 400*(a+b)-(a+2*b)*(l+r)
  let o := (a+2*b)*l*r
  let s := 400000000
  c*(2*s*s+2*s*o+o*o)*80^2*10000 / (4000000*2*s*s*(i+1)^2)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem all_cells : ((List.range' 22 58).all fun i =>
    bins.all fun lr => decide (77456 ≤ score i lr.1 lr.2)) = true := by
  decide +kernel

theorem lookup (xs : List Nat) (ys : List (Nat × Nat)) (f : Nat → Nat → Nat → Nat)
    (a i l r : Nat) (hi : i ∈ xs) (hb : (l,r) ∈ ys)
    (h : (xs.all fun j => ys.all fun lr => decide (a ≤ f j lr.1 lr.2)) = true) :
    a ≤ f i l r :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i hi) (l,r) hb)

theorem minimum (i l r : Nat) (hl : 22 ≤ i) (hu : i < 80) (hb : (l,r) ∈ bins) :
    77456 ≤ score i l r := by
  have hi : i ∈ List.range' 22 58 := List.mem_range'.mpr ⟨i-22, by omega, by omega⟩
  exact lookup _ _ score 77456 i l r hi hb all_cells

theorem attained : (20,30) ∈ bins ∧ score 64 20 30 = 77456 := by decide +kernel

/-- Exact minimax for the integer envelope, including its strict boundary. -/
theorem minimax (s : Nat) :
    (∃ i l r, 22 ≤ i ∧ i < 80 ∧ (l,r) ∈ bins ∧ score i l r < s) ↔ 77456 < s := by
  constructor
  · rintro ⟨i,l,r,hl,hu,hb,h⟩
    exact Nat.lt_of_le_of_lt (minimum i l r hl hu hb) h
  · intro h
    exact ⟨64,20,30,by decide,by decide,attained.1,by rw [attained.2]; exact h⟩

theorem bin_cover {a d : Nat} (ha : a ≤ d) :
    ∃ l r, (l,r) ∈ bins ∧ l*d ≤ 100*a ∧ 100*a ≤ r*d := by
  by_cases h : 100*a ≤ 10*d
  · exact ⟨0,10,by decide,by omega,h⟩
  by_cases j : 100*a ≤ 20*d
  · exact ⟨10,20,by decide,by omega,j⟩
  by_cases k : 100*a ≤ 30*d
  · exact ⟨20,30,by decide,by omega,k⟩
  by_cases u : 100*a ≤ 50*d
  · exact ⟨30,50,by decide,by omega,u⟩
  exact ⟨50,100,by decide,by omega,by omega⟩

/-- Algebra underlying linearization on each interval. -/
theorem chord {q l r : Nat} (hl : l ≤ q) (hr : q ≤ r) :
    q*q + l*r ≤ (l+r)*q := by
  have h := Nat.mul_le_mul_right (q-l) hr
  rw [Nat.mul_sub, Nat.mul_sub] at h
  have h1 := Nat.mul_le_mul_left q hl
  have h2 := Nat.mul_le_mul_left r hl
  rw [Nat.add_mul, Nat.mul_comm l q, Nat.mul_comm l r]
  omega

/-- Rational guards for 2^(89/25), exp(gamma-1), and the reference
width 7 log(2)/2. The last comparison is deliberately rounded out. -/
theorem calibration :
    2^89 * 1000^25 < 11795^25 ∧
    656*(24*1000^4+24*422*1000^3+12*422^2*1000^2+4*422^3*1000+422^4) >
      1000*24*1000^4 ∧
    7*694 < 2*2430 ∧ 1131^2 < 128*100^2 ∧
    22^2*11795 < 80^2*1000 ∧ 656*11795 < 77456*100 := by decide +kernel

theorem slope_barrier {i l r : Nat} (hl : 22 ≤ i) (hu : i < 80) (hb : (l,r) ∈ bins) :
    656*11795 < score i l r * 100 := by
  have := minimum i l r hl hu hb
  omega

end WittWall.Envelope
