import BookLower
import BookUpper

namespace SmallBook

/-- Counts for the centred matrix and for the star residual, respectively. -/
def centeredCount (r : Nat) : Nat :=
  if r ≤ 9 then [0,9,12,14,17,18,20,22,23,25][r]?.getD 0
  else 2*r + (if r ≤ 11 then 6 else if r ≤ 16 then 5 else if r ≤ 36 then 4 else 3)

def bookCount (r : Nat) : Nat :=
  if r ≤ 10 then centeredCount r + 2
  else 2*r + (if r = 11 then 7 else if r ≤ 14 then 6 else if r ≤ 19 then 5
              else if r ≤ 41 then 4 else 3)

/-- Choose the number of rows near the diagonal of the positive orthant. -/
def active (r n : Nat) := min (n-2*r) ((4*r-1).sqrt+1)

/-- Round the chord slope up and the optimal excess trace weight down.
The check itself uses only the resulting inequalities. -/
def lowerTest (e : Int) (r b : Nat) : Prop :=
  let v : Int := 10000
  let u : Int := ((100000000*r-1).sqrt : Int) + 1
  let a := max u (((2*r*v + b*u) / ((b:Int)-2*r) - r*v) / 2)
  let K := 2*(a+v*r)
  let L := u+v
  0 < r ∧ 0 < u ∧ 0 < v ∧ v^2*r ≤ u^2 ∧ u ≤ a ∧ 0 < K ∧
  b*cost r a u v K L ≤ 2*r*(a+v)*K^2 + e*r*(a+v*r)*L^2

instance (e : Int) (r b : Nat) : Decidable (lowerTest e r b) := by
  unfold lowerTest
  dsimp only
  infer_instance

def checkRank (e : Int) (r n : Nat) : Bool :=
  decide (lowerTest e r (n-1)) &&
  decide (success e r (active r n-2) (n-2*r-active r n) n)

theorem from_check (e : Int) (r n : Nat) (h : checkRank e r n = true) :
    Sharp e r n := by
  obtain ⟨l,w⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hr,hu,hv,hs,ha,hk,hb⟩ := of_decide_eq_true l
  exact ⟨⟨_,_,construct (of_decide_eq_true w)⟩, fun _ h' => by
    have := exclude e r (n-1) _ _ _ _ _ hr hu hv hs ha hk (Int.mul_right_comm _ _ _) hb h'
    omega⟩

def through (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => through f n && f (n+1)

theorem each {f : Nat → Bool} {r n : Nat} (h : through f n = true)
    (hr : 1 ≤ r) (hn : r ≤ n) : f r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : r = n+1
    · rw [he]; exact q
    · exact ih p (by omega)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem matrix_checks :
    through (fun r => checkRank 0 r (centeredCount r)) 36 = true := by decide +kernel
private theorem book_checks :
    through (fun r => checkRank 2 r (bookCount r)) 41 = true := by decide +kernel

theorem centered_spectrum (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 36) :
    Sharp 0 r (centeredCount r) :=
  from_check 0 r (centeredCount r) (@each (fun i => checkRank 0 i (centeredCount i)) r 36 matrix_checks lo hi)

theorem book_exceptions (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 41) :
    Sharp 2 r (bookCount r) :=
  from_check 2 r (bookCount r) (@each (fun i => checkRank 2 i (bookCount i)) r 41 book_checks lo hi)

#print axioms centered_spectrum
#print axioms book_exceptions

end SmallBook
