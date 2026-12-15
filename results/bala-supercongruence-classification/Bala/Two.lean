module

public import Bala.Reflection

@[expose] public section

namespace Bala

/-- Iterate the sum of the identity and the forward shift. -/
def spread (f : Nat → Int) : Nat → Nat → Int
  | 0, k => f k
  | n+1,k => spread f n (k+1) + spread f n k

private theorem stride (f : Nat → Int) (j t k : Nat) :
    spread (delta f j) t (k+2) - spread (delta f j) t k =
      spread (delta f (j+1)) (t+1) k := by
  induction t generalizing k with
  | zero =>
    change delta f j (k+2)-delta f j k =
      (delta f j (k+2)-delta f j (k+1)) + (delta f j (k+1)-delta f j k)
    rw [← Int.add_sub_assoc,Int.sub_add_cancel]
  | succ t ih =>
    rw [spread,spread,spread,← ih,← ih]
    simp only [Int.sub_eq_add_neg,Int.neg_add]
    ac_rfl

theorem deltaTwo (M : Int) (j k : Nat) :
    delta (fun i => bin M (2*i)) j k =
      spread (fun i => bin (M-j) (i+j)) j (2*k) := by
  have a (t u : Nat) : delta (fun i => bin M (2*i)) t u =
      spread (delta (fun i => bin M i) t) t (2*u) := by
    induction t generalizing u with
    | zero => rfl
    | succ t ih => rw [delta,ih,ih,Nat.mul_succ,stride]
  rw [a]
  have b (t u : Nat) : spread (delta (fun i => bin M i) j) t u =
      spread (fun i => bin (M-j) (i+j)) t u := by
    induction t generalizing u with
    | zero => exact deltaOne _ _ _
    | succ t ih => rw [spread,spread,ih,ih]
  exact b _ _

theorem reflectionTwo (M : Int) (n : Nat) :
    B M 2 n (-4) = terms (fun j =>
      alt (n-j)*(central j*spread (fun i => bin (M-j) (i+j)) j 0)) n := by
  rw [reflected]
  unfold G
  apply termsEq
  intro j _
  simp only
  rw [deltaTwo,Nat.mul_zero]
end Bala
#print axioms Bala.deltaTwo
#print axioms Bala.reflectionTwo
#print axioms Bala.stride
