module

public import Bala.Filter
public import Bala.Translate

@[expose] public section

namespace Bala

def FiveTower (s R : Nat) (z : Int) : Prop :=
  ∀ (m : Int) (n r : Nat), 1 ≤ n → 1 ≤ r → r ≤ R →
    Mod ((5:Int)^(3*r)) (v m s (n*5^r) z) (v m s (n*5^(r-1)) z)

/-- Membership in the radius classes for the fraction a/b, with b a unit at 5. -/
def InBalls (s R : Nat) (a b : Int) : Prop :=
  (5:Int)^(R+2) ∣ a ∨ s ≤ 2 ∧ (5:Int)^(R+2) ∣ a + 4*b

theorem depthPrecision (r : Nat) (hr : 1 ≤ r) : r+2 ≤ 3*r := by
  rw [Nat.succ_mul,Nat.add_comm (2*r),Nat.two_mul]
  exact Nat.add_le_add_left (Nat.add_le_add hr hr) _

theorem liftThrough (s R : Nat) (z : Int) (hR : 1 ≤ R) (hz : (125:Int) ∣ z)
    (ht : ∀ r, r < R → Mod ((5:Int)^(3*(r+1))) (v 0 s (5^(r+1)) z) (v 0 s (5^r) z)) :
    (5:Int)^(R+2) ∣ z := by
  induction hR with
  | refl => exact hz
  | @step r _ ih =>
    exact liftAtZero s r (r+2) z (Nat.le_succ _) (Nat.le_refl _) (ht r (Nat.lt_succ_self _))
      (ih (fun i hi => ht i (Nat.lt_succ_of_lt hi)))

theorem fiveNecessary (s R : Nat) (z : Int) (hs : 1 ≤ s) (hR : 1 ≤ R)
    (ht : FiveTower s R z) : InBalls s R z 1 := by
  have f (m : Int) : First s 5 z m := by
    have a := ht m 1 1 (by decide) (by decide) hR
    rw [Nat.one_mul,Nat.pow_one,Nat.one_mul] at a
    exact a
  have h (r : Nat) (hr : r < R) :
      Mod ((5:Int)^(3*(r+1))) (v 0 s (5^(r+1)) z) (v 0 s (5^r) z) := by
    have a := ht 0 1 (r+1) (by decide) (Nat.succ_pos _) hr
    rw [Nat.one_mul,Nat.succ_sub_one,Nat.one_mul] at a
    exact a
  rcases firstFilter s z hs f with hz | ⟨lo,hz⟩
  · exact Or.inl (liftThrough s R z hR hz h)
  · refine Or.inr ⟨lo,?_⟩
    have e : -4-z = -(z+4) := by rw [Int.add_comm z,Int.neg_add,Int.sub_eq_add_neg]
    rw [Int.mul_one,← Int.dvd_neg,← e]
    apply liftThrough s R _ hR (by rw [e]; exact Int.dvd_neg.mpr hz)
    intro r hr
    rw [baseReflection,baseReflection]
    have a := oddSign (level fivePrime (by decide) r) (5^r)
    rw [← Nat.pow_succ'] at a
    rw [a]
    exact (h r hr).left _

end Bala
#print axioms Bala.depthPrecision
#print axioms Bala.liftThrough
#print axioms Bala.fiveNecessary
