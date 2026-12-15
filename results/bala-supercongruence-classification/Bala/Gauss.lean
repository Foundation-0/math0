module

public import Bala.HalfBin

@[expose] public section

namespace Bala
def g (M : Int) (j : Nat) := choose M (2*j)*central j
def T (M : Int) (n j : Nat) := g M j * H (M-n) (n-j)
def A (M : Int) (j : Nat) := (M+1)*g (M+1) j - (M+1+2*j)*g M j

theorem signedPascal (M : Int) (k : Nat) :
    choose (M+1) (k+1) = choose M (k+1)+choose M k := by
  unfold choose
  rw [Int.natCast_succ,Int.add_comm (k:Int),← Int.sub_sub,Int.add_sub_cancel,
    Int.add_comm 1 (k:Int),← Int.sub_sub]
  exact Int.sub_eq_iff_eq_add'.mp (pascal _ _)

theorem halfRaise (M : Int) (j : Nat) :
    (↑(j+1):Int)*(choose M (2*j+1)*central (j+1)) =
    2*(M-↑(2*j))*g M j := by
  unfold g
  rw [Int.mul_left_comm,centralStep,show 4*(j:Int)+2 = 2*↑(2*j+1) by
    rw [Int.natCast_succ,Int.natCast_mul,Int.mul_add,← Int.mul_assoc,Int.mul_one]; rfl,
    Int.mul_left_comm,← Int.mul_assoc (2*↑(2*j+1):Int),Int.mul_assoc 2,Int.mul_comm (choose _ _),
    chooseRaise]
  ac_rfl

theorem Astep (M : Int) (j : Nat) : A M (j+1) = 4*(M-2*j)*g M j := by
  unfold A
  have h : g (M+1) (j+1) = g M (j+1) + choose M (2*j+1)*central (j+1) := by
    unfold g
    rw [Nat.mul_succ,signedPascal,Int.add_mul]
  have z : 2*↑(j+1)*g M (j+1) = (M-↑(2*j+1))*(choose M (2*j+1)*central (j+1)) := by
    unfold g
    rw [show (2:Int)*↑(j+1)=↑(2*(j+1)) by rw [Int.natCast_mul]; rfl,Nat.mul_succ,← Int.mul_assoc,
      chooseRaise,Int.mul_assoc]
  rw [h,Int.mul_add,Int.add_mul (M+1),z,Int.add_sub_add_left,← Int.sub_mul,
    show M+1-(M-↑(2*j+1)) = 2*↑(j+1) by
      rw [Int.natCast_succ,Int.natCast_succ,Int.natCast_mul,Int.mul_add,Int.mul_one,
        Int.sub_eq_add_neg,Int.neg_sub,Int.add_comm M,
        Int.add_assoc 1 M,Int.add_comm M,Int.sub_add_cancel,
        Int.add_comm 1,Int.add_assoc]
      rfl,
    Int.mul_assoc 2,halfRaise,Int.natCast_mul,← Int.mul_assoc,← Int.mul_assoc]
  rfl

theorem Hlower (X : Int) (l : Nat) :
    (↑(l+1):Int)*H X (l+1) = (4*X+2)*H (X+1) l := by
  have h := Hstep (X+1) l
  rw [Hshift,Int.mul_add,Int.mul_left_comm (↑(l+1):Int) 4,← Int.mul_assoc 4] at h
  have e : 4*(X+1)+rate l = 4*X+2+4*↑(l+1) := by
    unfold rate
    rw [Int.natCast_succ,Int.mul_add,Int.mul_add 4 (l:Int)]
    ac_rfl
  rw [e,Int.add_mul] at h
  exact (Int.add_left_inj _).mp h

theorem HzeroBase (n : Nat) : H (0-n) n = alt n := by
  induction n with
  | zero => rw [Hzero]; rfl
  | succ n ih =>
    apply Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n))
    rw [Hlower,altStep,Int.natCast_succ,← Int.sub_sub,Int.sub_add_cancel,ih]
    have h : 4*((0:Int)-n-1)+2 = -rate n := by
      unfold rate
      rw [Int.mul_sub,Int.mul_sub,Int.mul_zero,Int.mul_one,Int.zero_sub,Int.neg_add,
        show (4:Int)=2+2 by rfl,← Int.sub_sub,Int.sub_add_cancel,Int.sub_eq_add_neg]
    rw [h]

theorem fRaise (M : Int) (i : Nat) :
    (M+1)*bin (M+1) i = (M+1+i)*bin M i := by
  apply Int.eq_of_mul_eq_mul_left (facNZ i)
  rw [Int.mul_left_comm,exactBin,Int.mul_left_comm (fac i),exactBin,
    ← riseHead,Int.add_sub_cancel]
  change rise M i * (M+↑(i+1)) = _
  rw [Int.natCast_succ,Int.add_comm (i:Int),← Int.add_assoc,Int.mul_comm]

theorem gStep (M : Int) (j : Nat) :
    (↑(j+1):Int)*(↑(j+1)*g M (j+1)) =
    (M-2*j)*(M-2*j-1)*g M j := by
  apply Int.eq_of_mul_eq_mul_left (show (2:Int) ≠ 0 by decide)
  have z : 2*↑(j+1)*g M (j+1) = (M-↑(2*j+1))*(choose M (2*j+1)*central (j+1)) := by
    unfold g
    rw [show (2:Int)*↑(j+1)=↑(2*(j+1)) by rw [Int.natCast_mul]; rfl,Nat.mul_succ,← Int.mul_assoc,
      chooseRaise,Int.mul_assoc]
  rw [Int.mul_left_comm 2,← Int.mul_assoc 2,z,Int.mul_left_comm,halfRaise,
    Int.natCast_succ,Int.natCast_mul,← Int.sub_sub]
  change (M-2*j-1)*(2*(M-2*j)*g M j) = _
  ac_rfl
end Bala
#print axioms Bala.signedPascal
#print axioms Bala.halfRaise
#print axioms Bala.Astep
#print axioms Bala.Hlower
#print axioms Bala.HzeroBase
#print axioms Bala.fRaise
#print axioms Bala.gStep
