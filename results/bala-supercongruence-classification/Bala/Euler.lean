module

public import Bala.Gauss

@[expose] public section

namespace Bala

theorem sumRec (f g h z : Nat → Int) (a b c : Int) (n : Nat) (hz : z 0 = 0)
    (he : a*f (n+1) = b*g (n+1)+z (n+1))
    (hs : ∀ i, i ≤ n → a*f i + z (i+1) = b*g i + z i + c*h i) :
    a*terms f (n+1) = b*terms g (n+1)+c*terms h n := by
  have k := termsEq (n:=n) hs
  rw [termsAdd,termsAdd,termsAdd,← shiftTerms z n hz,termsStep z] at k
  rw [termsMul,termsMul b,termsMul c,termsStep,termsStep (fun i => b*g i),he]
  have perm (u v w x y t : Int) (e : u+(w+x) = v+w+t) : u+(y+x) = v+y+t := by
    apply (Int.add_left_inj w).mp
    rw [show u+(y+x)+w = u+(w+x)+y by ac_rfl,e]
    ac_rfl
  exact perm _ _ _ _ _ _ k

def raw (M : Int) (n i : Nat) := W n i * bin M (2*i) * central i

theorem rawStep (M : Int) (n i : Nat) :
    (M+1)*raw (M+1) n i = (M+1+2*i)*raw M n i := by
  unfold raw
  rw [← Int.mul_assoc,Int.mul_left_comm (M+1),fRaise,Int.natCast_mul]
  change W n i *((M+1+2*i)*bin M (2*i))*central i = _
  ac_rfl

theorem rawDown (M : Int) (n i : Nat) (hi : i ≤ n) :
    (↑(n+1)-i:Int)*raw M (n+1) i = -(4*↑(n+1))*raw M n i := by
  unfold raw W
  rw [Nat.succ_sub hi,Int.pow_succ,← Int.mul_assoc,← Int.mul_assoc,
    Int.mul_left_comm _ _ (choose _ _),chooseStep,Int.neg_mul,← Int.neg_mul,← Int.neg_mul]
  ac_rfl

theorem Bstep (M : Int) (n : Nat) :
    (M+1)*B (M+1) 2 (n+1) (-4) =
    (M+1+2*↑(n+1))*B M 2 (n+1) (-4)+8*↑(n+1)*B M 2 n (-4) := by
  apply sumRec (raw (M+1) (n+1)) (raw M (n+1)) (raw M n) (fun _ => 0) _ _ _ _ rfl
  · rw [Int.add_zero,rawStep]
  intro i hi
  rw [Int.add_zero,Int.add_zero,rawStep]
  have h := congrArg (fun x : Int => 2*x) (rawDown M n i hi)
  change 2*((↑(n+1)-i:Int)*_) = 2*(_*_) at h
  rw [← Int.mul_assoc,Int.mul_sub,Int.sub_mul,← Int.mul_assoc 2,Int.mul_neg,← Int.mul_assoc,Int.neg_mul] at h
  rw [Int.add_mul,Int.add_mul (M+1) (2*↑(n+1)),Int.add_assoc ((M+1)*_)]
  apply (Int.add_right_inj _).mpr
  have h' := congrArg Neg.neg h
  rw [Int.neg_sub,Int.neg_neg] at h'
  exact Int.sub_eq_iff_eq_add'.mp h'

theorem scalarH (M N i : Int) :
    (M+1+2*i)*4 + 4*(M-2*i) = 2*(4*(M-N)+2)+8*N := by
  rw [Int.mul_comm _ 4,Int.mul_add,Int.mul_sub,Int.add_assoc,Int.add_comm (4*(2*i)),
    Int.sub_add_cancel,Int.mul_add,Int.mul_one,Int.mul_add 2,Int.mul_sub,Int.mul_sub,
    ← Int.mul_assoc 2,← Int.mul_assoc 2,Int.add_right_comm _ (2*2)]
  change 4*M+4+4*M = 8*M-8*N+8*N+4
  rw [Int.sub_add_cancel,Int.add_right_comm,← Int.add_mul]
  rfl

theorem Hrelation (M : Int) (n i : Nat) (hi : i ≤ n) :
    (M+1+2*i)*H (M+1-↑(n+1)) (n+1-i) + 4*(M-2*i)*H (M-n) (n-i) =
    (M+1+2*↑(n+1))*H (M-↑(n+1)) (n+1-i)+8*↑(n+1)*H (M-n) (n-i) := by
  let X := M-↑(n+1)
  have e : M+1-↑(n+1) = X+1 := by unfold X; rw [Int.add_comm M,Int.add_sub_assoc,Int.add_comm]
  have f : M-n = X+1 := by unfold X; rw [Int.natCast_succ,← Int.sub_sub,Int.sub_add_cancel]
  have z : M+1+2*↑(n+1) = M+1+2*i+2*↑(n-i+1) := by
    rw [Int.add_assoc (M+1),← Int.mul_add,← Int.natCast_add,← Nat.add_assoc,Nat.add_sub_of_le hi]
  rw [e,f,Nat.succ_sub hi,Hshift,z,Int.mul_add,Int.add_assoc,← Int.mul_assoc _ 4,
    ← Int.add_mul,scalarH,Int.add_mul (M+1+2*i),Int.add_assoc,Int.add_mul (2*(4*X+2)),
    Int.mul_assoc 2,Int.mul_assoc 2,← Hlower,← Int.add_assoc]

theorem Tstep (M : Int) (n : Nat) :
    (M+1)*terms (T (M+1) (n+1)) (n+1) =
    (M+1+2*↑(n+1))*terms (T M (n+1)) (n+1)+8*↑(n+1)*terms (T M n) n := by
  let z (i : Nat) := A M i * H (M+1-↑(n+1)) (n+1-i)
  have zero : z 0 = 0 := by
    unfold z A
    rw [show g (M+1) 0 = g M 0 by rfl,Int.natCast_zero,Int.mul_zero,Int.add_zero,Int.sub_self,Int.zero_mul]
  apply sumRec _ _ _ z _ _ _ _ zero
  · unfold T z A
    rw [Nat.sub_self,Hzero,Hzero,Int.mul_one,Int.mul_one,Int.mul_one,Int.add_comm _ (_-_),Int.sub_add_cancel]
  intro i hi
  unfold T z
  rw [Astep,Nat.succ_sub_succ,show M+1-↑(n+1)=M-n by rw [Int.natCast_succ,Int.add_sub_add_right]]
  have a : (M+1)*g (M+1) i = A M i + (M+1+2*i)*g M i := (Int.sub_add_cancel _ _).symm
  rw [← Int.mul_assoc,a,Int.add_mul,Int.add_assoc,Int.add_right_comm _ (A M i*_),
    Int.add_comm _ (A M i*_)]
  apply (Int.add_right_inj _).mpr
  have z1 := Hrelation M n i hi
  rw [show M+1-↑(n+1)=M-n by rw [Int.natCast_succ,Int.add_sub_add_right]] at z1
  rw [Int.mul_right_comm _ (g M i),Int.mul_right_comm _ (g M i),← Int.add_mul,z1,
    Int.add_mul,Int.mul_assoc,Int.mul_assoc _ _ (g M i),Int.mul_comm (H _ _),Int.mul_comm (H _ _)]


theorem reflectionT (m n : Nat) : B m 2 n (-4) = terms (T m n) n := by
  induction m generalizing n with
  | zero =>
    rw [Int.natCast_zero,zeroParameter]
    have z (i : Nat) : T 0 n (i+1) = 0 := by
      unfold T g
      rw [Nat.mul_succ]
      have t := chooseIndex 0 (2*i+1)
      rw [Int.zero_mul] at t
      have u := (Int.mul_eq_zero.mp t).resolve_left (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _))
      rw [u,Int.zero_mul,Int.zero_mul]
    have v (k) : terms (T 0 n) k = T 0 n 0 := by
      induction k with
      | zero => exact termsZero _
      | succ k ih => rw [termsStep,z,Int.add_zero,ih]
    rw [v]
    unfold T
    rw [show g 0 0 = 1 by rfl,Int.one_mul,Nat.sub_zero,HzeroBase]
  | succ m ih =>
    cases n with
    | zero =>
      unfold B T
      rw [termsZero,termsZero,Nat.sub_self,Hzero]
      rfl
    | succ n =>
      apply Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m))
      rw [Int.natCast_succ,Bstep,Tstep,ih,ih]
end Bala
#print axioms Bala.reflectionT
#print axioms Bala.sumRec
#print axioms Bala.rawStep
#print axioms Bala.rawDown
#print axioms Bala.Bstep
#print axioms Bala.scalarH
#print axioms Bala.Hrelation
#print axioms Bala.Tstep
