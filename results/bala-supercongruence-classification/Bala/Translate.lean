module

public import Bala.Classification

@[expose] public section

namespace Bala

/-- Binomial translation of a sequence, with the coefficient at k fixed. -/
def translate (x : Int) (f : Nat → Int) (n : Nat) :=
  terms (fun k => x^(n-k)*choose n k*f k) n

theorem translateStep (x : Int) (f : Nat → Int) (n : Nat) :
    translate x f (n+1) = x*translate x f n + translate x (fun k => f (k+1)) n := by
  apply Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n))
  unfold translate
  rw [splitWeighted,Int.mul_add,termsMul x,termsMul,termsMul]
  congr 1
  · apply termsEq
    intro i hi
    rw [Nat.succ_sub hi,Int.pow_succ,← Int.mul_assoc,
      Int.mul_left_comm _ _ (choose _ _),chooseStep]
    ac_rfl
  · apply termsEq
    intro i _
    rw [Nat.succ_sub_succ,← Int.mul_assoc,Int.mul_left_comm _ _ (choose _ _),
      chooseIndex,Int.natCast_succ n,Int.add_sub_cancel]
    simp only
    ac_rfl

theorem translateAdd (x y : Int) (f : Nat → Int) (n : Nat) :
    translate (x+y) f n = translate x (translate y f) n := by
  induction n generalizing f with
  | zero =>
    unfold translate
    rw [termsZero,termsZero,termsZero]
    simp only [Nat.sub_self,Int.pow_zero,diagonal,Int.one_mul]
  | succ n ih =>
    rw [translateStep,translateStep x,ih,ih,Int.add_mul,Int.add_assoc]
    apply (Int.add_right_inj _).mpr
    unfold translate
    rw [termsMul,← termsAdd]
    apply termsEq
    intro i _
    rw [Int.mul_left_comm y,← Int.mul_add]
    exact congrArg (x^(n-i)*choose n i * ·) (translateStep y f i).symm

theorem asTranslate (M : Int) (s n : Nat) (x : Int) :
    B M s n x = translate x (fun k => bin M (s*k)*central k) n := by
  unfold B translate
  apply termsEq
  intro k _
  rw [Int.mul_assoc _ (bin _ _)]

/-- The upper binomial parameter M stays fixed at every shorter length. -/
theorem shiftBase (M : Int) (s n : Nat) (d b : Int) :
    B M s n (d+b) = translate d (fun k => B M s k b) n := by
  rw [asTranslate,translateAdd]
  unfold translate
  apply termsEq
  intro i _
  simp only
  rw [asTranslate]
  rfl

/-- Reflection in the base variable at m = 0 transfers the entire perturbation. -/
theorem baseReflection (s n : Nat) (z : Int) :
    v 0 s n (-4-z) = (-1:Int)^n * v 0 s n z := by
  unfold v
  rw [Int.zero_mul,Int.sub_eq_add_neg,Int.add_comm,shiftBase]
  unfold translate
  conv => rhs; unfold B
  rw [termsMul]
  apply termsEq
  intro i hi
  simp only
  rw [zeroParameter,zeroBin,Int.mul_one]
  unfold alt
  have e : (-1:Int)^n = (-1:Int)^(n-i)*(-1:Int)^i := by
    rw [← Int.pow_add,Nat.sub_add_cancel hi]
  rw [← Int.neg_one_mul z,Int.mul_pow,e]
  ac_rfl

end Bala
#print axioms Bala.translateStep
#print axioms Bala.translateAdd
#print axioms Bala.asTranslate
#print axioms Bala.shiftBase
#print axioms Bala.baseReflection
