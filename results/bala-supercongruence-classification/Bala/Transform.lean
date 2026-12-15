module

public import Bala.Sequence

@[expose] public section

namespace Bala
theorem termsStep (f : Nat → Int) (n : Nat) : terms f (n+1) = terms f n + f (n+1) :=
  (Int.add_assoc _ _ _).symm
theorem termsZero (f : Nat → Int) : terms f 0 = f 0 := Int.add_zero _
theorem termsAdd (f g : Nat → Int) (n : Nat) :
    terms (fun i => f i+g i) n = terms f n + terms g n := by
  induction n with
  | zero => rw [termsZero,termsZero,termsZero]
  | succ n ih =>
    rw [termsStep,termsStep f,termsStep g,ih,← Int.add_assoc,Int.add_right_comm _ (terms g n),Int.add_assoc]
theorem termsMul (x : Int) (f : Nat → Int) (n : Nat) :
    x*terms f n = terms (fun i => x*f i) n := by
  unfold terms
  rw [Int.mul_add,sumLeft]

private theorem termsShift (f : Nat → Int) (n : Nat) (h : f 0 = 0) :
    terms f (n+1) = terms (fun i => f (i+1)) n := by
  induction n with
  | zero => rw [termsStep,termsZero,h,Int.zero_add,termsZero]
  | succ n ih => rw [termsStep,ih,termsStep (fun i => f (i+1))]
private theorem weighted (f : Nat → Int) (n : Nat) :
    (↑(n+1):Int)*terms f (n+1) =
    terms (fun i => (↑(n+1)-(i:Int))*f i) n + terms (fun i => ↑(i+1)*f (i+1)) n := by
  rw [termsMul]
  let a (i : Nat) := (↑(n+1)-(i:Int))*f i
  let b (i : Nat) := (i:Int)*f i
  have e (i : Nat) : (↑(n+1):Int)*f i = a i+b i := by
    unfold a b
    rw [← Int.add_mul,Int.sub_add_cancel]
  have v := termsEq (n:=n+1) (f:=fun i => (↑(n+1):Int)*f i) (g:=fun i => a i+b i)
    (fun i _ => e i)
  rw [v,termsAdd,termsStep a,termsShift b n (Int.zero_mul _)]
  have z : a (n+1) = 0 := by unfold a; rw [Int.sub_self,Int.zero_mul]
  rw [z,Int.add_zero]

theorem binStep (x : Int) (k : Nat) :
    (↑(k+1):Int)*bin x (k+1) = (x+↑(k+1))*bin x k := by
  apply Int.eq_of_mul_eq_mul_left (facNZ k)
  rw [← Int.mul_assoc,← facStep,exactBin,Int.mul_left_comm (fac k),exactBin,Int.mul_comm (x+_)]
  rfl

theorem centralStep (k : Nat) :
    (↑(k+1):Int)*central (k+1) = (4*(k:Int)+2)*central k := by
  unfold central
  rw [binStep]
  have h : (k+1:Int)*bin (↑(k+1)) k = (↑(k+1)+↑k : Int)*bin k k := by
    apply Int.eq_of_mul_eq_mul_left (facNZ k)
    rw [Int.mul_left_comm,exactBin,Int.mul_left_comm (fac k),exactBin]
    have a := riseHead (↑(k+1)) k
    rw [Int.natCast_succ,Int.add_sub_cancel] at a
    rw [Int.natCast_succ,← a,Int.add_comm (↑k+1:Int),Int.mul_comm]
    rfl
  rw [Int.natCast_succ] at h
  rw [← Int.two_mul,Int.mul_assoc,Int.natCast_succ,h,← Int.mul_assoc,
      Int.add_right_comm (k:Int),← Int.two_mul,Int.mul_add,← Int.mul_assoc,Int.mul_one]
  rfl

theorem chooseStep (n k : Nat) :
    ((↑(n+1):Int)-k)*choose (n+1:Nat) k = ↑(n+1)*choose n k := by
  unfold choose
  apply Int.eq_of_mul_eq_mul_left (facNZ k)
  rw [Int.mul_left_comm,exactBin,Int.mul_left_comm (fac k),exactBin,
      ← riseHead,Int.sub_sub,Int.add_comm (k:Int) 1,← Int.sub_sub,Int.natCast_succ,Int.add_sub_cancel]
  change rise ((n:Int)-k) k * (↑n-↑k+↑(k+1)) = _
  rw [Int.natCast_succ,← Int.add_assoc,Int.sub_add_cancel,Int.mul_comm]
theorem choosePascal (n k : Nat) :
    choose (n+1:Nat) (k+1) = choose n (k+1) + choose n k := by
  unfold choose
  rw [Int.natCast_succ,Int.natCast_succ,Int.add_comm (k:Int),← Int.sub_sub,Int.add_sub_cancel,Int.add_comm 1 (k:Int),← Int.sub_sub]
  exact Int.sub_eq_iff_eq_add'.mp (pascal _ _)

def W (n k : Nat) : Int := (-4)^(n-k)*choose n k

theorem Wstep (n k : Nat) (hk : k ≤ n) : W (n+1) (k+1) = -4*W n (k+1)+W n k := by
  unfold W
  rw [Nat.succ_sub_succ,choosePascal,Int.mul_add]
  cases Nat.lt_or_ge k n with
  | inl h =>
    have v := Nat.sub_add_cancel (show 1 ≤ n-k from Nat.sub_pos_of_lt h)
    rw [Nat.sub_sub] at v
    rw [← Int.mul_assoc,Int.mul_comm (-4),← Int.pow_succ,← v]
  | inr h =>
    have he := Nat.le_antisymm hk h
    subst k
    have z : choose n (n+1) = 0 := by
      unfold choose bin
      rw [Int.natCast_succ,← Int.sub_sub,Int.sub_self,show rise (0-1) (n+1) = 0 from
        (riseHead 0 n).trans (Int.zero_mul _),Int.zero_ediv]
    rw [z,Int.mul_zero,Int.mul_zero,Int.mul_zero]

def rate (i : Nat) : Int := 4*(i:Int)+2
def diff (f : Nat → Int) (k : Nat) := f (k+1)-f k
def deriv (f : Nat → Int) (k : Nat) := rate k * diff f k
def F (f : Nat → Int) (n : Nat) :=
  terms (fun i => W n i * (central i * f i)) n

private theorem swapShift (f : Nat → Int) (n : Nat) (h : f 0 = 0) (e : f (n+1) = 0) :
    terms (fun i => f (i+1)) n = terms f n := by
  rw [← termsShift f n h,termsStep,e,Int.add_zero]

private theorem coeffL (n i : Nat) (hi : i ≤ n) :
    ((↑(n+1):Int)-i)*W (n+1) i = -(4*↑(n+1))*W n i := by
  unfold W
  rw [Nat.succ_sub hi,Int.pow_succ,Int.mul_left_comm,chooseStep,Int.neg_mul,← Int.neg_mul,
    ← Int.neg_mul]
  ac_rfl

private theorem arrangeL (a b t u : Int) :
    -(4*(a+1))*t + (-(4*b)*t + (4*b+2)*u) =
    -(4*a+2)*t + (4*b+2)*(u-t) := by
  rw [Int.mul_sub,Int.sub_eq_add_neg,← Int.neg_mul (4*b+2),Int.add_comm ((4*b+2)*u),← Int.add_assoc,
    ← Int.add_assoc,← Int.add_mul,← Int.add_mul,← Int.neg_add,← Int.neg_add,Int.mul_add,Int.mul_one,
    show (4:Int) = 2+2 from rfl]
  ac_rfl

theorem Fstep (f : Nat → Int) (n : Nat) :
    (↑(n+1):Int)*F f (n+1) = -rate n * F f n + F (deriv f) n := by
  let z (i : Nat) := W n i * (central i*f i)
  let a (i : Nat) := -(4*(i:Int))*z i
  let b (i : Nat) := W n i * (rate i * (central i*f (i+1)))
  have ha : a 0 = 0 := by unfold a; rw [Int.natCast_zero,Int.mul_zero,Int.neg_zero,Int.zero_mul]
  have he : a (n+1) = 0 := by
    have v := Wstep n n (Nat.le_refl _)
    have w (j : Nat) : W j j = 1 := by unfold W; rw [Nat.sub_self,Int.pow_zero,diagonal,Int.one_mul]
    rw [w,w] at v
    have t : -4*W n (n+1) = 0 := by
      apply (Int.add_left_inj 1).mp
      rw [Int.zero_add,v.symm]
    unfold a z
    rw [← Int.neg_mul,Int.mul_comm (-4),Int.mul_assoc (↑(n+1):Int),← Int.mul_assoc (-4),t,
        Int.zero_mul,Int.mul_zero]
  have k : terms (fun i => (↑(i+1):Int)*(W (n+1) (i+1)*(central (i+1)*f (i+1)))) n =
      terms a n + terms b n := by
    rw [← swapShift a n ha he,← termsAdd]
    apply termsEq
    intro i hi
    unfold a z b rate
    rw [Wstep _ _ hi,Int.add_mul,Int.mul_add,Int.mul_left_comm (↑(i+1):Int) (W n i),
      ← Int.mul_assoc (↑(i+1):Int) (central (i+1)),centralStep,Int.mul_assoc (4*↑i+2),
      ← Int.neg_mul]
    ac_rfl
  unfold F
  rw [weighted,k,← termsAdd,← termsAdd,termsMul,← termsAdd]
  apply termsEq
  intro i hi
  unfold a b z deriv rate diff
  rw [← Int.mul_assoc _ (W (n+1) i),coeffL _ _ hi,Int.mul_assoc,Int.natCast_succ]
  rw [Int.mul_left_comm (W n i) (4*↑i+2),Int.mul_left_comm (central i) (4*↑i+2),
    Int.mul_left_comm (W n i) (4*↑i+2),← Int.mul_assoc (W n i) (central i),
    ← Int.mul_assoc (W n i) (central i),← Int.mul_assoc (W n i) (central i),Int.mul_sub]
  exact arrangeL _ _ _ _

def alt (n : Nat) := (-1:Int)^n * central n
def G (g : Nat → Int) (n : Nat) := terms (fun i => alt (n-i)*(central i*g i)) n
def next (g : Nat → Int) (i : Nat) := rate i*g (i+1) + 4*↑i*g i

theorem altStep (i : Nat) : (↑(i+1):Int) * alt (i+1) = -rate i * alt i := by
  unfold alt rate
  rw [Int.pow_succ,Int.mul_neg_one,Int.neg_mul,Int.mul_neg,Int.mul_left_comm,
      centralStep,Int.neg_mul,Int.mul_left_comm _ ((-1:Int)^i)]

private theorem arrangeG (n i : Nat) (h : i ≤ n) : -rate (n-i) = -rate n + 4*(i:Int) := by
  unfold rate
  rw [Int.ofNat_sub h,Int.mul_sub,Int.sub_eq_add_neg,Int.add_right_comm,Int.neg_add,Int.neg_neg]

theorem Gstep (g : Nat → Int) (n : Nat) :
    (↑(n+1):Int)*G g (n+1) = -rate n * G g n + G (next g) n := by
  unfold G
  rw [weighted,← termsAdd,termsMul,← termsAdd]
  apply termsEq
  intro i hi
  rw [Nat.succ_sub_succ,Nat.succ_sub hi,← Int.ofNat_sub (Nat.le.step hi),Nat.succ_sub hi,
      ← Int.mul_assoc,altStep,arrangeG _ _ hi,Int.add_mul,Int.add_mul,
      Int.mul_left_comm (↑(i+1):Int),← Int.mul_assoc (↑(i+1):Int),centralStep]
  unfold next rate
  rw [Int.mul_add (central i),Int.mul_add (alt _)]
  ac_rfl
end Bala
#print axioms Bala.termsStep
#print axioms Bala.termsZero
#print axioms Bala.termsAdd
#print axioms Bala.termsMul
#print axioms Bala.binStep
#print axioms Bala.centralStep
#print axioms Bala.chooseStep
#print axioms Bala.choosePascal
#print axioms Bala.Wstep
#print axioms Bala.Fstep
#print axioms Bala.altStep
#print axioms Bala.Gstep
#print axioms Bala.termsShift
#print axioms Bala.weighted
#print axioms Bala.swapShift
#print axioms Bala.coeffL
#print axioms Bala.arrangeL
#print axioms Bala.arrangeG
