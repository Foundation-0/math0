module

public import Bala.Block

@[expose] public section

namespace Bala

def rise (x : Int) := prod (fun i => x+i)
abbrev fac := rise 0
/-- The generalized binomial (x+n choose n), with x signed. -/
def bin (x : Int) (n : Nat) := rise x n / fac n
def choose (x : Int) (n : Nat) := bin (x-n) n
def central (n : Nat) := bin n n

theorem facStep (n : Nat) : fac (n+1) = fac n * ↑(n+1) := by
  change fac n * (0+↑(n+1)) = _
  rw [Int.zero_add]
theorem facNZ (n : Nat) : fac n ≠ 0 := by
  induction n with
  | zero => exact Int.one_ne_zero
  | succ n ih =>
    rw [facStep]
    exact Int.mul_ne_zero ih (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero _))
theorem riseHead (x : Int) (n : Nat) : rise (x-1) (n+1) = x*rise x n := by
  induction n with
  | zero =>
    change 1*(x-1+1) = x*1
    rw [Int.sub_add_cancel,Int.one_mul,Int.mul_one]
  | succ n ih =>
    change rise (x-1) (n+1) * (x-1+↑(n+1+1)) = x*(rise x n * (x+↑(n+1)))
    rw [ih,Int.natCast_succ (n+1),Int.add_comm (↑(n+1):Int),← Int.add_assoc,
        Int.sub_add_cancel,Int.mul_assoc]
theorem riseDiff (x : Int) (n : Nat) :
    rise x (n+1) - rise (x-1) (n+1) = rise x n * ↑(n+1) := by
  rw [riseHead,Int.mul_comm x]
  change rise x n * (x+↑(n+1)) - _ = _
  rw [← Int.mul_sub,Int.add_comm x,Int.add_sub_cancel]

theorem integral (x : Int) (n : Nat) : fac n ∣ rise x n := by
  induction n generalizing x with
  | zero => exact Int.dvd_refl 1
  | succ n ih =>
    have diff (a : Int) : fac (n+1) ∣ rise a (n+1) - rise (a-1) (n+1) := by
      rw [riseDiff,facStep]
      exact Int.mul_dvd_mul (ih a) (Int.dvd_refl _)
    have down (a : Int) (ha : fac (n+1) ∣ rise a (n+1)) :
        fac (n+1) ∣ rise (a-1) (n+1) := by
      have h := Int.dvd_sub ha (diff a)
      rw [Int.sub_sub_self] at h
      exact h
    cases x with
    | ofNat k =>
      induction k with
      | zero => exact Int.dvd_refl _
      | succ k hk =>
        have h := diff ((k:Int)+1)
        rw [Int.add_sub_cancel] at h
        have r := Int.dvd_add h hk
        rw [Int.ofNat_eq_natCast,Int.sub_add_cancel] at r
        exact r
    | negSucc k =>
      induction k with
      | zero => exact down 0 (Int.dvd_refl _)
      | succ k hk =>
        rw [← Int.negSucc_sub_one]
        exact down _ hk

theorem exactBin (x : Int) (n : Nat) : fac n * bin x n = rise x n :=
  Int.mul_ediv_cancel' (integral _ _)
theorem zeroBin (n : Nat) : bin 0 n = 1 := by
  apply Int.eq_of_mul_eq_mul_left (facNZ n)
  rw [exactBin,Int.mul_one]
theorem diagonal (n : Nat) : choose n n = 1 := by
  unfold choose
  rw [Int.sub_self,zeroBin]
theorem pascal (x : Int) (n : Nat) : bin x (n+1)-bin (x-1) (n+1) = bin x n := by
  apply Int.eq_of_mul_eq_mul_left (facNZ (n+1))
  rw [Int.mul_sub,exactBin,exactBin,riseDiff,facStep,Int.mul_right_comm (fac n),exactBin]

def marked (p : Nat) (x : Int) (i : Nat) : Int := if p ∣ i then x+i else 1
variable {p q : Nat} {x : Int}

private theorem marksOne (p n : Nat) (x : Int) (k : Nat) (hk : k < p) :
    prod (fun i => marked p x (p*n+i)) k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hn : ¬ p ∣ p*n+(k+1) := by
      intro h
      have t := (Nat.dvd_add_iff_right (Nat.dvd_mul_right p n)).mpr h
      exact Nat.succ_ne_zero k (Nat.eq_zero_of_dvd_of_lt t hk)
    change prod _ k * marked p x (p*n+(k+1)) = 1
    rw [ih (Nat.lt_trans (Nat.lt_succ_self _) hk)]
    unfold marked
    rw [ite_eq_right hn,Int.one_mul]

theorem marksBlock (hp : 0 < p) (n : Nat) (x : Int) :
    prod (fun i => marked p (p*x) (p*n+i)) p = (p:Int)*(x+↑(n+1)) := by
  cases p with
  | zero => exact False.elim (Nat.lt_irrefl _ hp)
  | succ p =>
    change prod _ p * marked _ _ ((p+1)*n+(p+1)) = _
    rw [marksOne _ _ _ p (Nat.lt_succ_self _),Int.one_mul,← Nat.mul_succ]
    unfold marked
    rw [ite_eq_left (Nat.dvd_mul_right _ _), Int.natCast_mul,Int.mul_add]

theorem marksAll (hp : 0 < p) (n : Nat) (x : Int) :
    prod (marked p (p*x)) (p*n) = (p:Int)^n * rise x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    have mb := marksBlock hp n x
    unfold prod at ih mb ⊢
    rw [append times,ih,mb,Int.pow_succ]
    change _ = _ * (rise x n * (x+↑(n+1)))
    ac_rfl

theorem splitRise (hp : 0 < p) (n : Nat) (x : Int) :
    rise (p*x) (p*n) = strip p (p*x) (p*n) * ((p:Int)^n * rise x n) := by
  rw [← marksAll hp]
  unfold strip rise prod
  rw [joinFold times]
  apply foldEq
  intro i _ _
  unfold piece marked
  by_cases h : p ∣ i
  · rw [ite_eq_left h,ite_eq_left h,Int.one_mul]
  · rw [ite_eq_right h,ite_eq_right h,Int.mul_one]

theorem scaleExact (hp : 0 < p) (n : Nat) (x : Int) :
    strip p 0 (p*n) * bin (p*x) (p*n) = strip p (p*x) (p*n) * bin x n := by
  have h0 := splitRise hp n 0
  rw [Int.mul_zero] at h0
  have e := exactBin (p*x) (p*n)
  unfold fac at e
  rw [h0,splitRise hp n x,← exactBin x n] at e
  apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero
    (Int.pow_ne_zero (m:=n) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hp))) (facNZ n))
  calc
    _ = strip p 0 (p*n)*((p:Int)^n*rise 0 n)*bin (p*x) (p*n) := by unfold fac; ac_rfl
    _ = _ := e.trans (by ac_rfl)

/-- Simultaneous scaling, including zero and negative upper parameters. -/
theorem jacobsthal (l : Level p q) {n : Nat} (hn : q ∣ p*n) (hx : (q:Int) ∣ p*x) :
    Mod (cube q) (bin (p*x) (p*n)) (bin x n) := by
  apply (stripUnit l (p*n)).cancel
  rw [scaleExact (Nat.lt_of_lt_of_le (by decide) l.big)]
  exact (blocks l hn hx).right _
end Bala
#print axioms Bala.facStep
#print axioms Bala.facNZ
#print axioms Bala.riseHead
#print axioms Bala.riseDiff
#print axioms Bala.integral
#print axioms Bala.exactBin
#print axioms Bala.zeroBin
#print axioms Bala.diagonal
#print axioms Bala.pascal
#print axioms Bala.marksBlock
#print axioms Bala.marksAll
#print axioms Bala.splitRise
#print axioms Bala.scaleExact
#print axioms Bala.jacobsthal
#print axioms Bala.marksOne
