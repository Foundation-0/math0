module

public import Bala.One

@[expose] public section

namespace Bala
theorem shiftTerms (f : Nat → Int) (n : Nat) (h : f 0 = 0) :
    terms f (n+1) = terms (fun i => f (i+1)) n := by
  induction n with
  | zero => rw [termsStep,termsZero,h,Int.zero_add,termsZero]
  | succ n ih => rw [termsStep,ih,termsStep (fun i => f (i+1))]
theorem splitWeighted (f : Nat → Int) (n : Nat) :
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
  rw [v,termsAdd,termsStep a,shiftTerms b n (Int.zero_mul _)]
  have z : a (n+1) = 0 := by unfold a; rw [Int.sub_self,Int.zero_mul]
  rw [z,Int.add_zero]


def coeff (X : Int) (k : Nat) := (4:Int)^k * bin (X-1) k
def H (X : Int) (l : Nat) := terms (fun k => central (l-k) * coeff X k) l

theorem coeffStep (X : Int) (k : Nat) :
    (↑(k+1):Int)*coeff X (k+1) = 4*(X+k)*coeff X k := by
  unfold coeff
  rw [Int.mul_left_comm,binStep,Int.natCast_succ,Int.add_comm (k:Int),← Int.add_assoc,
    Int.sub_add_cancel,Int.pow_succ]
  ac_rfl

theorem Hstep (X : Int) (l : Nat) :
    (↑(l+1):Int)*H X (l+1) = (4*X+rate l)*H X l := by
  unfold H
  rw [splitWeighted,← termsAdd,termsMul]
  apply termsEq
  intro k hk
  rw [Nat.succ_sub_succ,← Int.ofNat_sub (Nat.le.step hk),Nat.succ_sub hk,
    ← Int.mul_assoc,centralStep,Int.mul_left_comm (↑(k+1):Int),coeffStep,
    Int.mul_left_comm (central _),Int.mul_assoc,← Int.add_mul]
  apply congrArg (· * _)
  unfold rate
  rw [Int.ofNat_sub hk,Int.mul_sub,Int.mul_add,Int.add_right_comm,Int.add_comm (4*X),
    ← Int.add_assoc,Int.sub_add_cancel]
  ac_rfl

theorem Hzero (X : Int) : H X 0 = 1 := by
  unfold H
  rw [termsZero]; rfl

theorem Hshift (X : Int) (l : Nat) :
    H (X+1) (l+1) = H X (l+1) + 4*H (X+1) l := by
  let f (k : Nat) := central (l+1-k) * (coeff (X+1) k - coeff X k)
  have hf : f 0 = 0 := by
    unfold f
    rw [show coeff (X+1) 0 = coeff X 0 by rfl,Int.sub_self,Int.mul_zero]
  have h : terms f (l+1) = 4*H (X+1) l := by
    unfold H
    rw [shiftTerms _ _ hf,termsMul]
    apply termsEq
    intro k _
    unfold f coeff
    rw [Nat.succ_sub_succ,Int.add_sub_cancel,← Int.mul_sub,pascal,Int.pow_succ]
    ac_rfl
  unfold H at *
  rw [← h,← termsAdd]
  apply termsEq
  intro i _
  unfold f
  rw [← Int.mul_add,Int.add_comm (coeff X i),Int.sub_add_cancel]

theorem Hcarry {q X : Int} {j l : Nat} (hn : q ∣ (↑(j+l):Int)) (hx : q ∣ X) :
    q ∣ (j:Int)*(central j*H X l) := by
  unfold H
  rw [termsMul,termsMul]
  apply Mod.dvd
  have aux (k) (hk : k ≤ l) :
      Mod q ((j:Int)*(central j*(central (l-k)*coeff X k))) 0 := by
    obtain ⟨a,ha⟩ := jointCarry j (l-k)
    have b : q ∣ (k:Int)*coeff X k := by
      cases k with
      | zero => rw [Int.natCast_zero,Int.zero_mul]; exact Int.dvd_zero _
      | succ k =>
        unfold coeff
        have e : (↑(k+1):Int)*bin (X-1) (k+1) = X*bin X k := by
          apply Int.eq_of_mul_eq_mul_left (facNZ k)
          rw [← Int.mul_assoc,← facStep,exactBin,Int.mul_left_comm (fac k),exactBin,riseHead]
        rw [Int.mul_left_comm,e,← Int.mul_assoc]
        exact Int.dvd_trans (Int.dvd_trans hx (Int.dvd_mul_left _ _)) (Int.dvd_mul_right _ _)
    have c : q ∣ ↑(j+(l-k))*coeff X k := by
      rw [← Nat.add_sub_assoc hk,Int.ofNat_sub (Nat.le_trans hk (Nat.le_add_left _ _)),Int.sub_mul]
      exact Int.dvd_sub (Int.dvd_trans hn (Int.dvd_mul_right _ _)) b
    rw [show (j:Int)*(central j*(central (l-k)*coeff X k)) =
      ↑j*(central j*central (l-k))*coeff X k by ac_rfl,ha,Int.mul_right_comm]
    exact Mod.zero (Int.dvd_trans c (Int.dvd_mul_right _ _))
  have z : sum (fun _ => 0) l = 0 := by
    suffices ∀ n, sum (fun _ => 0) n = 0 from this l
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (Int.add_zero _).trans ih
  have w := (aux 0 (Nat.zero_le _)).add (sumMod (n:=l) (fun i _ hi => aux i hi))
  rw [z,Int.add_zero] at w
  exact w
end Bala
#print axioms Bala.shiftTerms
#print axioms Bala.splitWeighted
#print axioms Bala.coeffStep
#print axioms Bala.Hstep
#print axioms Bala.Hzero
#print axioms Bala.Hshift
#print axioms Bala.Hcarry
