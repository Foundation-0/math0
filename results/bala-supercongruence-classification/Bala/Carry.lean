module

public import BalaUniversal

@[expose] public section

namespace Bala

theorem chooseIndex (M : Int) (j : Nat) :
    (↑(j+1):Int)*choose M (j+1) = M*choose (M-1) j := by
  unfold choose
  rw [Int.natCast_succ,Int.add_comm (j:Int),← Int.sub_sub,Int.add_comm 1 (j:Int)]
  have h := binStep (M-1-j) j
  rw [Int.natCast_succ,← Int.add_assoc,Int.sub_add_cancel,Int.sub_add_cancel] at h
  exact h

theorem centralDiv (i j : Nat) :
    choose (↑(i+j):Int) i ∣ central i * central j := by
  induction j generalizing i with
  | zero =>
    rw [Nat.add_zero,diagonal]
    exact Int.one_dvd _
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih i
    obtain ⟨b,hb⟩ := ih (i+1)
    rw [Nat.succ_add,Nat.add_succ] at hb
    refine ⟨4*a-b,?_⟩
    have hc : (↑(i+j+1):Int)*choose (↑(i+j):Int) i =
        ↑(i+1)*choose (↑(i+j+1):Int) (i+1) := by
      rw [chooseIndex,Int.natCast_succ (i+j),Int.add_sub_cancel]
    have hd := chooseStep (i+j) i
    rw [show (↑(i+j+1):Int)-i = ↑(j+1) by
      rw [Nat.add_assoc,Int.natCast_add i,Int.add_comm,Int.add_sub_cancel]] at hd
    have e : (↑(i+j+1):Int)*4 - (4*i+2) = 4*j+2 := by
      rw [Int.natCast_succ,Int.natCast_add,Int.mul_comm,Int.mul_add,Int.mul_add,Int.mul_one,
        show (4:Int) = 2+2 by rfl]
      apply Int.sub_eq_iff_eq_add.mpr
      ac_rfl
    apply Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero j))
    calc
      _ = (4*↑j+2)*(central i*central j) := by
        rw [Int.mul_left_comm,centralStep]; ac_rfl
      _ = (↑(i+j+1):Int)*4*(central i*central j) -
          (↑(i+1):Int)*(central (i+1)*central j) := by
        rw [← e,Int.sub_mul,← Int.mul_assoc (↑(i+1):Int),centralStep,Int.mul_assoc (4*↑i+2)]
      _ = _ := by
        rw [ha,hb,← Int.mul_assoc (↑(i+1):Int),← hc,← Int.mul_assoc (↑(j+1):Int),← Nat.add_assoc,hd,Int.mul_sub]
        apply congrArg (· - _); ac_rfl

theorem jointCarry (i j : Nat) : (↑(i+j):Int) ∣ (i:Int)*(central i * central j) := by
  obtain ⟨x,hx⟩ := centralDiv i j
  rw [hx,← Int.mul_assoc]
  cases i with
  | zero => rw [Int.natCast_zero,Int.zero_mul,Int.zero_mul]; exact Int.dvd_zero _
  | succ i => rw [chooseIndex,Int.mul_assoc]; exact Int.dvd_mul_right _ _

theorem Ucarry {n j : Nat} {q M : Int} (hn : q ∣ n) (hm : q ∣ M) (h : j ≤ n) :
    q*q ∣ weight (U M n) j := by
  have c := jointCarry j (n-j)
  rw [Nat.add_sub_of_le h] at c
  have d : q ∣ (j:Int)*choose M j := by
    cases j with
    | zero => rw [Int.natCast_zero,Int.zero_mul]; exact Int.dvd_zero _
    | succ i => rw [chooseIndex]; exact Int.dvd_trans hm (Int.dvd_mul_right _ _)
  unfold weight U alt
  rw [show (-1:Int)^(n-j)*central (n-j)*(central j*choose M j)*(↑j*↑j) =
    (-1:Int)^(n-j)*((↑j*(central j*central (n-j)))*(↑j*choose M j)) by ac_rfl]
  exact Int.dvd_trans (Int.mul_dvd_mul (Int.dvd_trans hn c) d) (Int.dvd_mul_left _ _)
end Bala
#print axioms Bala.chooseIndex
#print axioms Bala.centralDiv
#print axioms Bala.jointCarry
#print axioms Bala.Ucarry
