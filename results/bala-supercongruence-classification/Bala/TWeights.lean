module

public import Bala.TScale

@[expose] public section

namespace Bala
section
variable {q j a b c d u v t : Int}
theorem weightDiffT (ha : Mod q a (t*j)) (hb : Mod q b (-j))
    (hc : Mod q (-t*c) d) (hd : Mod q v d)
    (hw : q*q ∣ u*(j*j)) (hu : q ∣ j*u) {w : Int} (hw' : q*q ∣ w)
    (h : v*w = a*b*c*u) :
    cube q ∣ j*d*(w-u*(j*j)) := by
  have hh := hc.scale hw
  rw [Int.mul_comm (u*_ : Int),Int.mul_comm (u*_ : Int)] at hh
  rw [show u*(j*j) = j*(j*u) by ac_rfl] at hw
  have e := (factorChange ha hb hw hu).left c
  rw [show c*(a*b*(j*u)) = j*(a*b*c*u) by ac_rfl,← h,
    show c*(t*j*(-j)*(j*u)) = j*((-t*c)*(u*(j*j))) by simp only [Int.mul_neg,Int.neg_mul]; ac_rfl] at e
  have f := hd.scale hw'
  rw [Int.mul_comm w,Int.mul_comm w d] at f
  have g := (f.symm.left j).trans (e.trans (hh.left j))
  unfold Mod at g
  rw [← Int.mul_sub,← Int.mul_sub,← Int.mul_assoc] at g
  exact g


end
theorem Trecurrence (M : Int) (i l : Nat) :
    (rate i-4*M)*weight (T M (i+1+l)) (i+1) =
      (M-2*i)*↑(l+1)*(2*i+1-M)*T M (i+1+l) i := by
  let X := M-↑(i+1+l)
  have e : rate i-4*M = -(4*X+rate l) := by
    have f : 4*(↑(i+1+l):Int) = rate i+rate l := by
      unfold rate
      rw [Int.natCast_add,Int.natCast_succ,Int.mul_add,Int.mul_add,Int.mul_one,show (4:Int)=2+2 by rfl]; ac_rfl
    unfold X
    rw [Int.mul_sub,f,← Int.sub_sub,Int.sub_add_cancel,Int.neg_sub]
  unfold weight T
  rw [Nat.add_sub_cancel_left,Nat.add_assoc i 1 l,Nat.add_sub_cancel_left,Nat.add_comm 1 l,show i+(l+1)=i+1+l by rw [Nat.add_assoc,Nat.add_comm 1 l],e]
  change -(4*X+rate l)*(g M (i+1)*H X l*(↑(i+1)*↑(i+1))) =
    (M-2*i)*↑(l+1)*(2*i+1-M)*(g M i*H X (l+1))
  rw [show 2*↑i+1-M = -(M-2*i-1) by rw [Int.sub_sub,Int.neg_sub]]
  calc
    _ = -(((4*X+rate l)*H X l)*(↑(i+1)*(↑(i+1)*g M (i+1)))) := by rw [Int.neg_mul]; ac_rfl
    _ = _ := by rw [← Hstep,gStep,Int.mul_neg,Int.neg_mul]; ac_rfl

theorem Tchange {p r N i : Nat} {M : Int} (l : Level p (p^(r+1)))
    (hn : p^(r+1) ∣ N) (hm : (↑(p^(r+1)):Int) ∣ M) (hi : i < N) :
    Change p (p^(r+1)*p^(r+1)*p^(r+1)) i (weight (T M N) (i+1)-weight (T M N) i) := by
  have a := Tcarry l hn hm (Nat.le_of_lt hi)
  have b := Tcarry l hn hm hi
  apply changeByRate l i (Int.dvd_sub b a)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  have e : (↑(i+1+k):Int)-i = ↑(k+1) := by
    rw [Nat.add_assoc,Nat.add_comm 1,Int.natCast_add i,Int.add_comm,Int.add_sub_cancel]
  have h1 := (Mod.zero hm).sub (Mod.refl _ (2*(i:Int)))
  have h2 := (Mod.zero (Int.ofNat_dvd.mpr hn)).sub (Mod.refl _ (i:Int))
  rw [Int.zero_sub,← Int.neg_mul] at h1
  rw [Int.zero_sub,e] at h2
  have h3 := (Mod.refl _ (rate i)).sub ((Mod.zero hm).left 4)
  rw [Int.mul_zero,Int.sub_zero] at h3
  have hc := ((Mod.refl _ (2*(i:Int)+1)).sub (Mod.zero hm)).left 2
  rw [Int.sub_zero,Int.mul_add 2 (2*↑i),← Int.mul_assoc,Int.mul_one] at hc
  have hu : (↑(p^(r+1)):Int) ∣ (i:Int)*T M (i+1+k) i := by
    unfold T g
    rw [← Int.mul_assoc,← Int.mul_assoc]
    exact Int.dvd_trans (Int.dvd_trans (twoCarry l hm i) (Int.dvd_mul_right _ _)) (Int.dvd_mul_right _ _)
  apply weightDiffT h1 h2 (c:=2*i+1-M) (by rw [Int.neg_neg]; exact hc) h3 a hu b
  exact Trecurrence M i k
end Bala
#print axioms Bala.Tchange
#print axioms Bala.weightDiffT
#print axioms Bala.Trecurrence
