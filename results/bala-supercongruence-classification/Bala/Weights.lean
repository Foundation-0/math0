module

public import Bala.Cuts

@[expose] public section

namespace Bala
variable {q j a b c d u v t : Int}

theorem Mod.sub (h : Mod q a b) (k : Mod q c d) : Mod q (a-c) (b-d) := by
  have z := h.add (k.left (-1))
  rw [Int.neg_one_mul,Int.neg_one_mul,← Int.sub_eq_add_neg,← Int.sub_eq_add_neg] at z
  exact z

theorem factorChange (ha : Mod q a (t*j)) (hb : Mod q b (-j))
    (hu : q*q ∣ j*u) (hu2 : q ∣ u) :
    Mod (q*q*q) (a*b*u) (t*j*(-j)*u) := by
  have vb : q*q ∣ b*u := by
    have e := hb.scale hu2
    rw [Int.mul_comm u,Int.mul_comm u (-j)] at e
    rw [Int.neg_mul] at e
    exact (e.trans (Mod.zero (Int.dvd_neg.mpr hu))).dvd
  have f := ha.scale vb
  have g := hb.scale (Int.dvd_trans hu (Int.dvd_mul_left t _))
  rw [show b*u*a = a*b*u by ac_rfl,show b*u*(t*j) = t*(j*u)*b by ac_rfl] at f
  rw [show t*(j*u)*(-j) = t*j*(-j)*u by ac_rfl] at g
  exact f.trans g

theorem weightDiff (ha : Mod q a (t*j)) (hb : Mod q b (-j))
    (hc : -t*c = d) (hd : Mod q v d)
    (hw : q*q ∣ u*(j*j)) (hu : q ∣ j*u) {w : Int} (hw' : q*q ∣ w)
    (h : v*w = a*b*c*u) :
    cube q ∣ j*d*(w-u*(j*j)) := by
  rw [show u*(j*j) = j*(j*u) by ac_rfl] at hw
  have e := (factorChange ha hb hw hu).left c
  rw [show c*(a*b*(j*u)) = j*(a*b*c*u) by ac_rfl,← h,
    show c*(t*j*(-j)*(j*u)) = j*(d*(u*(j*j))) by rw [← hc]; simp only [Int.mul_neg,Int.neg_mul]; ac_rfl] at e
  have f := hd.scale hw'
  rw [Int.mul_comm w,Int.mul_comm w d] at f
  have g := (f.symm.left j).trans e
  unfold Mod at g
  rw [← Int.mul_sub,← Int.mul_sub,← Int.mul_assoc] at g
  exact g

theorem Uchange {p r N i : Nat} {M : Int} (l : Level p (p^(r+1)))
    (hn : p^(r+1) ∣ N) (hm : (↑(p^(r+1)):Int) ∣ M) (hi : i < N) :
    Change p (p^(r+1)*p^(r+1)*p^(r+1)) i (weight (U M N) (i+1)-weight (U M N) i) := by
  have a := Ucarry (Int.ofNat_dvd.mpr hn) hm (Nat.le_of_lt hi)
  have b := Ucarry (Int.ofNat_dvd.mpr hn) hm hi
  apply changeByRate l i (Int.dvd_sub b a)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  have e : (↑(i+1+k):Int)-i = ↑(k+1) := by
    rw [Nat.add_assoc,Nat.add_comm 1,Int.natCast_add i,Int.add_comm,Int.add_sub_cancel]
  have h1 := (Mod.zero hm).sub (Mod.refl _ (i:Int))
  have h2 := (Mod.zero (Int.ofNat_dvd.mpr hn)).sub (Mod.refl _ (i:Int))
  rw [Int.zero_sub,← Int.neg_one_mul] at h1
  rw [Int.zero_sub,e] at h2
  have h3 : Mod (↑(p^(r+1)):Int) (-rate k) (rate i) := by
    have m := (Mod.zero (Int.ofNat_dvd.mpr hn)).left 4
    rw [Int.mul_zero,show (4:Int)*↑(i+1+k) = rate i + rate k by
      unfold rate
      rw [Int.natCast_add,Int.natCast_succ,Int.mul_add,Int.mul_add,Int.mul_one,show (4:Int)=2+2 by rfl]; ac_rfl] at m
    have z := m.symm.sub (Mod.refl _ (rate k))
    rw [Int.zero_sub,Int.add_sub_cancel] at z
    exact z
  have hu : (↑(p^(r+1)):Int) ∣ (i:Int)*U M (i+1+k) i := by
    have z : (↑(p^(r+1)):Int) ∣ (i:Int)*choose M i := by
      cases i with
      | zero => rw [Int.natCast_zero,Int.zero_mul]; exact Int.dvd_zero _
      | succ i => rw [chooseIndex]; exact Int.dvd_trans hm (Int.dvd_mul_right _ _)
    unfold U
    rw [Int.mul_left_comm,Int.mul_left_comm (i:Int)]
    exact Int.dvd_trans (Int.dvd_trans z (Int.dvd_mul_left _ _)) (Int.dvd_mul_left _ _)
  apply weightDiff h1 h2 (c:=rate i) (by rw [Int.neg_neg,Int.one_mul]) h3 a hu b
  rw [Urecurrence,Int.mul_right_comm (M-i)]
end Bala
#print axioms Bala.Mod.sub
#print axioms Bala.factorChange
#print axioms Bala.weightDiff
#print axioms Bala.Uchange
