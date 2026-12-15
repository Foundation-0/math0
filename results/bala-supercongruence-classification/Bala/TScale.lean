module

public import Bala.HScale

@[expose] public section

namespace Bala
variable {p Q d i j r n : Nat} {X M : Int}

theorem deepShift (L : Level p Q) (l : Level p d) (hd : d ∣ Q)
    (hj : d ∣ j) (hx : (Q:Int) ∣ X) :
    Mod (precMod Q d) (strip p X j) (S p j) := by
  apply relativeStrip L l hj (Int.dvd_mul_right _ _) _
    (Int.dvd_trans (Int.ofNat_dvd.mpr L.divides) hx) (precDvd hd)
  rw [Int.mul_comm X]
  exact Int.mul_dvd_mul (Int.dvd_add (Int.dvd_trans (Int.ofNat_dvd.mpr hd) hx)
    (Int.ofNat_dvd.mpr hj)) hx

theorem Hjoint (L : Level p Q) (l : Level p d) (hd : d ∣ Q)
    (hi : d ∣ p*i) (hj : d ∣ p*j) (hn : Q ∣ p*i+p*j)
    (hx : (Q:Int) ∣ p*X) (nz : bin X j ≠ 0) :
    Ratio Q d (central (p*i)*H (p*X) (p*j)) (central i*H X j) := by
  have a := jointStrip L l hd hi hj hn
  have b := jointStrip L l hd (Nat.dvd_add hi hi) (Nat.dvd_add hj hj)
    (show Q ∣ p*i+p*i+(p*j+p*j) by
      rw [show p*i+p*i+(p*j+p*j)=p*i+p*j+(p*i+p*j) by ac_rfl]
      exact Nat.dvd_add hn hn)
  rw [show p*i+p*i+(p*j+p*j)=p*i+p*j+(p*i+p*j) by ac_rfl] at b
  have c := jointStrip L l hd (Nat.dvd_trans hd hn) (Nat.dvd_trans hd hn) (Nat.dvd_add hn hn)
  have u := stripUnit L (p*i)
  have v := stripUnit L (p*j)
  have e := deepShift L l hd hj hx
  have f := deepShift L l hd (Nat.dvd_add hj hj) (Int.dvd_trans hx (Int.dvd_mul_left 2 _))
  rw [← Nat.two_mul] at f
  refine ⟨_,S p (p*i+p*i)*strip p (2*(p*X)) (2*(p*j)),
    (u.mul u).mul ((stripXUnit L X (p*j)).mul v),?_,?_⟩
  · have t := ((a.mul a).symm.trans c.symm).trans b
    rw [← Nat.two_mul (p*j)] at t
    refine Mod.trans ((Mod.refl _ _).mul (e.mul (Mod.refl _ _))) ?_
    apply Mod.trans _ ((Mod.refl _ _).mul f.symm)
    change Mod _ (S p (p*i)*S p (p*i)*(S p (p*j)*S p (p*j))) _
    rw [show S p (p*i)*S p (p*i)*(S p (p*j)*S p (p*j)) =
      S p (p*i)*S p (p*j)*(S p (p*i)*S p (p*j)) by ac_rfl]
    exact t
  · calc
      _ = ((S p (p*i)*S p (p*i))*central (p*i))*((strip p (p*X) (p*j)*S p (p*j))*H (p*X) (p*j)) := by unfold S; ac_rfl
      _ = _ := by rw [centralExact L i,HscaleExact L j nz]; ac_rfl

theorem twoCarry (L : Level p Q) (hm : (Q:Int) ∣ M) (i : Nat) :
    (Q:Int) ∣ (i:Int)*choose M (2*i) := by
  apply (L.units 2 (small L.big (by decide) (by decide))).drop
  rw [← Int.mul_assoc,← Int.natCast_mul]
  cases h : 2*i with
  | zero => rw [Int.natCast_zero,Int.zero_mul]; exact Int.dvd_zero _
  | succ j => rw [chooseIndex]; exact Int.dvd_trans hm (Int.dvd_mul_right _ _)

theorem Tcarry (L : Level p Q) (hn : Q ∣ n) (hm : (Q:Int) ∣ M) (hi : i ≤ n) :
    (Q:Int)*Q ∣ weight (T M n) i := by
  have a := Hcarry (j:=i) (l:=n-i) (q:=Q) (by rw [Nat.add_sub_of_le hi]; exact Int.ofNat_dvd.mpr hn)
    (Int.dvd_sub hm (Int.ofNat_dvd.mpr hn))
  unfold weight T g
  have b := Int.mul_dvd_mul (twoCarry L hm i) a
  rw [show (i:Int)*choose M (2*i)*(↑i*(central i*H (M-n) (n-i))) =
    choose M (2*i)*central i*H (M-n) (n-i)*(↑i*↑i) by ac_rfl] at b
  exact b

theorem scaleT (L : Level p (p^(r+1))) (hn : p^r ∣ n) (hm : (↑(p^r):Int) ∣ M)
    (nz : bin (M-n) (n-i) ≠ 0) (hi : i ≤ n) :
    Mod (cube ↑(p^(r+1))) (T (p*M) (p*n) (p*i)) (T M n i) := by
  have hw : (↑(p^r):Int)*↑(p^r) ∣ weight (T M n) i := by
    cases r with
    | zero => rw [Nat.pow_zero,Int.natCast_one,Int.one_mul]; exact Int.one_dvd _
    | succ r => exact Tcarry (level L.prime L.big r) hn hm hi
  apply closeIndex L hw
  intro d l hd hj
  have hN : p^(r+1) ∣ p*n := by rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) hn
  have hM : (↑(p^(r+1)):Int) ∣ p*M := by
    rw [Nat.pow_succ,Nat.mul_comm,Int.natCast_mul]
    exact Int.mul_dvd_mul (Int.dvd_refl _) hm
  have hk : d ∣ p*(n-i) := by rw [Nat.mul_sub]; exact Nat.dvd_sub (Nat.dvd_trans hd hN) hj
  have hx : (↑(p^(r+1)):Int) ∣ p*(M-n) := by
    rw [Int.mul_sub,← Int.natCast_mul]
    exact Int.dvd_sub hM (Int.ofNat_dvd.mpr hN)
  have ha := Hjoint L l hd hj hk (by rw [← Nat.mul_add,Nat.add_sub_of_le hi]; exact hN) hx nz
  have hj2 : d ∣ p*(2*i) := by rw [Nat.mul_left_comm]; exact Nat.dvd_trans hj (Nat.dvd_mul_left _ _)
  unfold T g
  rw [← Nat.mul_sub,Int.natCast_mul,← Int.mul_sub,Nat.mul_left_comm 2 p,Int.mul_assoc,Int.mul_assoc]
  exact (chooseRatio L l hd hj2 hM).mul ha
end Bala
#print axioms Bala.scaleT
#print axioms Bala.deepShift
#print axioms Bala.Hjoint
#print axioms Bala.twoCarry
#print axioms Bala.Tcarry
