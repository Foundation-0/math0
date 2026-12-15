module

public import Bala.Relative

@[expose] public section

namespace Bala
abbrev precMod (Q d : Nat) : Int := (d:Int)*Q*d
def Ratio (Q d : Nat) (x y : Int) :=
  ∃ a b, UnitMod (cube Q) a ∧ Mod (precMod Q d) a b ∧ a*x = b*y

variable {p Q d i j n k : Nat} {x y a b : Int}

theorem Ratio.mul (u : Ratio Q d x y) (v : Ratio Q d a b) : Ratio Q d (x*a) (y*b) := by
  obtain ⟨c,e,hc,h,e1⟩ := u
  obtain ⟨f,g,hf,t,e2⟩ := v
  refine ⟨c*f,e*g,hc.mul hf,h.mul t,?_⟩
  rw [show c*f*(x*a)=c*x*(f*a) by ac_rfl,e1,e2]
  ac_rfl

theorem Ratio.left (u : Ratio Q d x y) (a : Int) : Ratio Q d (a*x) (a*y) := by
  obtain ⟨c,e,hc,h,e1⟩ := u
  exact ⟨c,e,hc,h,by rw [Int.mul_left_comm,e1,Int.mul_left_comm]⟩

theorem precDvd (hd : d ∣ Q) : precMod Q d ∣ cube Q :=
  Int.mul_dvd_mul (Int.mul_dvd_mul (Int.ofNat_dvd.mpr hd) (Int.dvd_refl _)) (Int.ofNat_dvd.mpr hd)

theorem Ratio.close (h : Ratio Q d x y) (e : Q = d*k) (hy : (k:Int)*k ∣ y) :
    Mod (cube Q) x y := by
  obtain ⟨a,b,u,v,z⟩ := h
  apply u.cancel
  rw [z,Int.mul_comm b,Int.mul_comm a]
  have t := v.symm.scale hy
  rw [show (k:Int)*k*precMod Q d = cube Q by
    unfold precMod cube
    rw [e,Int.natCast_mul]; ac_rfl] at t
  exact t

theorem chooseRatio (L : Level p Q) (l : Level p d) (hd : d ∣ Q)
    (hi : d ∣ p*i) (hx : (Q:Int) ∣ p*x) :
    Ratio Q d (choose (p*x) (p*i)) (choose x i) := by
  unfold choose
  rw [Int.natCast_mul,← Int.mul_sub]
  refine ⟨_,_,stripUnit L _,?_,scaleExact (Nat.lt_of_lt_of_le (by decide) L.big) i (x-i)⟩
  apply Mod.symm
  apply relativeStrip L l hi (Int.dvd_mul_right _ _) _ (Int.dvd_mul_right _ _) (precDvd hd)
  rw [Int.mul_sub,Int.natCast_mul,Int.sub_add_cancel]
  exact Int.mul_dvd_mul (Int.dvd_sub (Int.dvd_trans (Int.ofNat_dvd.mpr hd) hx)
    (by rw [← Int.natCast_mul]; exact Int.ofNat_dvd.mpr hi)) hx

abbrev S (p n : Nat) := strip p 0 n

theorem jointStrip (L : Level p Q) (l : Level p d) (hd : d ∣ Q)
    (hi : d ∣ i) (hj : d ∣ j) (hn : Q ∣ i+j) :
    Mod (precMod Q d) (S p (i+j)) (S p i*S p j) := by
  unfold S
  rw [stripAdd _ (Nat.dvd_trans l.divides hi),Int.zero_add]
  apply Mod.left
  apply relativeStrip L l hj (Int.dvd_mul_right _ _) _ (Int.ofNat_dvd.mpr (Nat.dvd_trans l.divides hi)) (precDvd hd)
  rw [← Int.natCast_add]
  exact Int.mul_dvd_mul (Int.ofNat_dvd.mpr hi) (Int.ofNat_dvd.mpr hn)

theorem centralExact (L : Level p Q) (i : Nat) :
    (S p (p*i)*S p (p*i))*central (p*i) = S p (p*i+p*i)*central i := by
  unfold S central
  rw [stripAdd _ (Nat.dvd_mul_right p i),Int.zero_add,Int.natCast_mul,Int.mul_assoc,
    scaleExact (Nat.lt_of_lt_of_le (by decide) L.big),Int.mul_assoc]

theorem jointRatio (L : Level p Q) (l : Level p d) (hd : d ∣ Q)
    (hi : d ∣ p*i) (hj : d ∣ p*j) (hn : Q ∣ p*i+p*j) :
    Ratio Q d (central (p*i)*central (p*j)) (central i*central j) := by
  have a := jointStrip L l hd hi hj hn
  have b := jointStrip L l hd (Nat.dvd_add hi hi) (Nat.dvd_add hj hj)
    (show Q ∣ p*i+p*i+(p*j+p*j) by
      rw [show p*i+p*i+(p*j+p*j)=p*i+p*j+(p*i+p*j) by ac_rfl]
      exact Nat.dvd_add hn hn)
  rw [show p*i+p*i+(p*j+p*j)=p*i+p*j+(p*i+p*j) by ac_rfl] at b
  have c := jointStrip L l hd (Nat.dvd_trans hd hn) (Nat.dvd_trans hd hn) (Nat.dvd_add hn hn)
  have u := stripUnit L (p*i)
  have v := stripUnit L (p*j)
  refine ⟨_,S p (p*i+p*i)*S p (p*j+p*j),(u.mul u).mul (v.mul v),?_,?_⟩
  · change Mod _ (S p (p*i)*S p (p*i)*(S p (p*j)*S p (p*j))) _
    rw [show S p (p*i)*S p (p*i)*(S p (p*j)*S p (p*j)) =
      S p (p*i)*S p (p*j)*(S p (p*i)*S p (p*j)) by ac_rfl]
    exact ((a.mul a).symm.trans c.symm).trans b
  · calc
      _ = ((S p (p*i)*S p (p*i))*central (p*i))*((S p (p*j)*S p (p*j))*central (p*j)) := by unfold S; ac_rfl
      _ = _ := by rw [centralExact L i,centralExact L j]; ac_rfl
end Bala
#print axioms Bala.Ratio.mul
#print axioms Bala.Ratio.left
#print axioms Bala.precDvd
#print axioms Bala.Ratio.close
#print axioms Bala.chooseRatio
#print axioms Bala.jointStrip
#print axioms Bala.centralExact
#print axioms Bala.jointRatio
