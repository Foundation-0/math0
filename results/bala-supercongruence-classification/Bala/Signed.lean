module

public import Bala.TWeights

@[expose] public section

namespace Bala
variable {d X Y M : Int} {p r n : Nat}

theorem facDvd {i n : Nat} (h : i ≤ n) : fac i ∣ fac n := by
  induction h with
  | refl => exact Int.dvd_refl _
  | step _ ih => rw [facStep]; exact Int.dvd_trans ih (Int.dvd_mul_right _ _)

theorem binMod (n : Nat) (h : Mod (fac n*d) X Y) : Mod d (bin X n) (bin Y n) := by
  apply Int.dvd_of_mul_dvd_mul_left (facNZ n)
  rw [Int.mul_sub,exactBin,exactBin]
  change Mod (fac n*d) (rise X n) (rise Y n)
  apply prodMod
  intro i _ _
  exact h.add (Mod.refl _ _)

theorem upperMod (n : Nat) (h : Mod (fac (2*n)*d) X Y) :
    Mod d (B X 2 n (-4)) (B Y 2 n (-4)) := by
  have a (i) (hi : i ≤ n) : Mod d (raw X n i) (raw Y n i) := by
    have e : Mod (fac (2*i)*d) X Y := Int.dvd_trans
      (Int.mul_dvd_mul (facDvd (Nat.mul_le_mul_left 2 hi)) (Int.dvd_refl _)) h
    exact ((binMod _ e).left _).right _
  exact (a 0 (Nat.zero_le _)).add (sumMod (fun i _ hi => a i hi))

theorem scalePositive (L : Level p (p^(r+1))) (hn : p^r ∣ n) (hm : (↑(p^r):Int) ∣ M)
    (k : Nat) (e : M = ↑(n+k)) :
    Mod (cube ↑(p^(r+1))) (B (p*M) 2 (p*n) (-4)) (B M 2 n (-4)) := by
  have hN : p^(r+1) ∣ p*n := by rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) hn
  have hM : (↑(p^(r+1)):Int) ∣ p*M := by
    rw [Nat.pow_succ,Nat.mul_comm,Int.natCast_mul]
    exact Int.mul_dvd_mul (Int.dvd_refl _) hm
  have b := reflectionT (p*(n+k)) (p*n)
  rw [Int.natCast_mul,← e] at b
  have a := reflectionT (n+k) n
  rw [← e] at a
  rw [b,a]
  apply reduceTower L hN _ _ (fun _ => Tchange L hN hM)
  intro i hi
  apply scaleT L hn hm _ hi
  rw [e,Int.natCast_add,Int.add_comm,Int.add_sub_cancel]
  exact binPosNZ _ _

theorem scaleTwo (L : Level p (p^(r+1))) (hn : p^r ∣ n) (hm : (↑(p^r):Int) ∣ M) :
    Mod (cube ↑(p^(r+1))) (B (p*M) 2 (p*n) (-4)) (B M 2 n (-4)) := by
  let q : Int := ↑(p^(r+1))
  let D := fac (2*n)*fac (2*(p*n))*cube q
  have nz : q ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) L.big)))
  have nd : D ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero (facNZ _) (facNZ _))
    (Int.mul_ne_zero (Int.mul_ne_zero nz nz) nz)
  let k := ((M-n)%D).toNat
  let Y : Int := ↑(n+k)
  have h : Mod D M Y := by
    refine ⟨(M-n)/D,?_⟩
    unfold Y k
    rw [Int.natCast_add,Int.toNat_of_nonneg (Int.emod_nonneg _ nd),← Int.sub_sub]
    exact Int.sub_eq_iff_eq_add.mpr (Int.mul_ediv_add_emod _ _).symm
  have hy : (↑(p^r):Int) ∣ Y := by
    have t : (↑(p^r):Int) ∣ M-Y := by
      have u : (↑(p^r):Int) ∣ q := Int.ofNat_dvd.mpr (by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _)
      exact Int.dvd_trans (Int.dvd_trans u (Int.dvd_trans (Int.dvd_mul_left _ q) (Int.dvd_mul_left _ _))) h
    have z := Int.dvd_sub hm t
    rw [Int.sub_sub_self] at z
    exact z
  have big : Mod (fac (2*(p*n))*cube q) M Y :=
    Int.dvd_trans (Int.mul_dvd_mul (Int.dvd_mul_left _ _) (Int.dvd_refl _)) h
  have little : Mod (fac (2*n)*cube q) M Y :=
    Int.dvd_trans (Int.mul_dvd_mul (Int.dvd_mul_right _ _) (Int.dvd_refl _)) h
  exact ((upperMod _ (big.left p)).trans (scalePositive L hn hy k rfl)).trans (upperMod _ little).symm

theorem stepTwoTower : Tower 2 (-4) := scaleTower 2 scaleTwo

theorem sufficient (s : Nat) (a : Int) (h : a = 0 ∨ a = -4 ∧ (s = 1 ∨ s = 2)) :
    Tower s a := by
  cases h with
  | inl h => rw [h]; exact zeroTower _
  | inr h =>
    rw [h.1]
    cases h.2 with
    | inl e => rw [e]; exact stepOneTower
    | inr e => rw [e]; exact stepTwoTower
end Bala
#print axioms Bala.stepTwoTower
#print axioms Bala.sufficient
#print axioms Bala.facDvd
#print axioms Bala.binMod
#print axioms Bala.upperMod
#print axioms Bala.scalePositive
#print axioms Bala.scaleTwo
