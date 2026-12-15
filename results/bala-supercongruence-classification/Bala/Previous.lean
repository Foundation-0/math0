module

public import Bala.Depth

@[expose] public section

namespace Bala

variable {q M A : Int} {n j : Nat}

theorem termsDvd {f : Nat → Int} (h : ∀ i, i ≤ n → q ∣ f i) : q ∣ terms f n := by
  induction n with
  | zero => rw [termsZero]; exact h _ (Nat.le_refl _)
  | succ n ih =>
    rw [termsStep]
    exact Int.dvd_add (ih (fun i hi => h i (Nat.le.step hi))) (h _ (Nat.le_refl _))

theorem indexDvd (hm : q ∣ M) (k : Nat) : q ∣ (k:Int)*choose M k := by
  cases k with
  | zero => rw [Int.natCast_zero,Int.zero_mul]; exact Int.dvd_zero _
  | succ k => rw [chooseIndex]; exact Int.dvd_trans hm (Int.dvd_mul_right _ _)

theorem complementDvd (hn : q ∣ (↑(n+1):Int)) (hj : j ≤ n) (ha : q ∣ (j:Int)*A) :
    q ∣ (↑(n-j+1):Int)*A := by
  rw [show n-j+1 = n+1-j from (Nat.succ_sub hj).symm,Int.ofNat_sub (Nat.le.step hj),Int.sub_mul]
  exact Int.dvd_sub (Int.dvd_trans hn (Int.dvd_mul_right _ _)) ha

theorem centralBack (hu : UnitMod q 2) (h : q ∣ (↑(n+1):Int)*A) :
    q ∣ central n*A := by
  have a : q ∣ (4*(n:Int)+2)*(central n*A) := by
    rw [← Int.mul_assoc,← centralStep,Int.mul_right_comm]
    exact Int.dvd_trans h (Int.dvd_mul_right _ _)
  have b : q ∣ 4*↑(n+1)*(central n*A) := by
    rw [Int.mul_assoc 4,Int.mul_left_comm (↑(n+1):Int)]
    exact Int.dvd_trans (Int.dvd_trans h (Int.dvd_mul_left _ _)) (Int.dvd_mul_left _ _)
  rw [Int.natCast_succ,Int.mul_add,Int.mul_one,show (4:Int)=2+2 by rfl,← Int.add_assoc,
    Int.add_mul (_+2),show (2:Int)+2=4 by rfl] at b
  have d := Int.dvd_sub b a
  rw [Int.add_comm,Int.add_sub_cancel] at d
  exact hu.drop d

theorem previousZero (s : Nat) (hu : UnitMod q 2) (hn : q ∣ (↑(n+1):Int)) :
    q ∣ B M s n 0 := by
  rw [endpoint,Int.mul_comm]
  exact centralBack hu (Int.dvd_trans hn (Int.dvd_mul_right _ _))

theorem previousOne (hu : UnitMod q 2) (hn : q ∣ (↑(n+1):Int)) (hm : q ∣ M) :
    q ∣ B M 1 n (-4) := by
  rw [reflectionOne]
  apply termsDvd
  intro i hi
  have d := centralBack hu (complementDvd hn hi (indexDvd hm i))
  rw [Int.mul_assoc,Int.mul_left_comm (central _)]
  exact Int.dvd_trans (Int.dvd_trans d (Int.dvd_mul_left _ _)) (Int.dvd_mul_left _ _)

theorem previousT (hu : UnitMod q 2) (hn : q ∣ (↑(n+1):Int)) (hm : q ∣ M)
    (hj : j ≤ n) : q ∣ T M n j := by
  have d : q ∣ (j:Int)*g M j := by
    unfold g
    rw [← Int.mul_assoc]
    apply Int.dvd_trans _ (Int.dvd_mul_right _ _)
    apply hu.drop
    have w := indexDvd hm (2*j)
    rw [Int.natCast_mul,Int.mul_assoc] at w
    exact w
  have u := complementDvd hn hj d
  have v : q ∣ (M-j)*g M j := by
    rw [Int.sub_mul]
    exact Int.dvd_sub (Int.dvd_trans hm (Int.dvd_mul_right _ _)) d
  have e : 4*(M-n)+rate (n-j) = 4*(M-j)+2 := by
    unfold rate
    rw [Int.ofNat_sub hj,← Int.add_assoc,← Int.mul_add,← Int.add_sub_assoc,Int.sub_add_cancel]
  have b := Int.dvd_trans u (Int.dvd_mul_right _ (H (M-n) (n-j+1)))
  rw [Int.mul_right_comm, Hstep,e,Int.add_mul,Int.add_mul] at b
  have a : q ∣ 4*(M-j)*H (M-n) (n-j)*g M j := by
    rw [Int.mul_right_comm,Int.mul_assoc 4]
    exact Int.dvd_trans (Int.dvd_trans v (Int.dvd_mul_left _ _)) (Int.dvd_mul_right _ _)
  have w := Int.dvd_sub b a
  rw [Int.add_comm,Int.add_sub_cancel,Int.mul_assoc,Int.mul_comm (H _ _)] at w
  exact hu.drop w

theorem previousTwo (hu : UnitMod q 2) (nz : q ≠ 0) (hn : q ∣ (↑(n+1):Int)) (hm : q ∣ M) :
    q ∣ B M 2 n (-4) := by
  let D := fac (2*n)*q
  let k := (M%D).toNat
  have e : Mod D M k := by
    refine ⟨M/D,Int.sub_eq_iff_eq_add.mpr ?_⟩
    unfold k
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.mul_ne_zero (facNZ _) nz)),Int.mul_ediv_add_emod]
  have hk : q ∣ (k:Int) := by
    have w := Int.dvd_sub hm (Int.dvd_trans (Int.dvd_mul_left _ _) e)
    rw [Int.sub_sub_self] at w
    exact w
  have a := upperMod n e
  rw [reflectionT] at a
  exact (a.trans (Mod.zero (termsDvd (fun _ hi => previousT hu hn hk hi)))).dvd

end Bala
#print axioms Bala.termsDvd
#print axioms Bala.indexDvd
#print axioms Bala.complementDvd
#print axioms Bala.centralBack
#print axioms Bala.previousZero
#print axioms Bala.previousOne
#print axioms Bala.previousT
#print axioms Bala.previousTwo
