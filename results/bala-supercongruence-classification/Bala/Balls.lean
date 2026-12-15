module

public import Bala.Previous
public import Bala.UniversalIff

@[expose] public section

namespace Bala

/-- At either permitted center the linear term also vanishes at the target
precision. The upper parameter remains m*N in the shortened sum. -/
theorem nearCenter {s N r : Nat} {b d : Int} (m : Int)
    (hb : b = 0 ∨ b = -4 ∧ (s = 1 ∨ s = 2))
    (hn : 0 < N) (hd : 5^r ∣ N) (hz : (5:Int)^(r+3) ∣ d) :
    Mod ((5:Int)^(3*(r+1))) (v m s N (d+b)) (v m s N b) := by
  let q := (5:Int)^r
  let u := (5:Int)^(r+2)
  let M := m*↑N
  have de : q*q*u*5 = (5:Int)^(3*(r+1)) := by
    unfold q u
    rw [← Int.pow_add,← Int.pow_add,← Int.pow_succ,
      show 3*(r+1) = r+r+(r+2)+1 by
        rw [Nat.succ_mul,Nat.two_mul,show (2:Nat)=1+1 by rfl]; ac_rfl]
  have nq : q ∣ (N:Int) := by
    have v := Int.ofNat_dvd.mpr hd
    rw [Int.natCast_pow] at v
    exact v
  have mq : q ∣ M := Int.dvd_trans nq (Int.dvd_mul_left _ _)
  have unit : UnitMod 5 2 := ⟨3,by unfold Mod; decide⟩
  have lower : q ∣ B M s (N-1) b := by
    have w : q ∣ (↑(N-1+1):Int) := by rw [Nat.sub_add_cancel hn]; exact nq
    rcases hb with rfl|⟨rfl,rfl|rfl⟩
    · exact previousZero s (unit.lift r) w
    · exact previousOne (unit.lift r) w mq
    · exact previousTwo (unit.lift r) (Int.pow_ne_zero (by decide)) w mq
  have hu : UnitMod (q*q*u*5) 2 := by rw [de]; exact unit.lift _
  have h1 : 5*q ∣ d := by
    rw [Int.mul_comm,← Int.pow_succ]
    exact Int.dvd_trans (fivePowerDvd (Nat.le_add_right (r+1) 2)) hz
  have h2 : u ∣ d := Int.dvd_trans (fivePowerDvd (Nat.le_succ _)) hz
  have e := linearApprox (fun k => B M s k b) hn nq h1 h2 hu
  have a : q*q*u*5 ∣ d*↑N*B M s (N-1) b := by
    rw [show q*q*u*5 = (5:Int)^(r+3)*q*q by unfold u; rw [Int.pow_succ (5:Int) (r+2)]; ac_rfl]
    exact Int.mul_dvd_mul (Int.mul_dvd_mul hz nq) lower
  unfold v
  rw [shiftBase,← de]
  have t := (Mod.refl _ (B M s N b)).add (Mod.zero a)
  rw [Int.add_zero] at t
  exact e.trans t

theorem nearTower {s R : Nat} {b d : Int}
    (hb : b = 0 ∨ b = -4 ∧ (s = 1 ∨ s = 2)) (hz : (5:Int)^(R+2) ∣ d) :
    FiveTower s R (d+b) := by
  intro m n r hn hr le
  cases r with
  | zero => exact False.elim (Nat.not_le_of_gt (Nat.succ_pos _) hr)
  | succ r =>
    have e : (5:Int)^(r+3) ∣ d := Int.dvd_trans (fivePowerDvd (Nat.add_le_add_right le 2)) hz
    have a : 5^r ∣ n*5^(r+1) := Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ _)) (Nat.dvd_mul_left _ _)
    have z := sufficient s b hb m 5 n (r+1) fivePrime (by decide) hn hr
    rw [Nat.succ_sub_one] at z ⊢
    exact ((nearCenter m hb (Nat.mul_pos hn (Nat.pow_pos (by decide))) a e).trans z).trans
      (nearCenter m hb (Nat.mul_pos hn (Nat.pow_pos (by decide))) (Nat.dvd_mul_left _ _) e).symm

theorem integerFiveLocus (z : Int) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R) :
    FiveTower s R z ↔ InBalls s R z 1 := by
  refine ⟨fiveNecessary _ _ _ hs hR,?_⟩
  rintro (a|⟨lo,a⟩)
  · have h := nearTower (s:=s) (b:=0) (Or.inl rfl) a
    rw [Int.add_zero] at h
    exact h
  · rw [Int.mul_one] at a
    have h := nearTower (b:= -4) (Or.inr ⟨rfl,smallSteps hs lo⟩) a
    rw [← Int.sub_eq_add_neg,Int.add_sub_cancel] at h
    exact h

theorem fiveAdicLocusQ (c : Base) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R) :
    FiveTowerQ s R c ↔ ¬5 ∣ c.den ∧
      ((5:Int)^(R+2) ∣ c.num ∨ s ≤ 2 ∧ (5:Int)^(R+2) ∣ c.num + 4*↑c.den) := by
  constructor
  · intro h
    exact ⟨fiveDenominator hR h,rationalFiveNecessary c s R hs hR h⟩
  · rintro ⟨un,h⟩
    obtain ⟨z,t,e⟩ := representFive c s R hR un
    exact t.mpr ((integerFiveLocus z s R hs hR).mpr (e.mp h))

end Bala
#print axioms Bala.nearCenter
#print axioms Bala.nearTower
#print axioms Bala.integerFiveLocus
#print axioms Bala.fiveAdicLocusQ
