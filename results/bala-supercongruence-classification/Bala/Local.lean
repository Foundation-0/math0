module

public import Bala.Depth

@[expose] public section

namespace Bala

def FiveTowerQ (s R : Nat) (c : Base) : Prop :=
  ∀ (m : Int) (n r : Nat), 1 ≤ n → 1 ≤ r → r ≤ R →
    LocalQ s 5 r m (n*5^r) (n*5^(r-1)) c.num c.den

theorem restrictFive {s : Nat} {c : Base} (ht : TowerQ s c) (R : Nat) :
    FiveTowerQ s R c :=
  fun m n r hn hr _ => ht m 5 n r fivePrime (by decide) hn hr

theorem fiveDenominator {s R : Nat} {c : Base} (hR : 1 ≤ R) (h : FiveTowerQ s R c) :
    ¬5 ∣ c.den := by
  intro hd
  have hn : ¬ (5:Int) ∣ c.num := by
    intro h5
    exact (by decide : (5:Nat) ≠ 1) (c.reduced 5 (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h5)) hd)
  have t := h 0 1 1 (by decide) (by decide) hR
  rw [Nat.one_mul,Nat.pow_one] at t
  exact firstDenominator s fivePrime (by decide) c.pos hd hn t

theorem ballsTransfer {s R : Nat} {a b z : Int}
    (u : UnitMod ((5:Int)^(R+2)) b) (e : Mod ((5:Int)^(R+2)) a (b*z)) :
    InBalls s R a b ↔ InBalls s R z 1 := by
  have aux {x y : Int} (g : Mod ((5:Int)^(R+2)) x (b*y)) :
      (5:Int)^(R+2) ∣ x ↔ (5:Int)^(R+2) ∣ y := by
    constructor
    · intro h
      exact u.drop (g.symm.trans (Mod.zero h)).dvd
    · intro h
      exact (g.trans (Mod.zero (Int.dvd_trans h (Int.dvd_mul_left _ _)))).dvd
  have f := e.add (Mod.refl _ (4*b))
  rw [Int.mul_comm 4 b,← Int.mul_add] at f
  unfold InBalls
  rw [Int.mul_one,aux e,Int.mul_comm 4 b,aux f]

/-- A single representative modulo 5^(3R) suffices at every lower depth. -/
theorem representFive (c : Base) (s R : Nat) (hR : 1 ≤ R) (un : ¬5 ∣ c.den) :
    ∃ z, (FiveTowerQ s R c ↔ FiveTower s R z) ∧
      (InBalls s R c.num c.den ↔ InBalls s R z 1) := by
  obtain ⟨i,hi⟩ := (fivePrime.unit un).lift (3*R)
  let z := i*c.num
  have e := (hi.right c.num).symm
  rw [Int.one_mul,Int.mul_assoc] at e
  refine ⟨z,?_,ballsTransfer ((fivePrime.unit un).lift _)
    (Int.dvd_trans (fivePowerDvd (depthPrecision R hR)) e)⟩
  have test (r : Nat) (hr : r ≤ R) (m : Int) (n : Nat) :=
    localSpecialization (s:=s) (m:=m) (N:=n*5^r) (n:=n*5^(r-1)) (r:=r) (a:=c.num) (z:=z)
      fivePrime un (Int.dvd_trans (fivePowerDvd (Nat.mul_le_mul_left 3 hr)) e)
  constructor
  · exact fun h m n r hn hr le => (test r le m n).mp (h m n r hn hr le)
  · exact fun h m n r hn hr le => (test r le m n).mpr (h m n r hn hr le)

theorem rationalFiveNecessary (c : Base) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R)
    (ht : FiveTowerQ s R c) :
    (5:Int)^(R+2) ∣ c.num ∨ s ≤ 2 ∧ (5:Int)^(R+2) ∣ c.num + 4*↑c.den := by
  obtain ⟨z,t,e⟩ := representFive c s R hR (fiveDenominator hR ht)
  exact e.mpr (fiveNecessary s R z hs hR (t.mp ht))

end Bala
#print axioms Bala.restrictFive
#print axioms Bala.fiveDenominator
#print axioms Bala.ballsTransfer
#print axioms Bala.representFive
#print axioms Bala.rationalFiveNecessary
