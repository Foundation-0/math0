module

public import Bala.Balls

@[expose] public section

namespace Bala

/-- An element of Q₅ presented as a coherent 5-adic integer divided by 5^denExp.
The numerator is a unit whenever the denominator is nontrivial. Representatives
need not be least residues. No quotient or field library is required. -/
structure FiveAdic where
  num : Nat → Int
  compatible : ∀ i j, i ≤ j → Mod ((5:Int)^i) (num i) (num j)
  denExp : Nat
  normalized : 0 < denExp → ¬ (5:Int) ∣ num 1

/-- x is in b + 5^k Z₅, after clearing its denominator. -/
def FiveAdic.InBall (x : FiveAdic) (b : Int) (k : Nat) : Prop :=
  Mod ((5:Int)^(k+x.denExp)) (x.num (k+x.denExp)) (b*(5:Int)^x.denExp)

/-- At each comparison the cleared congruence holds for all sufficiently
accurate representatives of the numerator. The two denominators together
cost denExp*(N+L) powers of 5 in the cross product. -/
def FiveAdicTower (s R : Nat) (x : FiveAdic) : Prop :=
  ∀ (m : Int) (n r : Nat), 1 ≤ n → 1 ≤ r → r ≤ R →
    let N := n*5^r
    let L := n*5^(r-1)
    let b := (5:Int)^x.denExp
    ∃ i, ∀ j, i ≤ j →
      Mod ((5:Int)^(3*r+x.denExp*(N+L)))
        (cleared m s N (x.num j) b*b^L) (cleared m s L (x.num j) b*b^N)

theorem localFivePower (s r N L e : Nat) (m a : Int) :
    LocalQ s 5 r m N L a (5^e) ↔
    Mod ((5:Int)^(3*r+e*(N+L)))
      (cleared m s N a ((5:Int)^e)*((5:Int)^e)^L)
      (cleared m s L a ((5:Int)^e)*((5:Int)^e)^N) := by
  have scale : (↑(5:Nat):Int)^(3*r)*↑((5^e:Nat)^N*(5^e:Nat)^L) =
      (5:Int)^(3*r+e*(N+L)) := by
    rw [Int.natCast_mul,Int.natCast_pow _ N,Int.natCast_pow _ L,Int.natCast_pow 5 e,
      ← Int.pow_add _ N L,← Int.pow_mul,← Int.pow_add]
    rfl
  constructor
  · rintro ⟨u,hu,h⟩
    rw [scale,Int.natCast_pow,Int.natCast_pow,Int.natCast_pow] at h
    exact ((signedUnit fivePrime hu).lift _).drop h
  · intro h
    refine ⟨1,by decide,?_⟩
    rw [scale,Int.natCast_pow,Int.natCast_pow,Int.natCast_pow,Int.one_mul]
    exact h

theorem FiveAdic.unitNum (x : FiveAdic) (he : 0 < x.denExp) {j : Nat} (hj : 1 ≤ j) :
    ¬ (5:Int) ∣ x.num j := by
  intro hd
  have t := x.compatible 1 j hj
  rw [Int.pow_one] at t
  exact x.normalized he (t.trans (Mod.zero hd)).dvd

theorem FiveAdic.ballIntegral {x : FiveAdic} {b : Int} {k : Nat} (h : x.InBall b k) :
    x.denExp = 0 := by
  cases Nat.eq_zero_or_pos x.denExp with
  | inl e => exact e
  | inr he =>
    have le := Nat.le_trans he (Nat.le_add_left x.denExp k)
    have d : (5:Int) ∣ (5:Int)^x.denExp := fivePowerDvd he
    have t : Mod 5 (x.num (k+x.denExp)) (b*(5:Int)^x.denExp) :=
      Int.dvd_trans (fivePowerDvd le) h
    exact False.elim (x.unitNum he le
      (t.trans (Mod.zero (Int.dvd_trans d (Int.dvd_mul_left _ _)))).dvd)

theorem fiveIntegral {s R : Nat} {x : FiveAdic} (hR : 1 ≤ R) (h : FiveAdicTower s R x) :
    x.denExp = 0 := by
  cases Nat.eq_zero_or_pos x.denExp with
  | inl e => exact e
  | inr he =>
    obtain ⟨i,hi⟩ := h 0 1 1 (by decide) (by decide) hR
    have t := (localFivePower s 1 5 1 x.denExp 0 (x.num (i+1))).mpr (hi (i+1) (Nat.le_succ _))
    have d : 5 ∣ 5^x.denExp := Nat.pow_dvd_pow 5 he
    exact False.elim (firstDenominator s fivePrime (by decide) (Nat.pow_pos (by decide))
      d (x.unitNum he (Nat.succ_pos _)) t)

theorem fiveRepresentative {x : FiveAdic} (he : x.denExp = 0) (s R : Nat) :
    FiveAdicTower s R x ↔ FiveTower s R (x.num (3*R)) := by
  have test (m : Int) (r N L j : Nat) (hr : r ≤ R) (hj : 3*R ≤ j) :
      Mod ((5:Int)^(3*r+x.denExp*(N+L)))
        (cleared m s N (x.num j) ((5:Int)^x.denExp)*((5:Int)^x.denExp)^L)
        (cleared m s L (x.num j) ((5:Int)^x.denExp)*((5:Int)^x.denExp)^N) ↔
      Mod ((5:Int)^(3*r)) (v m s N (x.num (3*R))) (v m s L (x.num (3*R))) := by
    rw [← localFivePower,he,Nat.pow_zero]
    apply localSpecialization fivePrime (by decide)
    rw [Int.natCast_one,Int.one_mul]
    exact Int.dvd_trans (fivePowerDvd (Nat.mul_le_mul_left 3 hr)) (x.compatible _ _ hj).symm
  constructor
  · intro h m n r hn hr le
    obtain ⟨i,hi⟩ := h m n r hn hr le
    exact (test m r _ _ (i+3*R) le (Nat.le_add_left _ _)).mp (hi _ (Nat.le_add_right _ _))
  · intro h m n r hn hr le
    exact ⟨3*R,fun j hj => (test m r _ _ j le hj).mpr (h m n r hn hr le)⟩

/-- Exact finite-depth locus in Q₅, for every positive step and depth. -/
theorem fiveAdicLocus (x : FiveAdic) (s R : Nat) (hs : 1 ≤ s) (hR : 1 ≤ R) :
    FiveAdicTower s R x ↔ x.InBall 0 (R+2) ∨ (s ≤ 2 ∧ x.InBall (-4) (R+2)) := by
  have integral (he : x.denExp = 0) :
      FiveAdicTower s R x ↔ x.InBall 0 (R+2) ∨ (s ≤ 2 ∧ x.InBall (-4) (R+2)) := by
    rw [fiveRepresentative he,integerFiveLocus _ _ _ hs hR]
    have e := x.compatible _ _ (depthPrecision R hR)
    have t := ballsTransfer (s:=s) (R:=R) (z:=x.num (3*R)) (b:=1)
      (a:=x.num (R+2)) ⟨1,Mod.refl _ _⟩ (by rw [Int.one_mul]; exact e)
    rw [← t]
    unfold InBalls FiveAdic.InBall Mod
    rw [he,Nat.add_zero,Int.pow_zero,Int.mul_one,Int.mul_one,Int.mul_one,Int.sub_zero,
      Int.sub_eq_add_neg,Int.neg_neg]
  constructor
  · intro h
    exact (integral (fiveIntegral hR h)).mp h
  · intro h
    have he := h.elim FiveAdic.ballIntegral (fun a => FiveAdic.ballIntegral a.2)
    exact (integral he).mpr h

end Bala
#print axioms Bala.localFivePower
#print axioms Bala.FiveAdic.unitNum
#print axioms Bala.FiveAdic.ballIntegral
#print axioms Bala.fiveIntegral
#print axioms Bala.fiveRepresentative
#print axioms Bala.fiveAdicLocus
