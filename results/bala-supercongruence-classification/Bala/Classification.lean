module

public import Bala.Wall

@[expose] public section

namespace Bala
variable {p s : Nat} {a b d : Int}

theorem towerFirst (h : Tower s a) (hp : Prime p) (hb : 5 ≤ p) (m : Int) : First s p a m := by
  have x := h m p 1 1 hp hb (by decide) (by decide)
  rw [Nat.pow_one,Nat.one_mul] at x
  exact x

theorem primeWall (s p : Nat) (hp : Prime p) (_hs : 3 ≤ s) (_lt : s < 2*p)
    (le : p ≤ s) (hb : 5 ≤ p) : ¬∀ m, First s p (-4) m := by
  apply firstWall hp hb le
  intro h
  exact small hb (i:=4) (by decide) (by decide) (Int.ofNat_dvd.mp (Int.dvd_neg.mp h))

theorem largeWall (s : Nat) (hs : 5 ≤ s) : ¬ Tower s (-4) := by
  intro h
  apply firstWall fivePrime (by decide) hs (a:= -4) (by decide)
  exact towerFirst h fivePrime (by decide)

theorem minusFourIff (s : Nat) (hs : 1 ≤ s) :
    Tower s (-4) ↔ s = 1 ∨ s = 2 := by
  constructor
  · intro h
    cases Nat.lt_or_ge s 5 with
    | inr lo => exact False.elim (largeWall s lo h)
    | inl hi =>
      cases Nat.lt_or_ge s 3 with
      | inr lo => exact False.elim (nearbyFailures s lo (Nat.le_trans (Nat.le_of_lt hi) (by decide))
          _ (Mod.refl _ _) h)
      | inl lo =>
        cases Nat.le_succ_iff.mp (Nat.le_of_lt_succ lo) with
        | inl e => exact Or.inl (Nat.le_antisymm e hs)
        | inr e => exact Or.inr e
  · exact fun h => sufficient _ _ (Or.inr ⟨rfl,h⟩)

theorem rationalMinusFourIff (s : Nat) (hs : 1 ≤ s) :
    TowerQ s (integralBase (-4)) ↔ s = 1 ∨ s = 2 :=
  (rationalSpecialization _ _).trans (minusFourIff s hs)

theorem clearedMod (m : Int) (s n : Nat) {z : Int} (e : Mod d a (b*z)) :
    Mod d (cleared m s n a b) (b^n*v m s n z) := by
  have t (i) (hi : i ≤ n) : Mod d (a^(n-i)*b^i*choose n i*bin (m*n) (s*i)*central i)
      (b^n*(z^(n-i)*choose n i*bin (m*n) (s*i)*central i)) := by
    have h := (((e.power (n-i)).right (b^i)).right (choose n i)).right (bin (m*n) (s*i))
    rw [Int.mul_pow,Int.mul_right_comm (b^_),← Int.pow_add,Nat.sub_add_cancel hi] at h
    have k := h.right (central i)
    simp only [Int.mul_assoc] at k ⊢
    exact k
  unfold v B
  rw [termsMul]
  exact (t 0 (Nat.zero_le _)).add (sumMod (fun i _ hi => t i hi))

theorem localSpecialization {den r N n : Nat} {m z : Int} (hp : Prime p)
    (un : ¬p ∣ den) (e : Mod ((p:Int)^(3*r)) a (↑den*z)) :
    LocalQ s p r m N n a den ↔ Mod ((p:Int)^(3*r)) (v m s N z) (v m s n z) := by
  let D := (p:Int)^(3*r)
  let x := cleared m s N a den
  let y := cleared m s n a den
  let b := (den:Int)
  have bu := (hp.unit un).lift (3*r)
  have A : Mod D (x*b^n) (b^N*b^n*v m s N z) := by
    rw [Int.mul_right_comm (b^N)]
    exact (clearedMod m s N e).right _
  have B : Mod D (y*b^N) (b^N*b^n*v m s n z) := by
    rw [Int.mul_comm (b^N),Int.mul_right_comm (b^n)]
    exact (clearedMod m s n e).right _
  unfold LocalQ
  rw [Int.natCast_mul,Int.natCast_pow,Int.natCast_pow]
  constructor
  · rintro ⟨u,hu,he⟩
    have hh := Int.dvd_trans (Int.dvd_mul_right _ _) he
    rw [Int.mul_sub] at hh
    have g : Mod D (x*b^n) (y*b^N) := ((signedUnit hp hu).lift _).cancel hh
    exact ((bu.pow N).mul (bu.pow n)).cancel ((A.symm.trans g).trans B)
  · intro h
    have w := (A.trans (h.left (b^N*b^n))).trans B.symm
    refine ⟨b^N*b^n,?_,?_⟩
    · intro bad
      obtain ⟨i,hi⟩ := ((hp.unit un).pow N).mul ((hp.unit un).pow n)
      have d := (hi.symm.trans (Mod.zero (Int.dvd_trans bad (Int.dvd_mul_right _ i)))).dvd
      exact Nat.ne_of_gt hp.1 (Nat.dvd_one.mp (Int.ofNat_dvd.mp d))
    · rw [Int.mul_comm ((p:Int)^(3*r))]
      exact Int.mul_dvd_mul (Int.dvd_refl _) w

theorem specializeQ (c : Base) (h : TowerQ s c) (hp : Prime p) (hb : 5 ≤ p)
    (m : Int) (r : Nat) (hr : 1 ≤ r) {z : Int} (e : Mod ((p:Int)^(3*r)) c.num (c.den*z)) :
    Mod ((p:Int)^(3*r)) (v m s (p^r) z) (v m s (p^(r-1)) z) := by
  have un : ¬p ∣ c.den := fun u => denominatorObstruction _ _ hp hb u h
  have t := h m p 1 r hp hb (by decide) hr
  rw [Nat.one_mul,Nat.one_mul] at t
  exact (localSpecialization hp un e).mp t

theorem rationalLarge (c : Base) (hp : Prime p) (hb : 5 ≤ p)
    (hs : p ≤ s) (h : TowerQ s c) : (p:Int) ∣ c.num := by
  by_cases ha : (p:Int) ∣ c.num
  · exact ha
  have un : ¬p ∣ c.den := fun u => denominatorObstruction _ _ hp hb u h
  obtain ⟨i,hi⟩ := (hp.unit un).lift 3
  have e := (hi.right c.num).symm
  rw [Int.one_mul,Int.mul_assoc] at e
  have hz : ¬ (p:Int) ∣ i*c.num := by
    intro bad
    apply ha
    have f : Mod p c.num (↑c.den*(i*c.num)) :=
      Int.dvd_trans (show (p:Int) ∣ (p:Int)^3 by rw [Int.pow_succ]; exact Int.dvd_mul_left _ _) e
    exact (f.trans (Mod.zero (Int.dvd_trans bad (Int.dvd_mul_left _ _)))).dvd
  apply False.elim
  apply firstWall hp hb hs hz
  intro m
  have g := specializeQ c h hp hb m 1 (by decide) e
  rw [Nat.pow_one] at g
  exact g
end Bala
#print axioms Bala.rationalLarge
#print axioms Bala.minusFourIff
#print axioms Bala.towerFirst
#print axioms Bala.primeWall
#print axioms Bala.largeWall
#print axioms Bala.rationalMinusFourIff
#print axioms Bala.clearedMod
#print axioms Bala.localSpecialization
#print axioms Bala.specializeQ
