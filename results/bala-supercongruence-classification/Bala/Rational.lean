module

public import Bala.Sequence

@[expose] public section

namespace Bala
variable {p : Nat} {a b d : Int}

theorem UnitMod.pow (h : UnitMod d a) (n : Nat) : UnitMod d (a^n) := by
  induction n with
  | zero => rw [Int.pow_zero]; exact ⟨1, Mod.refl _ 1⟩
  | succ n ih =>
    rw [Int.pow_succ]
    exact ih.mul h

theorem signedUnit (hp : Prime p) (h : ¬(p:Int) ∣ a) : UnitMod p a := by
  have t : ¬p ∣ a.natAbs := fun v => h (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr v))
  have u := hp.unit t
  cases Int.natAbs_eq a with
  | inl e => rw [e]; exact u
  | inr e =>
    obtain ⟨x,hx⟩ := u
    refine ⟨-x,?_⟩
    rw [e,Int.neg_mul_neg]
    exact hx

theorem clearedLeading (m : Int) (s n : Nat) (hd : d ∣ b) :
    Mod d (cleared m s n a b) (a^n) := by
  let f (k : Nat) := a^(n-k) * b^k * choose n k * bin (m*n) (s*k) * central k
  have h (k : Nat) : d ∣ f (k+1) := by
    unfold f
    rw [Int.pow_succ b]
    have u := Int.dvd_trans hd (Int.dvd_mul_left (b^k) b)
    exact Int.dvd_trans (Int.dvd_trans (Int.dvd_trans (Int.dvd_trans u
      (Int.dvd_mul_left _ _)) (Int.dvd_mul_right _ _)) (Int.dvd_mul_right _ _)) (Int.dvd_mul_right _ _)
  have v (k) : d ∣ sum f k := by
    induction k with
    | zero => exact Int.dvd_zero _
    | succ k ih => exact Int.dvd_add ih (h k)
  have z : f 0 = a^n := by
    unfold f
    rw [Nat.sub_zero,Nat.mul_zero,Int.pow_zero,Int.mul_one,
      show choose n 0 = 1 by rfl,show bin (m*n) 0 = 1 by rfl,show central 0 = 1 by rfl,
      Int.mul_one,Int.mul_one,Int.mul_one]
  change Mod _ (f 0 + sum f n) _
  rw [z,Int.add_comm]
  unfold Mod
  rw [Int.add_sub_cancel]
  exact v _

/-- One cross-multiplied comparison, allowing a multiplier prime to p as in TowerQ. -/
def LocalQ (s p r : Nat) (m : Int) (N n : Nat) (a : Int) (den : Nat) : Prop :=
  ∃ u : Int, ¬ (p:Int) ∣ u ∧
    (p:Int)^(3*r)*↑(den^N*den^n) ∣
      u*(cleared m s N a den*↑(den^n)-cleared m s n a den*↑(den^N))

theorem firstDenominator (s : Nat) {den : Nat} (hp : Prime p) (hb : 5 ≤ p)
    (pos : 0 < den) (hd : p ∣ den) (hn : ¬ (p:Int) ∣ a) :
    ¬ LocalQ s p 1 0 p 1 a den := by
  intro h0
  have hu := signedUnit hp hn
  have hb' := Int.ofNat_dvd.mpr hd
  obtain ⟨u,un,h⟩ := h0
  let x := cleared 0 s p a den
  let y := cleared 0 s 1 a den
  let b := (den:Int)
  change (p:Int)^(3*1) * ↑(den^p*den^1) ∣ u*(x*↑(den^1)-y*↑(den^p)) at h
  rw [Nat.pow_one,Int.natCast_mul,Int.natCast_pow] at h
  have e : b^p = b^(p-1)*b := by
    rw [← Int.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.le_trans (show 1 ≤ 5 by decide) hb)]
  change (p:Int)^3 * (b^p*b) ∣ u*(x*b-y*b^p) at h
  have hh : b*((p:Int)^3*b^p) ∣ b*(u*(x-y*b^(p-1))) := by
    rw [Int.mul_left_comm b,Int.mul_comm b (b^p),Int.mul_left_comm b u,Int.mul_comm b,
        Int.sub_mul,Int.mul_assoc y,← e]
    exact h
  have h1 := Int.dvd_of_mul_dvd_mul_left (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt pos)) hh
  have h2 : (p:Int) ∣ u*(x-y*b^(p-1)) := by
    apply Int.dvd_trans _ h1
    apply Int.dvd_trans _ (Int.dvd_mul_right _ _)
    rw [Int.pow_succ]
    exact Int.dvd_mul_left _ _
  have h3 : Mod p (u*(x-y*b^(p-1))) (u*0) := by
    rw [Int.mul_zero]
    exact Mod.zero h2
  have h4 := ((signedUnit hp un).cancel h3).dvd
  have h5 : (p:Int) ∣ b^(p-1) := by
    have v : 1 ≤ p-1 := Nat.sub_le_sub_right (Nat.le_trans (show 2 ≤ 5 by decide) hb) 1
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le v
    rw [hk,Nat.add_comm,Int.pow_succ]
    exact Int.dvd_trans hb' (Int.dvd_mul_left _ _)
  have h6 := Int.dvd_add h4 (Int.dvd_trans h5 (Int.dvd_mul_left y _))
  rw [Int.sub_add_cancel] at h6
  have lead : Mod p x (a^p) := clearedLeading _ _ _ hb'
  have z := (lead.symm.trans (Mod.zero h6)).dvd
  obtain ⟨w,hw⟩ := hu.pow p
  have o := (hw.symm.trans (Mod.zero (Int.dvd_trans z (Int.dvd_mul_right _ w)))).dvd
  exact small hb (i:=1) (by decide) (by decide) (Int.ofNat_dvd.mp o)

/-- The witness uses m=0, n=r=1 at any large prime dividing the reduced denominator. -/
theorem denominatorObstruction (s : Nat) (c : Base) (hp : Prime p) (hb : 5 ≤ p)
    (hd : p ∣ c.den) : ¬TowerQ s c := by
  intro ht
  have hn : ¬ (p:Int) ∣ c.num := by
    intro h
    have e := c.reduced p (Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr h)) hd
    exact Nat.not_le_of_gt (show 1 < 5 by decide) (e ▸ hb)
  apply firstDenominator s hp hb c.pos hd hn
  have h0 := ht 0 p 1 1 hp hb (Nat.le_refl _) (Nat.le_refl _)
  rw [Nat.pow_one,Nat.one_mul] at h0
  exact h0

def integralBase (a : Int) : Base :=
  ⟨a,1,Nat.succ_pos _,fun _ _ h => Nat.dvd_one.mp h⟩
theorem onIntegers (m a : Int) (s n : Nat) : vQ m s n (integralBase a) = (v m s n a,1) := by
  unfold vQ integralBase
  change (cleared m s n a 1,1^n) = _
  rw [clearedOne,Nat.one_pow]

theorem rationalSpecialization (s : Nat) (a : Int) :
    TowerQ s (integralBase a) ↔ Tower s a := by
  constructor
  · intro h m p n r hp hb hn hr
    have u := h m p n r hp hb hn hr
    rw [onIntegers,onIntegers] at u
    obtain ⟨x,hx,e⟩ := u
    change (p:Int)^(3*r) * 1 ∣ x*(v m s (n*p^r) a*1-v m s (n*p^(r-1)) a*1) at e
    rw [Int.mul_one,Int.mul_one,Int.mul_one,Int.mul_sub] at e
    exact ((signedUnit hp hx).lift (3*r)).cancel e
  · intro h m p n r hp hb hn hr
    rw [onIntegers,onIntegers]
    refine ⟨1,fun he => small hb (i:=1) (by decide) (by decide) (Int.ofNat_dvd.mp he),?_⟩
    change (p:Int)^(3*r) * 1 ∣ 1*(v m s (n*p^r) a*1-v m s (n*p^(r-1)) a*1)
    rw [Int.mul_one,Int.mul_one,Int.mul_one,Int.one_mul]
    exact h m p n r hp hb hn hr

theorem rationalZero (s : Nat) : TowerQ s (integralBase 0) :=
  (rationalSpecialization s 0).mpr (zeroTower s)
end Bala
#print axioms Bala.UnitMod.pow
#print axioms Bala.signedUnit
#print axioms Bala.clearedLeading
#print axioms Bala.firstDenominator
#print axioms Bala.denominatorObstruction
#print axioms Bala.onIntegers
#print axioms Bala.rationalSpecialization
#print axioms Bala.rationalZero
