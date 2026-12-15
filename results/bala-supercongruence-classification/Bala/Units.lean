module

public import Bala.Half

@[expose] public section

namespace Bala
variable {p q n D : Nat} {f w : Nat → Int}

theorem fullSquares (l : Level p q) (hf : ∀ i, 0 < i → i ≤ q → Recip p q f i) :
    (q:Int) ∣ sum f q := by
  obtain ⟨h,he⟩ := l.odd
  have hh := halfSquares l he f (fun i hi hu => hf i hi (by rw [he]; exact Nat.le.step hu))
  have a : Mod q (sum f (h+h)) (sum f h + sum f h) := by
    unfold sum
    rw [pairFold plus f,joinFold plus]
    apply sumMod
    intro i hi hu
    have v : i ≤ h+h := Nat.le_trans hu (Nat.le_add_right _ _)
    have u : i ≤ q := by rw [he]; exact Nat.le.step v
    apply Mod.add (Mod.refl _ _)
    exact recipFlip l (by rw [Nat.sub_add_cancel (Nat.le.step v),he])
      (hf _ (Nat.sub_pos_of_lt (Nat.lt_succ_of_le v)) (by rw [← he]; exact Nat.sub_le _ _))
      (hf _ hi u)
  have z : f (h+h+1) = 0 := by
    rw [← he]
    exact (hf _ (by rw [he]; exact Nat.succ_pos _) (Nat.le_refl _)).1 l.divides
  have r : sum f q = sum f (h+h) := by
    rw [he]
    change sum f (h+h) + f (h+h+1) = _
    rw [z,Int.add_zero]
  rw [r]
  exact (a.trans (Mod.zero (Int.dvd_add hh hh))).dvd

theorem shiftedRecip {a i : Nat} (l : Level p q) (ha : q ∣ a) (v : Recip p q f (a+i)) :
    Recip p q (fun j => f (a+j)) i := by
  have e := Nat.dvd_add_iff_right (Nat.dvd_trans l.divides ha) (n:=i)
  refine ⟨fun h => v.1 (e.mp h),fun h => ?_⟩
  have m : Mod q (↑(a+i)) i := by
    unfold Mod
    rw [Int.natCast_add,Int.add_sub_cancel]
    exact Int.ofNat_dvd.mpr ha
  exact ((m.symm.mul m.symm).right _).trans (v.2 (fun u => h (e.mpr u)))

theorem manySquares (l : Level p q) (hn : q ∣ n)
    (hf : ∀ i, 0 < i → i ≤ n → Recip p q f i) : (q:Int) ∣ sum f n := by
  obtain ⟨k,rfl⟩ := hn
  induction k with
  | zero => rw [Nat.mul_zero]; exact Int.dvd_zero _
  | succ k ih =>
    rw [Nat.mul_succ] at hf ⊢
    unfold sum
    rw [append plus]
    apply Int.dvd_add (ih (fun i hi he => hf i hi (Nat.le_trans he (Nat.le_add_right _ _))))
    apply fullSquares l
    intro i hi he
    exact shiftedRecip l (Nat.dvd_mul_right _ _) (hf _
      (Nat.lt_of_lt_of_le hi (Nat.le_add_left _ _)) (Nat.add_le_add_left he _))

/-- A prefix ending at a block boundary or just before a midpoint. -/
def Cut (q n : Nat) := q ∣ n ∨ ∃ b h, q ∣ b ∧ q = h+h+1 ∧ n = b+h

theorem prefixSquares (l : Level p q) (hn : Cut q n)
    (hf : ∀ i, 0 < i → i ≤ n → Recip p q f i) : (q:Int) ∣ sum f n := by
  cases hn with
  | inl h => exact manySquares l h hf
  | inr h =>
    obtain ⟨b,t,hb,he,rfl⟩ := h
    unfold sum
    rw [append plus]
    apply Int.dvd_add (manySquares l hb (fun i hi hu => hf i hi (Nat.le_trans hu (Nat.le_add_right _ _))))
    have half (g : Nat → Int) (v : ∀ i, 0 < i → i ≤ t → Recip p q g i) : (q:Int) ∣ sum g t := by
      obtain ⟨g',hg⟩ := reciprocals l (t+t)
      have m : Mod q (sum g t) (sum g' t) := by
        apply sumMod
        intro i hi hu
        have a := v i hi hu
        have c := hg i hi (Nat.le_trans hu (Nat.le_add_right _ _))
        by_cases d : p ∣ i
        · rw [a.1 d,c.1 d]
          exact Mod.refl _ _
        have u := l.units _ d
        exact (u.mul u).cancel ((a.2 d).trans (c.2 d).symm)
      exact (m.trans (Mod.zero (halfSquares l he g' hg))).dvd
    apply half
    intro i hi hu
    exact shiftedRecip l hb (hf _ (Nat.lt_of_lt_of_le hi (Nat.le_add_left _ _))
      (Nat.add_le_add_left hu _))

/-- A permitted change of weight, specified by a level of the partition. -/
def Change (p D i : Nat) (x : Int) : Prop :=
  (D:Int) ∣ x ∨ ∃ q k : Nat, Level p q ∧ q ∣ D ∧ Cut q i ∧ D = k*q ∧ (k:Int) ∣ x

theorem changeVanish (hc : Change p D n (w (n+1)-w n))
    (hf : ∀ i, 0 < i → i ≤ n → Recip p D f i) :
    Mod D (w (n+1)*sum f n) (w n*sum f n) := by
  unfold Mod
  rw [← Int.sub_mul]
  cases hc with
  | inl h => exact Int.dvd_trans h (Int.dvd_mul_right _ _)
  | inr h =>
    obtain ⟨q,k,l,hd,cut,e,hk⟩ := h
    have u := prefixSquares (f:=f) l cut (by
      intro i hi he
      have r := hf i hi he
      exact ⟨r.1,fun h => Int.dvd_trans (Int.ofNat_dvd.mpr hd) (r.2 h)⟩)
    rw [e,Int.natCast_mul]
    exact Int.mul_dvd_mul hk u

theorem telescope (hf : ∀ i, 0 < i → i ≤ n → Recip p D f i)
    (hw : ∀ i, i < n → Change p D i (w (i+1)-w i)) :
    Mod D (sum (fun i => w i*f i) n) (w n*sum f n) := by
  induction n with
  | zero => change Mod _ 0 (w 0*0); rw [Int.mul_zero]; exact Mod.refl _ _
  | succ n ih =>
    have h := fun i hi (he : i ≤ n) => hf i hi (Nat.le.step he)
    have a := (ih h (fun i hi => hw i (Nat.lt_succ_of_lt hi))).trans
      (changeVanish (w:=w) (hw n (Nat.lt_succ_self _)) h).symm
    change Mod _ (_ + w (n+1)*f (n+1)) (w (n+1)*(sum f n + f (n+1)))
    rw [Int.mul_add]
    exact a.add (Mod.refl _ _)

def unitsOnly (p : Nat) (A : Nat → Int) (i : Nat) :=
  if p ∣ i then 0 else A i
def weight (A : Nat → Int) (i : Nat) := A i * ((i:Int)*i)

theorem unitsCancel (l : Level p q) (hn : q ∣ n) (A : Nat → Int)
    (hw : ∀ i, i < n → Change p (q*q*q) i (weight A (i+1)-weight A i)) :
    (q:Int)*q*q ∣ sum (unitsOnly p A) n := by
  let d := q*q*q
  have lift : ∀ i : Nat, ¬p ∣ i → UnitMod d i := by
    intro i hi
    unfold d
    rw [Int.natCast_mul,Int.natCast_mul]
    exact l.cubes _ hi
  have aux : ∃ f : Nat → Int, ∀ i, 0 < i → i ≤ n → Recip p d f i := by
    have dl : Level p d := by
      obtain ⟨h,e⟩ := l.odd
      have oddMul {x y : Nat} (a : ∃ j, x=j+j+1) (b : ∃ j, y=j+j+1) :
          ∃ j, x*y=j+j+1 := by
        obtain ⟨j,rfl⟩ := a
        obtain ⟨k,rfl⟩ := b
        refine ⟨j*(k+k+1)+k,?_⟩
        rw [Nat.succ_mul,Nat.add_mul]
        ac_rfl
      refine ⟨l.prime,l.big,Nat.dvd_trans l.divides (Nat.dvd_mul_left _ _),
        oddMul (oddMul l.odd l.odd) l.odd,lift,?_⟩
      intro i hi
      have u := (lift i hi).lift 3
      rw [Int.pow_succ,Int.pow_succ,Int.pow_one] at u
      exact u
    exact reciprocals dl n
  obtain ⟨f,hf⟩ := aux
  have a : Mod d (sum (unitsOnly p A) n) (sum (fun i => weight A i*f i) n) := by
    apply sumMod
    intro i hi he
    unfold unitsOnly weight
    have v := hf i hi he
    by_cases h : p ∣ i
    · rw [ite_eq_left h,v.1 h,Int.mul_zero]
      exact Mod.refl _ _
    · rw [ite_eq_right h,Int.mul_assoc]
      have u := (v.2 h).left (A i)
      rw [Int.mul_one] at u
      exact u.symm
  have k := a.trans (telescope (w:=weight A) hf hw)
  have r := manySquares (f:=f) l hn (by
    intro i hi he
    have v := hf i hi he
    exact ⟨v.1,fun h => Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.dvd_mul_left q (q*q))) (v.2 h)⟩)
  have v : (d:Int) ∣ weight A n * sum f n := by
    unfold d weight
    rw [Int.natCast_mul,Int.natCast_mul]
    have u := Int.ofNat_dvd.mpr hn
    exact Int.mul_dvd_mul (Int.dvd_trans (Int.mul_dvd_mul u u) (Int.dvd_mul_left _ _)) r
  have z := (k.trans (Mod.zero v)).dvd
  unfold d at z
  rw [Int.natCast_mul,Int.natCast_mul] at z
  exact z
end Bala
#print axioms Bala.fullSquares
#print axioms Bala.shiftedRecip
#print axioms Bala.manySquares
#print axioms Bala.prefixSquares
#print axioms Bala.changeVanish
#print axioms Bala.telescope
#print axioms Bala.unitsCancel
