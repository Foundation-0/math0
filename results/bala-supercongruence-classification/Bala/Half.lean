module

public import Bala.Finite

@[expose] public section

namespace Bala
structure Level (p q : Nat) : Prop where
  prime : Prime p
  big : 5 ≤ p
  divides : p ∣ q
  odd : ∃ h, q = h+h+1
  units : ∀ i : Nat, ¬p ∣ i → UnitMod q i
  cubes : ∀ i : Nat, ¬p ∣ i → UnitMod ((q:Int)*q*q) i

variable {p q h : Nat}
theorem small {i : Nat} (hp : 5 ≤ p) (hi : 0 < i) (hl : i < 5) : ¬ p ∣ i :=
  fun h => Nat.not_le_of_gt (Nat.lt_of_lt_of_le hl hp) (Nat.le_of_dvd hi h)

theorem level (hp : Prime p) (hb : 5 ≤ p) (r : Nat) : Level p (p^(r+1)) := by
  have oddp : ∃ k, p = k+k+1 := by
    have v := Nat.mod_add_div p 2
    cases Nat.mod_two_eq_zero_or_one p with
    | inl h =>
      have hd := hp.2 2 (Nat.dvd_iff_mod_eq_zero.mpr h)
      cases hd with
      | inl he => contradiction
      | inr he => exact False.elim (Nat.not_le_of_gt (show 2 < 5 by decide) (he.symm ▸ hb))
    | inr h =>
      rw [h,Nat.two_mul,Nat.add_comm] at v
      exact ⟨_,v.symm⟩
  refine ⟨hp,hb,?_,?_,?_,?_⟩
  · rw [Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  · obtain ⟨k,hk⟩ := oddp
    suffices ∀ n : Nat, ∃ j, p^n = j+j+1 from this _
    intro n
    induction n with
    | zero => exact ⟨0,rfl⟩
    | succ n ih =>
      obtain ⟨j,hj⟩ := ih
      refine ⟨j*p+k,?_⟩
      rw [Nat.pow_succ,hj,Nat.succ_mul,Nat.add_mul,← Nat.add_assoc, Nat.add_assoc _ (j*p) k]
      rw [show j*p+j*p+p = j*p+j*p+(k+k+1) from congrArg _ hk]
      ac_rfl
  · intro i hi
    rw [Int.natCast_pow]
    exact (hp.unit hi).lift _
  · intro i hi
    rw [Int.natCast_pow,← Int.pow_add,← Int.pow_add]
    exact (hp.unit hi).lift _

def Recip (p q : Nat) (f : Nat → Int) (i : Nat) : Prop :=
  (p ∣ i → f i = 0) ∧ (¬p ∣ i → Mod q ((i:Int)*i*f i) 1)

theorem reciprocals (l : Level p q) (n : Nat) :
    ∃ f : Nat → Int, ∀ i, 0 < i → i ≤ n → Recip p q f i := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0,fun _ hi he => False.elim (Nat.not_le_of_gt hi he)⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    have ex : ∃ x : Int, (p ∣ n+1 → x = 0) ∧
        (¬p ∣ n+1 → Mod q ((↑(n+1):Int)*↑(n+1)*x) 1) := by
      by_cases hd : p ∣ n+1
      · exact ⟨0, fun _ => rfl, fun h => False.elim (h hd)⟩
      · have u := l.units _ hd
        obtain ⟨x,hx⟩ := u.mul u
        exact ⟨x,fun h => False.elim (hd h),fun _ => hx⟩
    obtain ⟨x,hx⟩ := ex
    refine ⟨fun i => if i = n+1 then x else f i, ?_⟩
    intro i hi he
    by_cases e : i = n+1
    · subst i
      unfold Recip
      simp only
      exact hx
    · unfold Recip
      simp only [ite_eq_right e]
      exact hf i hi (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne he e))

theorem flipDvd {i j : Nat} (h : p ∣ i+j) : p ∣ i ↔ p ∣ j := by
  exact ⟨fun hi => (Nat.dvd_add_iff_right hi).mpr h,
    fun hj => (Nat.dvd_add_iff_left hj).mpr h⟩

theorem recipFlip {f : Nat → Int} {i j : Nat} (l : Level p q)
    (e : i+j=q) (hi : Recip p q f i) (hj : Recip p q f j) :
    Mod q (f i) (f j) := by
  have hd := flipDvd (p:=p) (i:=i) (j:=j) (e.symm ▸ l.divides : p ∣ i+j)
  by_cases h : p ∣ i
  · rw [hi.1 h,hj.1 (hd.mp h)]
    exact Mod.refl _ _
  have u := l.units _ h
  have m : Mod q i (-(j:Int)) := by
    unfold Mod
    rw [Int.sub_eq_add_neg,Int.neg_neg,← Int.natCast_add,e]
    exact Int.dvd_refl _
  have sq := m.mul m
  rw [Int.neg_mul_neg] at sq
  apply (u.mul u).cancel
  exact (hi.2 h).trans (((sq.right _).trans (hj.2 (fun a => h (hd.mpr a)))).symm)

theorem recipDouble {f : Nat → Int} {i : Nat} (l : Level p q)
    (hi : Recip p q f i) (hj : Recip p q f (2*i)) :
    Mod q (4*f (2*i)) (f i) := by
  by_cases h : p ∣ i
  · rw [hi.1 h,hj.1 (Nat.dvd_trans h (Nat.dvd_mul_left _ _)),Int.mul_zero]
    exact Mod.refl _ _
  have h2 := small l.big (i:=2) (by decide) (by decide)
  have hn : ¬p ∣ 2*i := by
    intro hd
    have t : Mod p ((↑(2:Nat):Int)*↑i) 0 := Mod.zero (by
      rw [← Int.natCast_mul]
      exact Int.ofNat_dvd.mpr hd)
    rw [← Int.mul_zero (↑(2:Nat):Int)] at t
    exact h (Int.ofNat_dvd.mp ((l.prime.unit h2).cancel t).dvd)
  have u := l.units _ h
  apply (u.mul u).cancel
  have v := hj.2 hn
  rw [Int.natCast_mul] at v
  rw [show (i:Int)*i*(4*f (2*i)) = (↑(2:Nat)*↑i)*(↑(2:Nat)*↑i)*f (2*i) by
    rw [show (4:Int) = ↑(2:Nat)*↑(2:Nat) by rfl]; ac_rfl]
  exact v.trans (hi.2 h).symm

theorem halfSquares (l : Level p q) (eq : q = h+h+1) (f : Nat → Int)
    (hf : ∀ i, 0 < i → i ≤ h+h → Recip p q f i) : (q:Int) ∣ sum f h := by
  have flip (i) (hi : 0 < i) (he : i ≤ h+h) :
      Mod q (f (h+h+1-i)) (f i) := by
    apply recipFlip l (by rw [Nat.sub_add_cancel (Nat.le.step he),eq]) _ (hf i hi he)
    exact hf _ (Nat.sub_pos_of_lt (Nat.lt_succ_of_le he))
      (Nat.le_trans (Nat.sub_le_sub_left hi _) (Nat.le_refl _))
  have a : Mod q (sum f (h+h)) (sum f h + sum f h) := by
    unfold sum
    rw [pairFold plus f,joinFold plus]
    apply sumMod
    intro i hi he
    exact (Mod.refl _ _).add (flip i hi (Nat.le_trans he (Nat.le_add_right _ _)))
  have b : Mod q (sum f (h+h)) (sum (fun i => f (2*i)) h + sum (fun i => f (2*i)) h) := by
    rw [paritySum]
    unfold sum
    rw [reverseFold plus (fun i => f (2*i-1))]
    apply Mod.add _ (Mod.refl _ _)
    apply sumMod
    intro i hi he
    have ie : 2*i ≤ h+h := by rw [Nat.two_mul]; exact Nat.add_le_add he he
    have j : 2*(h+1-i)-1 = h+h+1-2*i := by
      rw [Nat.mul_sub,Nat.sub_sub,Nat.add_comm (2*i),← Nat.sub_sub, Nat.mul_succ,Nat.two_mul h, Nat.add_succ_sub_one]
    rw [j]
    exact flip _ (Nat.mul_pos (by decide) hi) ie
  have u2 := l.units 2 (small l.big (by decide) (by decide))
  have u3 := l.units 3 (small l.big (by decide) (by decide))
  have c := a.symm.trans b
  rw [← Int.two_mul,← Int.two_mul] at c
  have v := (u2.cancel c).left 4
  rw [sumLeft 4 (fun i => f (2*i))] at v
  have w : Mod q (4*sum f h) (sum f h) := by
    apply v.trans
    apply sumMod
    intro i hi he
    apply recipDouble l (hf _ hi (Nat.le_trans he (Nat.le_add_right _ _)))
    exact hf _ (Nat.mul_pos (by decide) hi) (by rw [Nat.two_mul]; exact Nat.add_le_add he he)
  have t : Mod q ((↑(3:Nat):Int)*sum f h) (↑(3:Nat)*0) := by
    unfold Mod at *
    rw [Int.mul_zero,Int.sub_zero,show (↑(3:Nat):Int) = 4-1 by rfl,Int.sub_mul,Int.one_mul]
    exact w
  exact (u3.cancel t).dvd
end Bala
#print axioms Bala.small
#print axioms Bala.level
#print axioms Bala.reciprocals
#print axioms Bala.flipDvd
#print axioms Bala.recipFlip
#print axioms Bala.recipDouble
#print axioms Bala.halfSquares
