module

public import Bala.Carry

@[expose] public section

namespace Bala
variable {p q d k i n : Nat} {x y a b : Int}

theorem UnitMod.down (u : UnitMod a x) (h : b ∣ a) : UnitMod b x := by
  obtain ⟨z,hz⟩ := u
  exact ⟨z,Int.dvd_trans h hz⟩

theorem UnitMod.drop (u : UnitMod a x) (h : a ∣ x*y) : a ∣ y := by
  have e := Mod.zero h
  rw [← Int.mul_zero x] at e
  exact (u.cancel e).dvd

theorem splitOrder (p r i : Nat) :
    ∃ d k : Nat, p^r = d*k ∧ (∃ t : Nat, d = p^t) ∧ d ∣ i ∧
      (k = 1 ∨ ∃ u : Nat, i = d*u ∧ ¬p ∣ u) := by
  induction r generalizing i with
  | zero => exact ⟨1,1,rfl,⟨0,rfl⟩,Nat.one_dvd _,Or.inl rfl⟩
  | succ r ih =>
    by_cases h : p ∣ i
    · obtain ⟨j,rfl⟩ := h
      obtain ⟨d,k,e,⟨t,rfl⟩,v,w⟩ := ih j
      refine ⟨p*p^t,k,by rw [Nat.pow_succ,e]; ac_rfl,⟨t+1,by rw [Nat.pow_succ,Nat.mul_comm]⟩,
        Nat.mul_dvd_mul (Nat.dvd_refl _) v,?_⟩
      cases w with
      | inl w => exact Or.inl w
      | inr w =>
        obtain ⟨u,rfl,hu⟩ := w
        exact Or.inr ⟨u,(Nat.mul_assoc _ _ _).symm,hu⟩
    · exact ⟨1,_,(Nat.one_mul _).symm,⟨0,rfl⟩,Nat.one_dvd _,Or.inr ⟨i,(Nat.one_mul _).symm,h⟩⟩

theorem midCut (l : Level p d) (h : d ∣ 2*i+1) : Cut d i := by
  obtain ⟨j,hj⟩ := l.odd
  obtain ⟨t,ht⟩ := h
  have hle : j ≤ i := by
    have e := Nat.le_of_dvd (Nat.succ_pos _) (show d ∣ 2*i+1 from ⟨t,ht⟩)
    rw [hj,← Nat.two_mul] at e
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_succ_le_succ e) (by decide)
  have u := l.units 2 (small l.big (by decide) (by decide))
  have e : d ∣ 2*(i-j) := by
    rw [Nat.mul_sub,← Nat.add_sub_add_right (2*i) 1 (2*j)]
    exact Nat.dvd_sub ⟨t,ht⟩ (by rw [Nat.two_mul,← hj]; exact Nat.dvd_refl _)
  have ee := Int.ofNat_dvd.mpr e
  rw [Int.natCast_mul] at ee
  exact Or.inr ⟨i-j,j,Int.ofNat_dvd.mp (u.drop ee),hj,(Nat.sub_add_cancel hle).symm⟩

theorem lowerChange (l : Level p q) (e : q = d*k) (v : ∃ t : Nat, d = p^t)
    (_hi : d ∣ n) (hu : k = 1 ∨ ∃ u : Nat, n = d*u ∧ ¬p ∣ u)
    (hc : Level p d → Cut d i)
    (h : (q:Int)*q ∣ x) (hh : cube q ∣ (n:Int)*x) :
    Change p (q*q*q) i x := by
  have ed : q*q*q = q*q*k*d := by rw [e]; ac_rfl
  have nd : (d:Int) ≠ 0 := by
    obtain ⟨t,rfl⟩ := v
    exact Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide) l.big)))
  have a : (↑(q*q*k):Int) ∣ x := by
    cases hu with
    | inl he => rw [he,Nat.mul_one,Int.natCast_mul]; exact h
    | inr he =>
      obtain ⟨u,rfl,un⟩ := he
      have z : (d:Int)*↑(q*q*k) = cube q := by
        rw [← Int.natCast_mul,Nat.mul_comm d,← ed,Int.natCast_mul,Int.natCast_mul]
      rw [← z,Int.natCast_mul d u,Int.mul_assoc] at hh
      apply ((l.cubes u un).down (b:=↑(q*q*k)) _).drop (Int.dvd_of_mul_dvd_mul_left nd hh)
      change _ ∣ cube q
      rw [← z]
      exact Int.dvd_mul_left _ _
  obtain ⟨t,ht⟩ := v
  cases t with
  | zero =>
    rw [ht,Nat.pow_zero,Nat.mul_one] at ed
    exact Or.inl (ed.symm ▸ a)
  | succ t =>
    have dl : Level p d := ht.symm ▸ level l.prime l.big t
    exact Or.inr ⟨d,_,dl,by rw [ed]; exact Nat.dvd_mul_left _ _,hc dl,ed,a⟩

theorem changeByRate {r : Nat} (l : Level p (p^(r+1))) (i : Nat)
    (h : (↑(p^(r+1)):Int)*↑(p^(r+1)) ∣ x)
    (hh : cube ↑(p^(r+1)) ∣ (i:Int)*rate i*x) :
    Change p (p^(r+1)*p^(r+1)*p^(r+1)) i x := by
  by_cases hi : p ∣ i
  · have hu : ¬p ∣ 2*i+1 := fun v => small l.big (i:=1) (by decide) (by decide)
      ((Nat.dvd_add_iff_right (Nat.dvd_trans hi (Nat.dvd_mul_left i 2))).mpr v)
    obtain ⟨d,k,e,v,a,b⟩ := splitOrder p (r+1) i
    apply lowerChange l e v a b (fun _ => Or.inl a) h
    have z : rate i = (↑(2:Nat):Int)*↑(2*i+1) := by
      unfold rate
      rw [Int.natCast_add,Int.natCast_mul,Int.mul_add,← Int.mul_assoc,Int.natCast_one,Int.mul_one]
      rfl
    rw [Int.mul_comm (i:Int),Int.mul_assoc,z] at hh
    exact ((l.cubes 2 (small l.big (by decide) (by decide))).mul (l.cubes _ hu)).drop hh
  · obtain ⟨d,k,e,v,a,b⟩ := splitOrder p (r+1) (2*i+1)
    apply lowerChange l e v a b (fun dl => midCut dl a) h
    have z : rate i = (↑(2:Nat):Int)*↑(2*i+1) := by
      unfold rate
      rw [Int.natCast_add,Int.natCast_mul,Int.mul_add,← Int.mul_assoc,Int.natCast_one,Int.mul_one]
      rfl
    rw [z,← Int.mul_assoc,Int.mul_assoc _ (↑(2*i+1):Int)] at hh
    exact ((l.cubes _ hi).mul (l.cubes 2 (small l.big (by decide) (by decide)))).drop hh
end Bala
#print axioms Bala.UnitMod.down
#print axioms Bala.UnitMod.drop
#print axioms Bala.splitOrder
#print axioms Bala.midCut
#print axioms Bala.lowerChange
#print axioms Bala.changeByRate
