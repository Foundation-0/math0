module

public import Init

@[expose] public section

namespace Bala
/-- Ordinary natural primality, using the positive divisors. -/
def Prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def Mod (d x y : Int) := d ∣ x - y
variable {d a b c e : Int}
theorem Mod.refl (d a : Int) : Mod d a a := by
  unfold Mod
  rw [Int.sub_self]
  exact Int.dvd_zero _
theorem Mod.symm (h : Mod d a b) : Mod d b a := by
  show d ∣ b - a
  rw [← Int.neg_sub]
  exact Int.dvd_neg.mpr h
theorem Mod.trans (h : Mod d a b) (k : Mod d b c) : Mod d a c := by
  have t := Int.dvd_add h k
  rw [← Int.add_sub_assoc, Int.sub_add_cancel] at t
  exact t
theorem Mod.add (h : Mod d a b) (k : Mod d c e) : Mod d (a+c) (b+e) := by
  have t := Int.dvd_add h k
  unfold Mod
  rw [show a+c-(b+e) = a-b+(c-e) by simp only [Int.sub_eq_add_neg, Int.neg_add]; ac_rfl]
  exact t
theorem Mod.right (h : Mod d a b) (x : Int) : Mod d (a*x) (b*x) := by
  show d ∣ a*x-b*x
  rw [← Int.sub_mul]
  exact Int.dvd_trans h (Int.dvd_mul_right _ _)
theorem Mod.left (h : Mod d a b) (x : Int) : Mod d (x*a) (x*b) := by
  rw [Int.mul_comm x, Int.mul_comm x]
  exact h.right x
theorem Mod.mul (h : Mod d a b) (k : Mod d c e) : Mod d (a*c) (b*e) :=
  (h.right _).trans (k.left _)
theorem Mod.zero (h : d ∣ a) : Mod d a 0 := by
  unfold Mod
  rw [Int.sub_zero]
  exact h
theorem Mod.dvd (h : Mod d a 0) : d ∣ a := by
  unfold Mod at h
  rw [Int.sub_zero] at h
  exact h
theorem Mod.scale (h : Mod d a b) {x y : Int} (hx : y ∣ x) : Mod (y*d) (x*a) (x*b) := by
  unfold Mod
  rw [← Int.mul_sub]
  exact Int.mul_dvd_mul hx h

private theorem bezout (a b : Nat) (u : ∀ d : Nat, d ∣ a → d ∣ b → d = 1) :
    ∃ x y : Int, (a:Int)*x + (b:Int)*y = 1 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    cases b with
    | zero =>
      rw [u a (Nat.dvd_refl _) (Nat.dvd_zero _)]
      exact ⟨1,0,rfl⟩
    | succ b =>
      have h := Nat.mod_add_div a (b+1)
      obtain ⟨x,y,xy⟩ := ih (a%(b+1)) (Nat.mod_lt _ (Nat.succ_pos _)) (b+1) (by
        intro d hd he
        apply u d _ hd
        rw [← h]
        exact Nat.dvd_add he (Nat.dvd_trans hd (Nat.dvd_mul_right _ _)))
      refine ⟨y, x - ↑(a/(b+1))*y, ?_⟩
      have hh := congrArg (fun n : Nat => (n:Int)) h
      change ↑(a%(b+1)+(b+1)*(a/(b+1))) = (a:Int) at hh
      rw [Int.natCast_add, Int.natCast_mul] at hh
      rw [← hh, Int.add_mul, Int.mul_sub, ← Int.mul_assoc, Int.add_comm, Int.add_comm _ ((↑(b+1):Int)*↑(a/(b+1))*y),
        ← Int.add_assoc, Int.sub_add_cancel]
      exact xy

def UnitMod (d a : Int) := ∃ x, Mod d (a*x) 1

theorem Prime.unit {p i : Nat} (hp : Prime p) (hi : ¬ p ∣ i) : UnitMod p i := by
  obtain ⟨x,y,h⟩ := bezout i p (by
    intro d hd he
    cases hp.2 d he with
    | inl h => exact h
    | inr h => exact False.elim (hi (h ▸ hd)))
  refine ⟨x, -y, ?_⟩
  rw [← h, Int.mul_neg, ← Int.sub_sub, Int.sub_self, Int.zero_sub]

theorem UnitMod.lift (h : UnitMod d a) (r : Nat) : UnitMod (d^r) a := by
  induction r with
  | zero =>
    rw [Int.pow_zero]
    exact ⟨0, Int.one_dvd _⟩
  | succ r ih =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := ih
    refine ⟨y - (a*y-1)*x, ?_⟩
    unfold Mod
    rw [Int.pow_succ, Int.mul_sub, Int.mul_left_comm a, Int.sub_sub, Int.add_comm _ 1,
       ← Int.sub_sub, show a*y-1-(a*y-1)*(a*x) = (a*y-1)*(1-a*x) by rw [Int.mul_sub,Int.mul_one]]
    exact Int.mul_dvd_mul hy hx.symm

theorem UnitMod.mul (h : UnitMod d a) (k : UnitMod d b) : UnitMod d (a*b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨x*y, ?_⟩
  rw [show a*b*(x*y) = a*x*(b*y) by ac_rfl]
  exact hx.mul hy

theorem UnitMod.cancel (u : UnitMod d a) (h : Mod d (a*b) (a*c)) : Mod d b c := by
  obtain ⟨x,hx⟩ := u
  have t := h.left x
  rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm x a] at t
  have v := ((hx.right b).symm.trans t).trans (hx.right c)
  rw [Int.one_mul, Int.one_mul] at v
  exact v
end Bala
#print axioms Bala.Mod.refl
#print axioms Bala.Mod.symm
#print axioms Bala.Mod.trans
#print axioms Bala.Mod.add
#print axioms Bala.Mod.right
#print axioms Bala.Mod.left
#print axioms Bala.Mod.mul
#print axioms Bala.Mod.zero
#print axioms Bala.Mod.dvd
#print axioms Bala.Mod.scale
#print axioms Bala.Prime.unit
#print axioms Bala.UnitMod.lift
#print axioms Bala.UnitMod.mul
#print axioms Bala.UnitMod.cancel
#print axioms Bala.bezout
