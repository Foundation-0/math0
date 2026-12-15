module

public import Bala.Signed

@[expose] public section

namespace Bala
variable {p s n t : Nat} {a : Int}

theorem negVanish (t k : Nat) (ht : 0 < t) (hk : t ≤ k) : bin (-(t:Int)) k = 0 := by
  have e : rise (-(t:Int)) k = 0 := by
    induction hk with
    | refl =>
      cases t with
      | zero => exact False.elim (Nat.lt_irrefl _ ht)
      | succ t =>
        change rise _ t * (-↑(t+1)+↑(t+1)) = _
        rw [Int.add_left_neg,Int.mul_zero]
    | step _ ih =>
      rw [rise,prod,fold]
      unfold rise prod at ih
      rw [ih,Int.zero_mul]
  unfold bin
  rw [e,Int.zero_ediv]

theorem lastUnit (hp : Prime p) (hb : 5 ≤ p) (hs : s < n) (hn : n ≤ s+p) (hd : p ∣ n) :
    ¬(p:Int) ∣ bin (-(n:Int)) s := by
  intro h
  have z (k : Nat) (lo : s ≤ k) (hi : k < n) : (p:Int) ∣ bin (-(n:Int)) k := by
    induction lo with
    | refl => exact h
    | @step k lo ih =>
      have u : ¬p ∣ k+1 := by
        intro v
        have w := Nat.dvd_sub hd v
        apply Nat.not_le_of_gt _ (Nat.le_of_dvd (Nat.sub_pos_of_lt hi) w)
        apply Nat.sub_lt_left_of_lt_add (Nat.le_of_lt hi)
        exact Nat.lt_of_le_of_lt hn (Nat.add_lt_add_right (Nat.lt_succ_of_le lo) _)
      apply (hp.unit u).drop
      rw [binStep]
      exact Int.dvd_trans (ih (Nat.lt_trans (Nat.lt_succ_self _) hi)) (Int.dvd_mul_left _ _)
  cases n with
  | zero => exact Nat.not_lt_zero s hs
  | succ n =>
    have e := negativeChoose 1 n
    unfold choose at e
    rw [Int.sub_self,zeroBin,Int.mul_one,Int.sub_eq_add_neg,← Int.neg_add,Int.add_comm 1,← Int.natCast_succ] at e
    have d := z n (Nat.le_of_lt_succ hs) (Nat.lt_succ_self _)
    rw [e] at d
    have u : UnitMod (p:Int) (-1) := ⟨-1,Mod.refl _ 1⟩
    have b := (u.pow n).drop (y:=1) (by rw [Int.mul_one]; exact d)
    exact small hb (i:=1) (by decide) (by decide) (Int.ofNat_dvd.mp b)

theorem shortB (a : Int) (ht : 0 < t) (hn : 0 < n) (h : t ≤ s+s) :
    B (-(t:Int)) s n a = a^n + a^(n-1)*↑n*bin (-(t:Int)) s*2 := by
  let f (i : Nat) := a^(n-i)*choose n i*bin (-(t:Int)) (s*i)*central i
  have z (i : Nat) : f (i+2) = 0 := by
    have b : t ≤ s*(i+2) := by
      rw [Nat.mul_add,Nat.mul_two]
      exact Nat.le_trans h (Nat.le_add_left _ _)
    unfold f
    rw [negVanish _ _ ht b,Int.mul_zero,Int.zero_mul]
  have c (i : Nat) : terms f (i+1) = f 0 + f 1 := by
    induction i with
    | zero => rw [termsStep,termsZero]
    | succ i ih => rw [termsStep,ih,z,Int.add_zero]
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  change terms f n = _
  conv => lhs; arg 2; rw [e]
  rw [c]
  unfold f
  have w := chooseIndex n 0
  rw [show choose (↑n-1) 0 = 1 by rfl,Int.mul_one,Int.natCast_one,Int.one_mul] at w
  rw [Nat.mul_zero,Nat.mul_one,Nat.sub_zero,show choose n 0 = 1 by rfl,
    show bin (-(t:Int)) 0 = 1 by rfl,show central 0 = 1 by rfl,
    Int.mul_one,Int.mul_one,Int.mul_one,w]
  rfl

def First (s p : Nat) (a : Int) (m : Int) :=
  Mod ((p:Int)^3) (v m s p a) (v m s 1 a)

theorem firstWall (hp : Prime p) (hb : 5 ≤ p) (hs : p ≤ s) (ha : ¬ (p:Int) ∣ a)
    (h : ∀ m, First s p a m) : False := by
  let t := s/p+1
  have pp : 0 < p := Nat.lt_of_lt_of_le (by decide) hb
  have ts : t ≤ s := Nat.div_lt_self (Nat.lt_of_lt_of_le pp hs) (Nat.lt_of_lt_of_le (by decide) hb)
  have b : p*t ≤ s+p := by rw [Nat.mul_succ]; exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have c : s < p*t := Nat.lt_mul_div_succ s pp
  have z (u : Nat) (hu : 0 < u) (us : u ≤ s) (ub : p*u ≤ s+s) :
      Mod ((p:Int)^3) (a^p+a^(p-1)*↑p*bin (-↑(p*u)) s*2) a := by
    have v := h (-(u:Int))
    unfold First Bala.v at v
    rw [Int.neg_mul,Int.mul_comm (u:Int),← Int.natCast_mul,Int.natCast_one,Int.mul_one,
      shortB a (Nat.mul_pos pp hu) pp ub,shortB a hu (Nat.succ_pos _) (Nat.le_trans us (Nat.le_add_right _ _)),
      negVanish _ _ hu us,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.pow_one] at v
    exact v
  have o := z 1 (Nat.succ_pos _) (Nat.le_trans pp hs)
    (by rw [Nat.mul_one]; exact Nat.le_trans hs (Nat.le_add_right _ _))
  rw [Nat.mul_one,negVanish _ _ pp hs,Int.mul_zero,Int.zero_mul,Int.add_zero] at o
  have w := (z t (Nat.succ_pos _) ts (Nat.le_trans b (Nat.add_le_add_left hs _))).trans o.symm
  unfold Mod at w
  rw [Int.add_comm,Int.add_sub_cancel,Int.pow_succ,Int.mul_comm _ (p:Int),
    Int.mul_comm (a^_),Int.mul_assoc (p:Int) (a^_),Int.mul_assoc (p:Int) (a^_*_)] at w
  have d := Int.dvd_of_mul_dvd_mul_left (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt pp)) w
  have dd := Int.dvd_trans (show (p:Int) ∣ (p:Int)^2 by rw [Int.pow_succ]; exact Int.dvd_mul_left _ _) d
  rw [Int.mul_right_comm] at dd
  have u := ((signedUnit hp ha).pow (p-1)).mul (hp.unit (small hb (i:=2) (by decide) (by decide)))
  exact lastUnit hp hb c b (Nat.dvd_mul_right _ _) (u.drop dd)
end Bala
#print axioms Bala.firstWall
#print axioms Bala.negVanish
#print axioms Bala.lastUnit
#print axioms Bala.shortB
