module

public import Bala.Translate

@[expose] public section

namespace Bala

theorem beforeEnd (n : Nat) : choose (↑(n+1):Int) n = ↑(n+1) := by
  have t := chooseRaise (↑(n+1)) n
  rw [diagonal,Int.mul_one,Int.natCast_succ,Int.add_comm (n:Int),Int.add_sub_cancel,Int.one_mul] at t
  rw [Int.natCast_succ,Int.add_comm]; exact t.symm

theorem beforeTwo (n : Nat) : (↑(n+2):Int) ∣ 2*choose (↑(n+2):Int) n := by
  have t := chooseStep (n+1) n
  rw [show (↑(n+2):Int)-n = 2 by rw [Int.natCast_add,Int.add_comm,Int.add_sub_cancel]; rfl] at t
  exact ⟨_,t⟩

/-- Keep the two highest indices. In the quadratic term the binomial
coefficient supplies a further factor q after multiplication by 2. -/
theorem linearApprox {N : Nat} {z q u : Int} (g : Nat → Int) (hn : 0 < N)
    (hd : q ∣ N) (hz : 5*q ∣ z) (ha : u ∣ z) (hu : UnitMod (q*q*u*5) 2) :
    Mod (q*q*u*5) (translate z g N) (g N+z*↑N*g (N-1)) := by
  let D := q*q*u*5
  let f (i : Nat) := z^(N-i)*choose N i*g i
  have aux (i : Nat) (hi : i+2 ≤ N) : D ∣ f i := by
    unfold f
    suffices D ∣ z^(N-i)*choose N i from Int.dvd_trans this (Int.dvd_mul_right _ _)
    have e : 2 ≤ N-i := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hi)
    cases Nat.eq_or_lt_of_le e with
    | inl h =>
      have v : N = i+2 := by rw [h,Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right _ _) hi)]
      apply hu.drop
      rw [← h,Int.pow_succ,Int.pow_one,Int.mul_left_comm 2]
      have w : q ∣ 2*choose N i := Int.dvd_trans hd (by rw [v]; exact beforeTwo _)
      rw [show q*q*u*5 = 5*q*u*q by ac_rfl]
      exact Int.mul_dvd_mul (Int.mul_dvd_mul hz ha) w
    | inr h =>
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ N-i from h)
      rw [hk,Int.pow_add]
      have v := Int.mul_dvd_mul (Int.mul_dvd_mul hz ha) (Int.dvd_trans (Int.dvd_mul_left _ q) hz)
      rw [show 5*q*u*q = D by unfold D; ac_rfl] at v
      exact Int.dvd_trans (Int.dvd_trans (by rw [Int.pow_succ,Int.pow_succ,Int.pow_one]; exact v : D ∣ z^3)
        (Int.dvd_mul_right _ _)) (Int.dvd_mul_right _ _)
  have a (k) (hk : k+1 = N) : Mod D (terms f k) (f k) := by
    cases k with
    | zero => rw [termsZero]; exact Mod.refl _ _
    | succ k =>
      have w (i) (hi : i ≤ k) : D ∣ terms f i := by
        induction i with
        | zero => rw [termsZero]; exact aux 0 (by rw [← hk]; exact Nat.add_le_add_right hi 2)
        | succ i ih =>
          rw [termsStep]
          exact Int.dvd_add (ih (Nat.le_of_succ_le hi)) (aux _ (by rw [← hk]; exact Nat.add_le_add_right hi 2))
      rw [termsStep]
      unfold Mod
      rw [Int.add_sub_cancel]
      exact w k (Nat.le_refl _)
  have e := Nat.sub_add_cancel hn
  have t := (a _ e).add (Mod.refl _ (f N))
  have et : terms f N = terms f (N-1) + f N := by have v := termsStep f (N-1); rw [e] at v; exact v
  rw [← et] at t
  have top : f N = g N := by
    unfold f
    rw [diagonal,Nat.sub_self,Int.pow_zero,Int.mul_one,Int.one_mul]
  have b : f (N-1) = z*↑N*g (N-1) := by
    unfold f
    rw [Nat.sub_sub_self hn,Int.pow_one]
    have w := beforeEnd (N-1)
    rw [e] at w
    rw [w]
  rw [top,b,Int.add_comm (z*_ * _)] at t
  exact t

theorem zeroTranslate (s N : Nat) (z : Int) : v 0 s N z = translate z central N := by
  unfold v B translate
  apply termsEq
  intro i _
  rw [Int.zero_mul,zeroBin,Int.mul_one]

theorem pertApprox {s N : Nat} {z q : Int} (hn : 0 < N)
    (hd : q ∣ N) (hz : 5*q ∣ z) (hu : UnitMod (q*q*(5*q)*5) 2) :
    Mod (q*q*(5*q)*5) (v 0 s N z) (central N+z*↑N*central (N-1)) := by
  rw [zeroTranslate]
  exact linearApprox central hn hd hz hz hu
end Bala
#print axioms Bala.linearApprox
#print axioms Bala.zeroTranslate
#print axioms Bala.pertApprox
#print axioms Bala.beforeEnd
#print axioms Bala.beforeTwo
