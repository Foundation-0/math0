module

public import Bala.Binomial

@[expose] public section

namespace Bala
def terms (f : Nat → Int) (n : Nat) := f 0 + sum f n
def B (M : Int) (s N : Nat) (c : Int) : Int :=
  terms (fun k => c^(N-k) * choose N k * bin M (s*k) * central k) N
def v (m : Int) (s N : Nat) (c : Int) : Int := B (m*N) s N c

structure Base where
  num : Int
  den : Nat
  pos : 0 < den
  reduced : ∀ d : Nat, d ∣ num.natAbs → d ∣ den → d = 1

/-- Numerator over the common denominator den^N. -/
def cleared (m : Int) (s N : Nat) (a b : Int) : Int :=
  terms (fun k => a^(N-k) * b^k * choose N k * bin (m*N) (s*k) * central k) N
def vQ (m : Int) (s N : Nat) (c : Base) : Int × Nat :=
  (cleared m s N c.num c.den, c.den^N)

def Tower (s : Nat) (c : Int) : Prop :=
  ∀ (m : Int) (p n r : Nat), Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    (p:Int)^(3*r) ∣ v m s (n*p^r) c - v m s (n*p^(r-1)) c

def TowerQ (s : Nat) (c : Base) : Prop :=
  ∀ (m : Int) (p n r : Nat), Prime p → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    let x := vQ m s (n*p^r) c
    let y := vQ m s (n*p^(r-1)) c
    let D := x.2*y.2
    ∃ u : Int, ¬ (p:Int) ∣ u ∧
      (p:Int)^(3*r) * D ∣ u * (x.1*y.2-y.1*x.2)

theorem termsEq {f g : Nat → Int} {n : Nat} (h : ∀ k, k ≤ n → f k = g k) :
    terms f n = terms g n := by
  unfold terms sum
  rw [h 0 (Nat.zero_le _),foldEq (f:=f) (g:=g) (fun i _ he => h i he)]

theorem clearedOne (m a : Int) (s n : Nat) : cleared m s n a 1 = v m s n a := by
  unfold cleared v B
  apply termsEq
  intro i _
  rw [Int.one_pow,Int.mul_one]

theorem lastTerm (f : Nat → Int) (n : Nat) (h : ∀ k, k < n → f k = 0) :
    terms f n = f n := by
  cases n with
  | zero => exact Int.add_zero _
  | succ n =>
    have z (i) (hi : i ≤ n) : sum f i = 0 := by
      induction i with
      | zero => rfl
      | succ k ih =>
        change sum f k + f (k+1) = 0
        rw [ih (Nat.le_of_succ_le hi),h _ (Nat.lt_succ_of_le hi),Int.add_zero]
    change f 0 + (sum f n + f (n+1)) = _
    rw [h _ (Nat.succ_pos _),z _ (Nat.le_refl _),Int.zero_add,Int.zero_add]

theorem endpoint (M : Int) (s N : Nat) : B M s N 0 = bin M (s*N) * central N := by
  unfold B
  rw [lastTerm]
  · rw [Nat.sub_self,Int.pow_zero,diagonal,Int.one_mul,Int.one_mul]
  · intro k hk
    rw [Int.zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hk)),Int.zero_mul,Int.zero_mul,Int.zero_mul]

theorem centralScale {p q n : Nat} (l : Level p q) (hn : q ∣ p*n) :
    Mod (cube q) (central (p*n)) (central n) := by
  unfold central
  rw [Int.natCast_mul]
  apply jacobsthal l hn
  rw [← Int.natCast_mul]
  exact Int.ofNat_dvd.mpr hn

theorem endpointScale {p q n : Nat} {M : Int} (s : Nat) (l : Level p q)
    (hn : q ∣ p*n) (hm : (q:Int) ∣ p*M) :
    Mod (cube q) (B (p*M) s (p*n) 0) (B M s n 0) := by
  rw [endpoint,endpoint,Nat.mul_left_comm s p]
  have h : q ∣ p*(s*n) := by
    rw [Nat.mul_left_comm p]
    exact Nat.dvd_trans hn (Nat.dvd_mul_left _ _)
  exact (jacobsthal l h hm).mul (centralScale l hn)

theorem modulus (p r : Nat) : (p:Int)^(3*r) = cube (p^r : Nat) := by
  rw [Nat.mul_comm,Int.pow_mul,Int.natCast_pow]
  unfold cube
  rw [Int.pow_succ,Int.pow_succ,Int.pow_one]

theorem zeroTower (s : Nat) : Tower s 0 := by
  intro m p n r hp hb _ hr
  cases r with
  | zero => exact False.elim (Nat.not_le_of_gt (Nat.succ_pos _) hr)
  | succ r =>
    rw [modulus,Nat.succ_sub_one]
    have e : n*p^(r+1) = p*(n*p^r) := by rw [Nat.pow_succ]; ac_rfl
    have h : p^(r+1) ∣ p*(n*p^r) := by rw [← e]; exact Nat.dvd_mul_left _ _
    unfold v
    rw [e,Int.natCast_mul p,Int.mul_left_comm m]
    apply endpointScale s (level hp hb r) h
    rw [Int.mul_left_comm,← Int.natCast_mul]
    exact Int.dvd_trans (Int.ofNat_dvd.mpr h) (Int.dvd_mul_left _ _)
end Bala
#print axioms Bala.termsEq
#print axioms Bala.clearedOne
#print axioms Bala.lastTerm
#print axioms Bala.endpoint
#print axioms Bala.centralScale
#print axioms Bala.endpointScale
#print axioms Bala.modulus
#print axioms Bala.zeroTower
