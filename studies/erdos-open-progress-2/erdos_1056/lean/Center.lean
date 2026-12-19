import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

/-! Primes producing two equal-length central blocks for the positive-index
form of Erdős problem 1056. -/

namespace Center

/-- The product of the first `d` positive odd integers. -/
def odds : ℕ → ℕ
  | 0 => 1
  | d + 1 => (2*d + 1) * odds d

private theorem has_factor (n : ℕ) :
    n % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p, hp, h, dvd_refl _⟩
  | mul a b ha hb =>
    intro h
    rw [Nat.mul_mod] at h
    have h' : a % 4 = 3 ∨ b % 4 = 3 := by
      by_contra hc
      have h1 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 := by omega
      rcases h1 with h1|h1|h1 <;> rw [h1] at h <;> omega
    rcases h' with h' | h'
    · obtain ⟨p,hp,hr,hd⟩ := ha h'
      exact ⟨p,hp,hr,dvd_mul_of_dvd_left hd _⟩
    · obtain ⟨p,hp,hr,hd⟩ := hb h'
      exact ⟨p,hp,hr,dvd_mul_of_dvd_right hd _⟩

private theorem major (d : ℕ) (hd : 3 ≤ d) : 2^d ≤ odds d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ', odds]
    exact Nat.mul_le_mul (by omega) ih

private theorem mod_four (j : ℕ) : odds (4*j+2) % 4 = 3 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 4*(j+1)+2 = 4*j+2+1+1+1+1 by omega, odds, odds, odds, odds]
    set d := 4*j+2
    rw [Nat.mul_mod, Nat.mul_mod (2*(d+1+1)+1),
      Nat.mul_mod (2*(d+1)+1), Nat.mul_mod (2*d+1), ih]
    rw [show (2*(d+1+1+1)+1)%4 = 3 by omega,
        show (2*(d+1+1)+1)%4 = 1 by omega,
        show (2*(d+1)+1)%4 = 3 by omega,
        show (2*d+1)%4 = 1 by omega]

private theorem short_dvd (d p : ℕ) (hr : p % 4 = 3) (hl : p ≤ 2*d) :
    p ∣ odds d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [odds]
    by_cases h : p ≤ 2*d
    · exact dvd_mul_of_dvd_right (ih h) _
    · exact dvd_mul_of_dvd_left (dvd_of_eq (by omega)) _

/-- A prime divisor long enough to leave room on both sides of the center. -/
theorem prime_for_distance (d : ℕ) (hd : d % 12 = 6) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ 2*d+7 ≤ p ∧ p ∣ odds d - 2^d := by
  have hmaj := major d (by omega)
  have hr : odds d % 4 = 3 := by
    obtain ⟨j,hj⟩ : ∃ j, d = 4*j+2 := ⟨d/4,by omega⟩
    rw [hj, mod_four]
  have hh : 4 ∣ 2^d := Nat.pow_dvd_pow 2 (show 2 ≤ d by omega)
  obtain ⟨p,hp,hrp,hpd⟩ := has_factor (odds d - 2^d) (by omega)
  have hge : 2*d < p := by
    by_contra! hc
    have hs := short_dvd d p hrp hc
    have hdv : p ∣ 2^d := by
      have he : odds d - 2^d + 2^d = odds d := by omega
      exact (Nat.dvd_add_right hpd).mp (he.symm ▸ hs)
    have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow hdv)
    omega
  have hne : p ≠ 2*d+3 := by
    intro hc
    have h3 : 3 ∣ p := by omega
    have := hp.eq_one_or_self_of_dvd 3 h3
    omega
  exact ⟨p, hp, hrp, by omega, hpd⟩

private theorem half_desc (m p d : ℕ) (hm : p = 2*m+1) (hd : d ≤ m) :
    (2 : ZMod p)^d * (m.descFactorial d : ZMod p) = (-1)^d * odds d := by
  induction d with
  | zero => simp [odds]
  | succ d ih =>
    have hdm : d ≤ m := by omega
    have htwo : (2 : ZMod p) * m + 1 = 0 := by
      simpa only [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
        using (ZMod.natCast_self p)
    have he : (2 : ZMod p) * ((m : ZMod p) - d) = -(2*d + 1) := by
      rw [mul_sub, show (2 : ZMod p) * m = -1 from eq_neg_of_add_eq_zero_left htwo]
      ring
    rw [Nat.descFactorial_succ, odds, pow_succ', pow_succ' (-1)]
    push_cast
    rw [Nat.cast_sub hdm]
    calc
      _ = (2 * ((m : ZMod p) - d)) * (2^d * m.descFactorial d) := by ring
      _ = _ := by rw [ih hdm, he]; ring

/-- Clearing powers of two converts the integer divisibility to a factorial identity. -/
theorem half_transfer (p m d : ℕ) [Fact p.Prime] (hm : p = 2*m+1)
    (hd : d ≤ m) (hg : 3 ≤ d) (he : Even d) (hpd : p ∣ odds d - 2^d) :
    ((m-d).factorial : ZMod p) = (m.factorial : ZMod p) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp hn)
  have hcast : (2 : ZMod p)^d = (odds d : ZMod p) := by
    have ha := (Nat.modEq_iff_dvd' (major d hg)).mpr hpd
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr ha
  have h := half_desc m p d hm hd
  rw [he.neg_one_pow, one_mul, ← hcast] at h
  have ho := mul_left_cancel₀ (pow_ne_zero d htwo) (h.trans (mul_one _).symm)
  rw [← Nat.factorial_mul_descFactorial hd, Nat.cast_mul, ho, mul_one]

private theorem end_desc (p d : ℕ) (hd : d ≤ p-1) :
    ((p-1).descFactorial d : ZMod p) = (-1)^d * (d.factorial : ZMod p) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : d+1 ≤ p := by omega
    have hv : p-1-d = p-(d+1) := by omega
    rw [Nat.descFactorial_succ, Nat.factorial_succ, hv, Nat.cast_mul, Nat.cast_sub hlt,
      ZMod.natCast_self, ih (by omega), Nat.cast_mul, pow_succ]
    ring

/-- Wilson reflection on an odd index. -/
theorem mirror (p d : ℕ) [Fact p.Prime] (hd : d ≤ p-1) (ho : Odd d) :
    ((p-1-d).factorial : ZMod p) * d.factorial = 1 := by
  have h := ZMod.wilsons_lemma p
  rw [← Nat.factorial_mul_descFactorial hd, Nat.cast_mul, end_desc p d hd, ho.neg_one_pow] at h
  simpa using h

/-- The center gives a tetrad at residue `−1` or five hits at residue `1`.
The inequalities keep every listed endpoint positive, distinct and below `p`. -/
def Hits (p m d : ℕ) : Prop :=
  1 < m-d ∧ m-d < m ∧ m < m+d ∧ m+d < p-2 ∧ p-2 < p-1 ∧ p-1 < p ∧
  ((m-d).factorial : ZMod p) = (m.factorial : ZMod p) ∧
  ((m+d).factorial : ZMod p) = (m.factorial : ZMod p) ∧
  (((m.factorial : ZMod p) = 1 ∧
    ((1 : ℕ).factorial : ZMod p) = 1 ∧ ((p-2).factorial : ZMod p) = 1) ∨
   ((m.factorial : ZMod p) = -1 ∧ ((p-1).factorial : ZMod p) = -1))

theorem hits_of_prime (p m d : ℕ) [Fact p.Prime] (hp : p % 4 = 3)
    (hm : p = 2*m+1) (hl : 2*d+7 ≤ p) (hd : d % 12 = 6)
    (hpd : p ∣ odds d - 2^d) : Hits p m d := by
  have ha := half_transfer p m d hm (by omega) (by omega) (Nat.even_iff.mpr (by omega)) hpd
  have hs := mirror p m (by omega) (Nat.odd_iff.mpr (by omega))
  rw [show p-1-m = m by omega] at hs
  have hn : (m.factorial : ZMod p) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    exact zero_ne_one hs
  have hb := mirror p (m-d) (by omega) (Nat.odd_iff.mpr (by omega))
  rw [show p-1-(m-d) = m+d by omega, ha] at hb
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    ha, mul_right_cancel₀ hn (hb.trans hs.symm), ?_⟩
  rw [← pow_two] at hs
  rcases sq_eq_one_iff.mp hs with h | h
  · have hw := mirror p 1 (by omega) (by decide)
    rw [show p-1-1 = p-2 by omega] at hw
    exact Or.inl ⟨h, by simp, by simpa using hw⟩
  · exact Or.inr ⟨h, ZMod.wilsons_lemma p⟩

/-- Every prescribed distance `6 mod 12` occurs at a prime `3 mod 4`. -/
theorem central (d : ℕ) (hd : d % 12 = 6) :
    ∃ p m : ℕ, p.Prime ∧ p % 4 = 3 ∧ p = 2*m+1 ∧ 2*d+7 ≤ p ∧
      p ∣ odds d - 2^d ∧ Hits p m d := by
  obtain ⟨p,hp,hr,hl,hpd⟩ := prime_for_distance d hd
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨p,p/2,hp,hr,by omega,hl,hpd,hits_of_prime p (p/2) d hr (by omega) hl hd hpd⟩

/-- Both the distance and the witnessing prime can be taken arbitrarily large. -/
theorem unbounded (N : ℕ) :
    ∃ p m d : ℕ, N < d ∧ N < p ∧ p.Prime ∧ p % 4 = 3 ∧ p = 2*m+1 ∧ Hits p m d := by
  obtain ⟨p,m,hp,hr,hm,hl,_,hh⟩ := central (12*N+6) (by omega)
  exact ⟨p,m,12*N+6,by omega,by omega,hp,hr,hm,hh⟩

#print axioms central
#print axioms unbounded
end Center
