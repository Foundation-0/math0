import Init

/-! Exact arithmetic inside the delayed sieve and its quotient estimate. -/
namespace Sieve25

def Hit (m q a : Nat) : Prop := q ≤ m ∧ m % q = a

theorem activation {m q a : Nat} (ha : a < q) :
    Hit m q a ↔ ∃ t : Nat, 1 ≤ t ∧ m = a + q*t := by
  constructor
  · rintro ⟨hm,h⟩
    have e := Nat.mod_add_div m q
    rw [h] at e
    refine ⟨m/q, ?_, e.symm⟩
    by_cases hz : m / q = 0
    · rw [hz, Nat.mul_zero] at e
      omega
    · exact Nat.pos_of_ne_zero hz
  · rintro ⟨t,ht,rfl⟩
    have h := Nat.mul_le_mul_left q ht
    rw [Nat.mul_one] at h
    exact ⟨by omega, by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]⟩

def red (d q : Nat) : Nat := d / Nat.gcd q d

theorem reduce {q : Nat} (hq : 0 < q) (d r : Nat) :
    d ∣ q*r ↔ red d q ∣ r := by
  have h : q*red d q = Nat.lcm q d := by
    unfold red
    rw [← Nat.mul_div_assoc q (Nat.gcd_dvd_right q d), Nat.lcm_eq_mul_div]
  constructor
  · intro hdiv
    apply Nat.dvd_of_mul_dvd_mul_left hq
    rw [h]
    exact Nat.lcm_dvd (Nat.dvd_mul_right q r) hdiv
  · intro hdiv
    have h' := Nat.mul_dvd_mul_left q hdiv
    rw [h] at h'
    exact Nat.dvd_trans (Nat.dvd_lcm_right q d) h'

theorem remainder {x y d : Nat} (h : x ≤ y) :
    x % d = y % d ↔ d ∣ y-x := by
  constructor
  · intro he
    have hy := Nat.mod_add_div y d
    have hx := Nat.mod_add_div x d
    rw [he] at hx
    rw [Nat.dvd_iff_mod_eq_zero]
    have sub : y - x = d * (y/d - x/d) := by rw [Nat.mul_sub]; omega
    rw [sub, Nat.mul_mod_right]
  · rintro ⟨k,hk⟩
    have : y = x + d*k := by omega
    rw [this, Nat.add_mul_mod_self_left]

/-- A common phase A = a + q B can be taken above the finite observation range.
Each earlier modulus is already active on the whole positive quotient. -/
theorem quotient {d q a t B : Nat} (ha : a < q) (hd : d < q)
    (ht : 1 ≤ t) (hb : t ≤ B) :
    Hit (a + q*t) d ((a + q*B) % d) ↔ red d q ∣ B-t := by
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have h := Nat.mul_le_mul_left q ht
  rw [Nat.mul_one] at h
  have le := Nat.mul_le_mul_left q hb
  unfold Hit
  rw [and_iff_right (show d ≤ a + q*t by omega), remainder (by omega),
      Nat.add_sub_add_left, ← Nat.mul_sub, reduce hq]

def First (D : Nat → Prop) (q n : Nat) : Prop :=
  D q ∧ q ∣ n ∧ ∀ d, D d → d < q → ¬ d ∣ n

def Avoid (D S : Nat → Prop) (q r : Nat) : Prop :=
  ∀ d, D d → d < q → S (red d q) → ¬ red d q ∣ r

/-- On a smooth residual integer it is exact to discard nonsmooth tests. -/
theorem freeze {D S : Nat → Prop} {q r : Nat}
    (hq : 0 < q) (mem : D q) (smooth : S r)
    (down : ∀ n k, S n → k ∣ n → S k) :
    First D q (q*r) ↔ Avoid D S q r := by
  constructor
  · intro hit d h lt _ hdiv
    exact hit.2.2 d h lt ((reduce hq d r).mpr hdiv)
  · intro ok
    refine ⟨mem, Nat.dvd_mul_right q r, ?_⟩
    intro d h lt hdiv
    have hr := (reduce hq d r).mp hdiv
    exact ok d h lt (down r _ smooth hr) hr

theorem avoid_down {D S : Nat → Prop} {q r s : Nat}
    (ok : Avoid D S q r) (h : s ∣ r) : Avoid D S q s := by
  intro d mem lt sm dv
  exact ok d mem lt sm (Nat.dvd_trans dv h)

theorem unique {D : Nat → Prop} {q p n : Nat}
    (u : First D q n) (v : First D p n) : p = q := by
  have a : ¬ p < q := fun lt => u.2.2 p v.1 lt v.2.1
  have b : ¬ q < p := fun lt => v.2.2 q u.1 lt u.2.1
  omega

/-- Integer sum majorizing the harmonic loss over dyadic quotient ranges. -/
def H (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => H w n + w / (n+1)

theorem segment (w m n : Nat) :
    H w (m+n) ≤ H w m + n * (w / (m+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, H, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add ih (Nat.div_le_div_left (by omega) (by omega))

theorem logloss (w j : Nat) : H w (2^j) ≤ (j+1)*w := by
  induction j with
  | zero => simp [H]
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_two, Nat.succ_mul (j+1)]
    apply Nat.le_trans (segment w _ _)
    apply Nat.add_le_add ih
    have h := Nat.mul_div_le w (2^j+1)
    rw [Nat.succ_mul] at h
    exact Nat.le_trans (Nat.le_add_right _ _) h

#print axioms activation
#print axioms quotient
#print axioms freeze
#print axioms unique
#print axioms avoid_down
#print axioms logloss
end Sieve25
