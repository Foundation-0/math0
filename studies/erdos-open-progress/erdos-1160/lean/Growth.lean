import Std

namespace HeughGrowth

theorem highMargin (a : Nat) (ha : 64 ≤ a) :
    3507*a + 18704 < 60*a*a := by
  have h : 3840 ≤ 60*a := by omega
  have := Nat.mul_le_mul_right a h
  omega

theorem slope (a : Nat) (ha : 64 ≤ a) :
    315*a + 2240 < 18*a*a := by
  have h : 1152 ≤ 18*a := by omega
  have := Nat.mul_le_mul_right a h
  omega

theorem gain (a : Nat) (ha : 64 ≤ a) : 28*(2*a+1) ≤ a*a + 28 := by
  have := Nat.mul_le_mul_right a ha
  omega

def units : Nat := 5 * 2^10

def score (n a b u v lo hi : Nat) : Nat :=
  let rest := n-a-u
  let tower := 28*b*(n-a)*n
  let q := b*(b+hi)
  let lifts := 28*rest*(q + v*(v-lo) + min b v*(rest-lo))
  let idx := 7*hi*(17*n + 16*v + 64*hi - 24*a) + 2*n*n
  let bound := min (28*(q-2*u*lo)) idx
  let rooted := 7*(n+16*hi)*hi*hi + (v-lo)*bound + lifts
  let fixed := 14*(5*n+8*hi)*hi*hi + 2*hi*n*n
  27*(min tower rooted + fixed)

def strip (a b u v lo hi : Nat) : Bool :=
  decide (score units a b u v lo hi < 112*units*units*units)

def band (a b u v : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    let lo := k*5
    (decide (v < lo) || strip a b u v lo (min v (lo+5))) && band a b u v k

def allPass (x y pitch : Nat) : Nat → Bool
  | 0 => false
  | k+1 =>
    let n := units
    let p := pitch / 2
    decide (n < x+y) || band x (x+3*pitch) y (min (y+5*pitch) (n-x)) 16 ||
      (allPass x y p k && allPass (x+3*p) y p k &&
       allPass x (y+5*p) p k && allPass (x+3*p) (y+5*p) p k)

private theorem mm {a b c d : Nat} (h : a ≤ b) (k : c ≤ d) :
    min a c ≤ min b d := by omega
private theorem ss {a b c d : Nat} (h : a ≤ b) (k : d ≤ c) :
    a - c ≤ b - d := by omega

set_option maxHeartbeats 700000 in
theorem boxDominates (n x y z l r b t u v : Nat)
    (xl : l ≤ x) (xr : x ≤ r) (yb : b ≤ y) (yt : y ≤ t) (zu : u ≤ z) (zv : z ≤ v) :
    score n x x y y z z ≤ score n l r b t u v := by
  unfold score
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply mm | apply ss | apply Nat.mul_le_mul

private theorem minMul (b c a : Nat) : min (b*a) (c*a) = min b c * a := by
  by_cases h : b ≤ c
  · rw [Nat.min_eq_left h, Nat.min_eq_left (Nat.mul_le_mul_right a h)]
  · have h' : c ≤ b := by omega
    rw [Nat.min_eq_right h', Nat.min_eq_right (Nat.mul_le_mul_right a h')]

theorem scales (n l r b t u v a : Nat) :
    score (n*a) (l*a) (r*a) (b*a) (t*a) (u*a) (v*a) = score n l r b t u v * (a*a*a) := by
  have m1 (p q : Nat) : p*(q*a) = (p*q)*a := by grind
  have m2 (p q : Nat) : (p*a)*q = (p*q)*a := by grind
  unfold score
  simp only [minMul, ← Nat.sub_mul, ← Nat.add_mul, m1, m2]

theorem band_sound (a l r b t k : Nat) (hz : units ≤ t*a) (hu : units ≤ 5*k*a)
    (hb : band l r b t k = true) :
    ∃ u v, u*a ≤ units ∧ units ≤ v*a ∧ strip l r b t u v = true := by
  induction k with
  | zero => simp [units] at hu
  | succ k ih =>
    simp only [band, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
    by_cases h : units ≤ 5*k*a
    · exact ih h hb.2
    have hu' : k*5*a < units := by rw [Nat.mul_comm k 5]; omega
    refine ⟨k*5, min t (k*5+5), Nat.le_of_lt hu', ?_, ?_⟩
    · rw [← minMul, Nat.le_min]
      exact ⟨hz, by rw [Nat.mul_comm k 5, ← Nat.mul_succ]; exact hu⟩
    · rcases hb.1 with h'|h'
      · have := Nat.mul_le_mul_right a (Nat.le_of_lt h')
        omega
      · exact h'

def witness (a d t : Nat) : Prop :=
  ∃ l r b y u v, l*a ≤ units*d ∧ units*d ≤ r*a ∧ b*a ≤ units*t ∧ units*t ≤ y*a ∧
                   u*a ≤ units ∧ units ≤ v*a ∧ strip l r b y u v = true

theorem subdivides (a d t : Nat) (ha : 64 ≤ a) (ht : 1 ≤ t) (hs : d+t ≤ a)
    (i j k : Nat) (xl : i*a ≤ units*d) (xr : units*d ≤ (i+3*2^k)*a)
    (yb : j*a ≤ units*t) (yt : units*t ≤ (j+5*2^k)*a)
    (h : allPass i j (2^k) k = true) : witness a d t := by
  have hsum := Nat.mul_le_mul_left units hs
  rw [Nat.mul_add] at hsum
  induction k generalizing i j with
  | zero => simp [allPass] at h
  | succ k ih =>
    simp only [allPass, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0<2)] at h
    rcases h with (o|s)|q
    · have hh := Nat.mul_lt_mul_of_pos_right o (by omega : 0 < a)
      rw [Nat.add_mul] at hh
      omega
    · have hty : units*t ≤ min (j+5*(2^k*2)) (units-i)*a := by
        rw [← minMul, Nat.le_min, Nat.sub_mul]
        exact ⟨by simpa only [Nat.pow_succ] using yt, by omega⟩
      have htz : units ≤ min (j+5*(2^k*2)) (units-i)*a :=
        Nat.le_trans (by simpa using Nat.mul_le_mul_left units ht) hty
      obtain ⟨u,v,h1,h2,h3⟩ := band_sound a _ _ _ _ 16 htz (by unfold units; omega) s
      exact ⟨i,_,j,_,u,v,xl,by simpa only [Nat.pow_succ] using xr,yb,hty,h1,h2,h3⟩
    · have xc : units*d ≤ (i+3*2^k+3*2^k)*a := by
        rw [Nat.add_assoc, ← Nat.mul_two, Nat.mul_assoc 3, ← Nat.pow_succ]
        exact xr
      have yc : units*t ≤ (j+5*2^k+5*2^k)*a := by
        rw [Nat.add_assoc, ← Nat.mul_two, Nat.mul_assoc 5, ← Nat.pow_succ]
        exact yt
      by_cases hx : units*d ≤ (i+3*2^k)*a <;> by_cases hy : units*t ≤ (j+5*2^k)*a
      · exact ih i j xl hx yb hy q.1.1.1
      · exact ih i _ xl hx (by omega) yc q.1.2
      · exact ih _ j (by omega) xc yb hy q.1.1.2
      · exact ih _ _ (by omega) xc (by omega) yc q.2

theorem accepts (a d t : Nat) (ha : 64 ≤ a) (ht : 1 ≤ t) (hs : d+t ≤ a) (hd : 5*d ≤ 3*a)
    (hc : allPass 0 0 1024 10 = true) : witness a d t := by
  exact subdivides a d t ha ht hs 0 0 10 (by simp) (by unfold units; omega)
    (by simp) (by unfold units; omega) hc

theorem cost (a d t : Nat) (ha : 64 ≤ a) (h : witness a d t) :
    score a d d t t 1 1 < 112*a*a*a := by
  obtain ⟨l,r,b,y,u,v,h1,h2,h3,h4,h5,h6,h7⟩ := h
  have hd := boxDominates (units*a) _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6
  unfold strip at h7
  have hi := Nat.mul_lt_mul_of_pos_right (of_decide_eq_true h7)
    (Nat.mul_pos (Nat.mul_pos (by omega : 0 < a) (by omega : 0 < a)) (by omega : 0 < a))
  rw [scales] at hd
  have hfin := Nat.lt_of_le_of_lt hd hi
  have c : 112*units*units*units*(a*a*a) = 112*a*a*a*(units*units*units) := by grind
  rw [c, Nat.mul_comm units a, Nat.mul_comm units d, Nat.mul_comm units t] at hfin
  apply Nat.lt_of_mul_lt_mul_right (a := units*units*units)
  rw [← scales, Nat.one_mul]
  exact hfin

/-- The two quarter-budgets imply the integer growth claim. -/
theorem combine (a paid unpaid B : Nat)
    (hp : 4^28 * 2^(a*a) * paid^28 ≤ B^28)
    (hu : 4^28 * 2^(a*a) * unpaid^28 ≤ B^28) :
    2^(a*a+28)*(paid+unpaid)^28 ≤ B^28 := by
  let m := max paid unpaid
  have hm : 4^28 * 2^(a*a) * m^28 ≤ B^28 := by
    unfold m
    cases Nat.le_total paid unpaid with
    | inl h => rwa [Nat.max_eq_right h]
    | inr h => rwa [Nat.max_eq_left h]
  have bound : paid+unpaid ≤ 2*m := by unfold m; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound 28))
  rw [Nat.mul_pow, Nat.pow_add]
  have c : (2:Nat)^28 * 2^28 = 4^28 := by decide
  apply Nat.le_trans _ hm
  rw [← c]
  apply Nat.le_of_eq
  ac_rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem pass : allPass 0 0 1024 10 = true := by decide +kernel

/-- The full low-rank numerical comparison at all eligible integer parameters,
    with denominator cleared by 27 * 56. -/
theorem lowRank (a d t : Nat) (ha : 64 ≤ a) (ht : 1 ≤ t) (hs : d+t ≤ a) (hd : 5*d ≤ 3*a) :
    score a d d t t 1 1 < 112*a*a*a :=
  cost a d t ha (accepts a d t ha ht hs hd pass)

end HeughGrowth
