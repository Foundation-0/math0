import Init

/-! Double-exponent bounds without evaluating the outer powers. -/

namespace WittWall.Threshold

set_option exponentiation.threshold 2048

def factor (l r : Nat) := 2^35 * 25 * (15*r+18) * (2^l+1)

def Parameters (c d t l r N : Nat) : Prop :=
  2 ≤ r ∧ c*(t+2) < 3200*l+d ∧
  8*(3200*l+d)*(t+2) ≤ r*(3200*l+d-c*(t+2)) ∧
  8*(t+2) ≤ r ∧ 40*r*2^l ≤ N

theorem parameters {c d t l r K : Nat} (hr : 2 ≤ r) (hc : c*(t+2) < 3200*l+d)
    (hs : 8*(3200*l+d)*(t+2) ≤ r*(3200*l+d-c*(t+2)))
    (hk : (20*(r+2^l)+1)*r ≤ K*(3200*l+d)) :
    Parameters c d t l r (K*(2*(3200*l+d)+c)) := by
  refine ⟨hr,hc,hs,?_,?_⟩
  · rw [Nat.mul_right_comm] at hs
    exact Nat.le_of_mul_le_mul_right
      (Nat.le_trans hs (Nat.mul_le_mul_left r (Nat.sub_le _ _))) (by omega)
  · have a := Nat.le_trans (Nat.mul_le_mul_right r
      (show 20*2^l ≤ 20*(r+2^l)+1 by omega)) hk
    rw [Nat.mul_right_comm] at a
    rw [Nat.mul_add, Nat.mul_left_comm K 2, show 40 = 2*20 by decide,
      Nat.mul_assoc 2 20 r, Nat.mul_assoc 2]
    omega

def Floor (l r N e : Nat) : Prop :=
  ∃ v, 2^v ≤ N ∧ 2^e ≤ factor l r * 2^l * v

theorem floor_at {l₀ r₀ l r N e : Nat} (v : Nat) (hl : l₀ ≤ l) (hr : r₀ ≤ r)
    (hN : 40*r*2^l ≤ N) (h1 : 2^v ≤ 40*r₀*2^l₀)
    (h2 : 2^e ≤ factor l₀ r₀ * 2^l₀ * v) : Floor l r N e := by
  have hm := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  exact ⟨v,Nat.le_trans h1 (Nat.le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 40 hr) hm) hN),
    Nat.le_trans h2 (Nat.mul_le_mul_right v (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)) hm))⟩

/-- A universal degree cost N^m needs e bits. The determinant schedule
with (N+1)^(2m+2) needs one bit more. -/
theorem tower_floor {l r N e Y E : Nat} (f : Floor l r N e)
    (upper : Y^factor l r ≤ 2^(2^E)) :
    (N^(2^l) < Y^2 → e ≤ E) ∧
    ((N+1)^(2*2^l+2) < Y^2 → e+1 ≤ E) := by
  obtain ⟨v,hv,he⟩ := f
  have hb : 0 < factor l r := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have ht : (Y^2)^factor l r ≤ 2^(2^(E+1)) := by
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, Nat.pow_succ 2 E, Nat.pow_mul]
    exact Nat.pow_le_pow_left upper _
  have aux (k : Nat) (h : (2^v)^k < Y^2) : factor l r * k * v < 2^(E+1) := by
    have h1 := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left h (Nat.ne_of_gt hb)) ht
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm _ (factor l r), Nat.mul_comm v] at h1
    exact Nat.lt_of_not_ge fun hn => Nat.not_le_of_gt h1 (Nat.pow_le_pow_right (by decide) hn)
  constructor
  · intro h
    have a := aux _ (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hv _) h)
    exact Nat.le_of_not_lt fun hl =>
      Nat.not_le_of_gt (Nat.lt_of_le_of_lt he a) (Nat.pow_le_pow_right (by decide) hl)
  · intro h
    have j := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ_of_le hv) (2*2^l))
      (Nat.pow_le_pow_right (by omega : 0 < N+1) (Nat.le_add_right _ 2))
    have a := aux _ (Nat.lt_of_le_of_lt j h)
    rw [Nat.mul_left_comm, Nat.mul_assoc 2, Nat.pow_succ', Nat.mul_comm 2 (2^E)] at a
    have b : 2^e < 2^E := by omega
    exact Nat.lt_of_not_ge fun hn => Nat.not_le_of_gt b (Nat.pow_le_pow_right (by decide) hn)


theorem floor_11799_2 {l r N : Nat} (h : Parameters 11799 6900 2 l r N) :
    Floor l r N 84 := by
  obtain ⟨r0, hD, hgap, hr, hN⟩ := h
  have h0 : 13 ≤ l := by omega
  by_cases h1 : l = 13
  · subst l
    exact floor_at (l₀ := 13) (r₀ := 1191) 28 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h2 : l = 14
  · subst l
    exact floor_at (l₀ := 14) (r₀ := 368) 27 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h3 : l = 15
  · subst l
    exact floor_at (l₀ := 15) (r₀ := 229) 28 (by decide) (by omega) hN (by decide) (by decide)
  exact floor_at (l₀ := 16) (r₀ := 32) 26 (by omega) hr hN (by decide) (by decide)

theorem floor_11799_5 {l r N : Nat} (h : Parameters 11799 6900 5 l r N) :
    Floor l r N 108 := by
  obtain ⟨r0, hD, hgap, hr, hN⟩ := h
  have h0 : 24 ≤ l := by omega
  by_cases h1 : l = 24
  · subst l
    exact floor_at (l₀ := 24) (r₀ := 4235) 41 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h2 : l = 25
  · subst l
    exact floor_at (l₀ := 25) (r₀ := 1130) 40 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h3 : l = 26
  · subst l
    exact floor_at (l₀ := 26) (r₀ := 673) 40 (by decide) (by omega) hN (by decide) (by decide)
  exact floor_at (l₀ := 27) (r₀ := 56) 38 (by omega) hr hN (by decide) (by decide)

theorem floor_11799_42 {l r N : Nat} (h : Parameters 11799 6900 42 l r N) :
    Floor l r N 388 := by
  obtain ⟨r0, hD, hgap, hr, hN⟩ := h
  have h0 : 161 ≤ l := by omega
  by_cases h1 : l = 161
  · subst l
    exact floor_at (l₀ := 161) (r₀ := 62425) 182 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h2 : l = 162
  · subst l
    exact floor_at (l₀ := 162) (r₀ := 30096) 182 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h3 : l = 163
  · subst l
    exact floor_at (l₀ := 163) (r₀ := 19910) 182 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h4 : l = 164
  · subst l
    exact floor_at (l₀ := 164) (r₀ := 14921) 183 (by decide) (by omega) hN (by decide) (by decide)
  exact floor_at (l₀ := 165) (r₀ := 352) 178 (by omega) hr hN (by decide) (by decide)

theorem floor_11733_2 {l r N : Nat} (h : Parameters 11733 6880 2 l r N) :
    Floor l r N 84 := by
  obtain ⟨r0, hD, hgap, hr, hN⟩ := h
  have h0 : 13 ≤ l := by omega
  by_cases h1 : l = 13
  · subst l
    exact floor_at (l₀ := 13) (r₀ := 1003) 28 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h2 : l = 14
  · subst l
    exact floor_at (l₀ := 14) (r₀ := 349) 27 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h3 : l = 15
  · subst l
    exact floor_at (l₀ := 15) (r₀ := 221) 28 (by decide) (by omega) hN (by decide) (by decide)
  exact floor_at (l₀ := 16) (r₀ := 32) 26 (by omega) hr hN (by decide) (by decide)

theorem floor_11733_5 {l r N : Nat} (h : Parameters 11733 6880 5 l r N) :
    Floor l r N 108 := by
  obtain ⟨r0, hD, hgap, hr, hN⟩ := h
  have h0 : 24 ≤ l := by omega
  by_cases h1 : l = 24
  · subst l
    exact floor_at (l₀ := 24) (r₀ := 3026) 40 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h2 : l = 25
  · subst l
    exact floor_at (l₀ := 25) (r₀ := 1025) 40 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h3 : l = 26
  · subst l
    exact floor_at (l₀ := 26) (r₀ := 635) 40 (by decide) (by omega) hN (by decide) (by decide)
  exact floor_at (l₀ := 27) (r₀ := 56) 38 (by omega) hr hN (by decide) (by decide)

theorem floor_11733_42 {l r N : Nat} (h : Parameters 11733 6880 42 l r N) :
    Floor l r N 387 := by
  obtain ⟨r0, hD, hgap, hr, hN⟩ := h
  have h0 : 160 ≤ l := by omega
  by_cases h1 : l = 160
  · subst l
    exact floor_at (l₀ := 160) (r₀ := 69500) 181 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h2 : l = 161
  · subst l
    exact floor_at (l₀ := 161) (r₀ := 31533) 181 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h3 : l = 162
  · subst l
    exact floor_at (l₀ := 162) (r₀ := 20481) 181 (by decide) (by omega) hN (by decide) (by decide)
  by_cases h4 : l = 163
  · subst l
    exact floor_at (l₀ := 163) (r₀ := 15214) 182 (by decide) (by omega) hN (by decide) (by decide)
  exact floor_at (l₀ := 164) (r₀ := 352) 177 (by omega) hr hN (by decide) (by decide)

/-- Arithmetic sufficient conditions for the determinant estimate. -/
def Check (c d t l r K u E : Nat) : Prop :=
  let D := 3200*l+d
  let M := 2*D+c
  let m := 2^l
  let N := K*M
  13 ≤ l ∧ 2 ≤ r ∧ 0 < K ∧ c*(t+2) < D ∧
  8*D*(t+2) ≤ r*(D-c*(t+2)) ∧ (20*(r+m)+1)*r ≤ K*D ∧
  2*m+1 < N+1 ∧ N+1 ≤ 2^u ∧ 4*u ≤ 1+(m+1)*u ∧
  256*(m+1) ≤ 2^(4*u) ∧ 15*r+18 ≤ 2^(4*u) ∧ K*(D*r)+r+m ≤ 2^(4*u) ∧
  K*(D*r+(r+1)*M)+r+m ≤ 2^(4*u) ∧ factor l r*(1+(m+1)*u) ≤ 2^E

theorem sufficient {c d t l r K u E : Nat} (h : Check c d t l r K u E) :
    let D := 3200*l+d
    let M := 2*D+c
    let m := 2^l
    let Y := 2^(1+(m+1)*u)
    Parameters c d t l r (K*M) ∧
    256*(m+1) ≤ Y ∧ 15*r+18 ≤ Y ∧ K*(D*r)+r+m ≤ Y ∧
    K*(D*r+(r+1)*M)+r+m ≤ Y^2 ∧
    2*(K*M+1)^(2*m+2) < Y^2 ∧ Y^factor l r ≤ 2^(2^E) := by
  intro D M m Y
  obtain ⟨_,hr,_,hc,hs,hk,_,hn,hu,h1,h2,h3,h4,he⟩ := h
  have hy : 2^(4*u) ≤ Y := Nat.pow_le_pow_right (by decide) hu
  have hy2 : Y ≤ Y^2 := by
    have e := Nat.pow_le_pow_right (by unfold Y; exact Nat.pow_pos (by decide) : Y > 0)
      (by decide : 1 ≤ 2)
    rwa [Nat.pow_one] at e
  refine ⟨parameters hr hc hs hk,Nat.le_trans h1 hy,Nat.le_trans h2 hy,Nat.le_trans h3 hy,
    Nat.le_trans h4 (Nat.le_trans hy hy2),?_,?_⟩
  · have a : (K*M+1)^(m+1) ≤ 2^((m+1)*u) := by
      rw [Nat.mul_comm (m+1) u, Nat.pow_mul]
      exact Nat.pow_le_pow_left hn _
    rw [show 2*m+2 = (m+1)*2 by omega, Nat.pow_mul]
    have b := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left a 2)
    refine Nat.lt_of_le_of_lt b ?_
    unfold Y
    rw [Nat.pow_add, Nat.mul_pow, Nat.pow_one]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
  · unfold Y
    rw [← Nat.pow_mul, Nat.mul_comm]
    exact Nat.pow_le_pow_right (by decide) he

theorem original_witnesses :
    Check 11799 6900 2 13 1191 4609 29 85 ∧
    Check 11799 6900 5 24 4235 16981947 42 109 ∧
    Check 11799 6900 42 161 62425 6989790439408666130539362243425701398354460137424 183 389 := by
  unfold Check
  decide +kernel

theorem refined_witnesses :
    Check 11733 6880 2 13 1003 3805 29 85 ∧
    Check 11733 6880 5 24 3026 12135998 41 109 ∧
    Check 11733 6880 42 160 69500 3915138906664267376470709831706046479574750098948 182 388 := by
  unfold Check
  decide +kernel

/-- The exact linear coefficient forced by the differential inequality. -/
theorem slope_floor {t l r N E : Nat}
    (h : Parameters 11733 6880 t l r N)
    (hc : 2*l+46 < E) : 11733*(t+2)+46*1600 < 1600*E+6880 := by
  have := h.2.1
  omega

theorem homogeneous_floor {l r E Y : Nat}
    (hd : (80:Nat)^(2^l) < Y^2) (hr : 2 ≤ r) (he : Y^factor l r ≤ 2^(2^E)) :
    2*l+46 < E := by
  have h1 : 2^(3*2^l) < Y := by
    have h2 : (2^(3*2^l))^2 < Y^2 := by
      rw [← Nat.pow_mul, Nat.mul_right_comm, Nat.pow_mul 2 (3*2)]
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide) _) hd
    exact Nat.lt_of_not_ge fun hh => Nat.not_le_of_gt h2 (Nat.pow_le_pow_left hh _)
  have hb : 0 < factor l r :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)
  have h2 := Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left h1 (Nat.ne_of_gt hb)) he
  rw [← Nat.pow_mul] at h2
  have h3 : 2^(2*l+46) ≤ 3*2^l*factor l r := by
    have a := Nat.mul_le_mul (Nat.mul_le_mul_left (2^35*25)
      (show 48 ≤ 15*r+18 by omega)) (Nat.le_succ (2^l))
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ a)
    rw [Nat.pow_add, Nat.mul_comm 2 l, Nat.pow_mul, Nat.pow_two]
    have h4 := Nat.mul_le_mul_right (2^l*2^l)
      (show 2^46 ≤ 3*(2^35*25*48) by decide)
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h4
  exact Nat.lt_of_not_ge fun hle => Nat.not_le_of_gt h2
    (Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hle) h3))

theorem slope_comparison :
    11733*3 < 22*1600 ∧ 11733 < 11776 ∧ 11776 < 11779 ∧ 11779 < 11799 ∧
    7*1600 < 11733 := by decide

end WittWall.Threshold
