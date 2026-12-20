import Rigidity

namespace BelyiTowers

/-- Number of local indices divisible by q, with multiplicity. -/
def hits (q : Nat) (xs : List Nat) := xs.countP (fun e => decide (q ∣ e))

private theorem power_divisor {p : Nat} (hp : PrimeBase p) (k d : Nat)
    (hd : d ∣ p^(k+1)) : d = p^(k+1) ∨ d ∣ p^k := by
  have pos := Nat.lt_trans Nat.zero_lt_one hp.1
  induction k generalizing d with
  | zero =>
    simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero] at *
    have := Nat.le_of_dvd pos hd
    by_cases h : d = p
    · exact .inl h
    · have he : d = 1 := hp.2 ⟨d, by omega⟩ hd
      exact .inr (by rw [he]; exact Nat.dvd_refl _)
  | succ k ih =>
    rw [Nat.pow_succ] at hd ⊢
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
    by_cases h : b = p
    · subst b
      rcases ih a ha with he|he
      · exact .inl (by rw [he])
      · exact .inr (by rw [Nat.pow_succ]; exact Nat.mul_dvd_mul he (Nat.dvd_refl p))
    · have := Nat.le_of_dvd pos hb
      have he : b = 1 := hp.2 ⟨b, by omega⟩ hb
      exact .inr (by rw [he, Nat.mul_one]; exact ha)

private theorem power_step {p : Nat} (hp : PrimeBase p) (k e : Nat) :
    Nat.gcd (p^(k+1)) e = Nat.gcd (p^k) e +
      (if p^(k+1) ∣ e then p^k * (p-1) else 0) := by
  by_cases h : p^(k+1) ∣ e
  · have hd : p^k ∣ p^(k+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_right ..
    rw [ite_eq_left h, Nat.gcd_eq_left h, Nat.gcd_eq_left (Nat.dvd_trans hd h),
      ← Nat.mul_one (p^k), Nat.mul_assoc, Nat.one_mul]
    have hh := hp.1
    rw [Nat.mul_one, Nat.pow_succ, Nat.mul_sub, Nat.mul_one]
    have := Nat.le_mul_of_pos_right (p^k) (by omega : 0 < p)
    omega
  · rw [ite_eq_right h, Nat.add_zero]
    apply Nat.dvd_antisymm
    · rcases power_divisor hp k _ (Nat.gcd_dvd_left _ e) with eq|hd
      · exact False.elim (h (Nat.gcd_eq_left_iff_dvd.mp eq))
      · exact Nat.dvd_gcd hd (Nat.gcd_dvd_right ..)
    · apply Nat.gcd_dvd_gcd_of_dvd_left
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_right ..

theorem prime_band {p : Nat} (hp : PrimeBase p) (k : Nat) (xs : List Nat) :
    modes xs (p^(k+1)) = modes xs (p^k) + p^k * (p-1) * hits (p^(k+1)) xs := by
  induction xs with
  | nil => simp [modes, hits]
  | cons e xs ih =>
    simp only [hits, List.countP_cons, decide_eq_true_eq, modes, List.map_cons,
      List.sum_cons, Nat.mul_add] at *
    rw [power_step hp k e, ih]
    split <;> grind

theorem prime_information (xs ys : List Nat) :
    SameProbes xs ys ↔ xs.length = ys.length ∧
      ∀ p, PrimeBase p → ∀ k : Nat, hits (p^(k+1)) xs = hits (p^(k+1)) ys := by
  have one (zs : List Nat) : modes zs 1 = zs.length := by
    induction zs with
    | nil => rfl
    | cons e zs ih =>
      simp only [modes, List.map_cons, List.sum_cons, Nat.gcd_one_left, List.length_cons] at *
      omega
  constructor
  · intro h
    refine ⟨by simpa only [Nat.pow_zero, one] using h 2 (by unfold PrimeBase; decide) 0, ?_⟩
    intro p hp k
    have hh := hp.1
    have hs := h p hp (k+1)
    rw [prime_band hp, prime_band hp, h p hp k] at hs
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.pow_pos (by omega : 0 < p)) (by omega))
      (Nat.add_left_cancel hs)
  · rintro ⟨len, eq⟩ p hp k
    induction k with
    | zero => simpa only [Nat.pow_zero, one]
    | succ k ih => rw [prime_band hp, prime_band hp, ih, eq p hp k]


private theorem divisor_response {p : Nat} (hp : PrimeBase p) {xs ys : List Nat}
    (h : SameProbes xs ys) (k m : Nat) (hm : m ∣ p^k) :
    modes xs m = modes ys m := by
  induction k with
  | zero =>
    have he : m = p^0 := Nat.dvd_antisymm hm (by simp)
    rw [he, h p hp]
  | succ k ih =>
    rcases power_divisor hp k m hm with rfl | hd
    · exact h p hp _
    · exact ih hd

private theorem descend {p : Nat} (hp : PrimeBase p) (xs ys : List Nat)
    (t : Nat) (ht : 0 < t)
    (h : ∀ j : Nat, modes (scale t xs) (p^j) = modes (scale t ys) (p^j)) (k : Nat) :
    modes xs (p^k) = modes ys (p^k) := by
  have pp := hp.1
  by_cases hd : p ∣ t
  · obtain ⟨u, hu⟩ := hd
    have pu : 0 < u := Nat.pos_of_ne_zero fun hz => by rw [hu, hz, Nat.mul_zero] at ht; omega
    have lt : u < t := by
      rw [hu]
      have := Nat.mul_le_mul_right u pp
      omega
    refine descend hp xs ys u pu (fun j => ?_) k
    specialize h (j+1)
    have mul (zs : List Nat) : scale t zs = scale p (scale u zs) := by
      simp [hu, scale, List.map_map, Function.comp_def, Nat.mul_assoc]
    rw [mul, mul ys, Nat.pow_succ, Nat.mul_comm _ p, modes_diagonal, modes_diagonal] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h
  · have g : p.gcd t = 1 := by
      have ne : p.gcd t ≠ p := fun eq => hd (Nat.gcd_eq_left_iff_dvd.mp eq)
      have := Nat.gcd_le_left t (by omega : 0 < p)
      exact hp.2 ⟨_, show p.gcd t < p by omega⟩ (Nat.gcd_dvd_left p t)
    have gk : (p^k).gcd t = 1 := Nat.gcd_pow_left_of_gcd_eq_one g
    have pos : 0 < p^k := Nat.pow_pos (by omega)
    specialize h k
    simpa only [modes_scale pos, residual, gk, Nat.div_one, Nat.one_mul] using h
termination_by t

/-- A common power postcomposition preserves and reflects all prime-power data. -/
theorem scale_equivalence {t : Nat} (ht : 0 < t) (xs ys : List Nat) :
    SameProbes (scale t xs) (scale t ys) ↔ SameProbes xs ys := by
  refine ⟨fun h p hp k => descend hp xs ys t ht (h p hp) k, ?_⟩
  intro h p hp k
  have pos : 0 < p^k := Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp.1)
  rw [modes_scale pos, modes_scale pos, residual,
    divisor_response hp h k _ (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ t))]

theorem tower_reconstruction {t : Nat} (ht : 0 < t) {xs ys : List Nat}
    (px : ∀ i ∈ xs, 0 < i) (py : ∀ i ∈ ys, 0 < i)
    (deg : xs.sum = ys.sum) (sx : xs.sum ≤ 18) :
    (SameProbes (scale t xs) (scale t ys) ∧
      modes (scale t xs) (t*6) = modes (scale t ys) (t*6)) ↔ xs.Perm ys := by
  rw [scale_equivalence ht, modes_diagonal, modes_diagonal]
  constructor
  · rintro ⟨h,eq⟩
    exact repaired px py deg sx h (Nat.eq_of_mul_eq_mul_left ht eq)
  · intro h
    have same (n : Nat) : modes xs n = modes ys n := perm_sum (h.map _)
    exact ⟨fun _ _ _ => same _, by rw [same]⟩

#print axioms power_divisor
#print axioms power_step
#print axioms prime_band
#print axioms prime_information
#print axioms divisor_response
#print axioms descend
#print axioms scale_equivalence
#print axioms tower_reconstruction

end BelyiTowers
