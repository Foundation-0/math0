/-
Pure-`Init` Lean 4.37.1 formalization of the width-3 cyclic product field,
the (a,b) chirality wall for the quadratic energy, diagonal weight rigidity,
with invariant constructions and arithmetic evaluations of the proposed mod-6
dimension formula `g(g+1)/2 + gcd(2,N)`. No invariant space, independence,
spanning, or dimension theorem is formalized here.

No Mathlib, no `sorry`, no custom `axiom`, no `native_decide`.
-/

set_option linter.unusedVariables false

-- Cyclic integer sums. `sumN N f = f 0 + … + f (N-1)`.

def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumN, sumN, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumN_zero (n : Nat) : sumN n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumN, ih]
    rfl

theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumN, sumN, sumN, ih]
    grind

theorem sumN_sub (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumN, sumN, sumN, ih]
    grind

theorem sumN_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero =>
    show (0 : Int) = c * 0
    rw [Int.mul_zero]
  | succ k ih =>
    rw [sumN, sumN, ih, Int.mul_add]

theorem sumN_head_tail (n : Nat) (f : Nat → Int) :
    sumN (n + 1) f = f 0 + sumN n (fun i => f (i + 1)) := by
  induction n with
  | zero =>
    show (0 : Int) + f 0 = f 0 + 0
    rw [Int.zero_add, Int.add_zero]
  | succ k ih =>
    have hs : sumN (k + 2) f = sumN (k + 1) f + f (k + 1) := by rfl
    have ht : sumN (k + 1) (fun i => f (i + 1)) =
        sumN k (fun i => f (i + 1)) + f (k + 1) := by rfl
    rw [hs, ih, ht, Int.add_assoc]

/-- One-step rotation of a sum whose summand agrees at the two ends of the window. -/
theorem sumN_rotate1 (N : Nat) (f : Nat → Int) (hf : f N = f 0) :
    sumN N (fun k => f (k + 1)) = sumN N f := by
  cases N with
  | zero => rfl
  | succ n =>
    have hs : sumN (n + 1) (fun k => f (k + 1)) =
        sumN n (fun k => f (k + 1)) + f (n + 1) := by rfl
    rw [hs, hf, sumN_head_tail n f, Int.add_comm]

/-- A sum over a period is invariant under translation when the summand is periodic. -/
theorem cyclic_sum_rotate (N s : Nat) (f : Nat → Int) (hf : ∀ t, f (t + N) = f t) :
    sumN N (fun k => f (k + s)) = sumN N f := by
  induction s with
  | zero =>
    apply sumN_congr
    intro _ _
    rfl
  | succ s ih =>
    have hrot := sumN_rotate1 N (fun k => f (k + s)) (by
      show f (N + s) = f (0 + s)
      have h := hf s
      have hc : f (N + s) = f (s + N) := congrArg f (by omega)
      have hz : f (0 + s) = f s := congrArg f (by omega)
      rw [hc, h, hz])
    have hfun : sumN N (fun k => f (k + (s + 1))) =
        sumN N (fun k => f (k + 1 + s)) := by
      apply sumN_congr
      intro _ _
      apply congrArg f
      omega
    exact (hfun.trans hrot).trans ih

theorem sumN_indicator {N i : Nat} (hi : i < N) (c : Int) :
    sumN N (fun k => if k = i then c else 0) = c := by
  induction N generalizing i with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    rw [sumN]
    by_cases h : i = n
    · rw [h]
      have hz : sumN n (fun k => if k = n then c else 0) = sumN n (fun _ => (0 : Int)) := by
        apply sumN_congr
        intro j hj
        rw [ite_eq_right (Nat.ne_of_lt hj)]
      rw [hz, sumN_zero, ite_eq_left rfl, Int.zero_add]
    · have hi' : i < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) h
      rw [ih hi', ite_eq_right (fun h' => h h'.symm), Int.add_zero]

-- Modulo helpers used by the shift that identifies the two cubic legs.

theorem add_mod_self_right (x N : Nat) : (x + N) % N = x % N :=
  Nat.add_mod_right x N

theorem add_mod_add_right (x N k : Nat) : (x + N + k) % N = (x + k) % N := by
  have h : x + N + k = x + k + N := by omega
  rw [h, Nat.add_mod_right]

theorem mod_add_mod (x k N : Nat) : (x % N + k) % N = (x + k) % N := by
  rw [Nat.add_mod (x % N), Nat.mod_mod, ← Nat.add_mod x k N]

theorem add_mod_left_cancel {N x k : Nat} (hk : k < N)
    (h : (x + k) % N = x % N) : k = 0 := by
  have h0 := Nat.sub_mod_eq_zero_of_mod_eq h
  have hx : x + k - x = k := by omega
  rw [hx, Nat.mod_eq_of_lt hk] at h0
  exact h0

theorem shift_mod_ne {N t d e : Nat} (hd : d < N) (he : e < N) (hne : d ≠ e) :
    (t + d) % N ≠ (t + e) % N := by
  intro h
  by_cases hle : d ≤ e
  · have hk : e - d < N := by omega
    have hsum : t + d + (e - d) = t + e := by omega
    have hmod : (t + d + (e - d)) % N = (t + d) % N := by
      simpa [hsum] using h.symm
    have hk0 := add_mod_left_cancel hk hmod
    omega
  · have hle' : e ≤ d := Nat.le_of_not_le hle
    have hk : d - e < N := by omega
    have hsum : t + e + (d - e) = t + d := by omega
    have hmod : (t + e + (d - e)) % N = (t + e) % N := by
      simpa [hsum] using h
    have hk0 := add_mod_left_cancel hk hmod
    omega

theorem two_mul_mod_ne_self {N a : Nat} (hN : 0 < N) (ha : a < N) (ha0 : 0 < a) :
    (2 * a) % N ≠ a := by
  intro h
  have hdiv : N * ((2 * a) / N) + a = 2 * a := by
    simpa [h] using Nat.div_add_mod (2 * a) N
  have hmul : N * ((2 * a) / N) = a := by omega
  cases hq : (2 * a) / N with
  | zero =>
    rw [hq, Nat.mul_zero] at hmul
    omega
  | succ q =>
    have hge : N ≤ N * (q + 1) := by
      have : N * 1 ≤ N * (q + 1) := Nat.mul_le_mul_left N (Nat.succ_le_succ (Nat.zero_le q))
      simpa using this
    have hlt : N * ((2 * a) / N) < N := by simpa [hmul] using ha
    rw [hq] at hlt
    omega

theorem add_mod_split {a b N : Nat} (ha : a < N) (hb : b < N) :
    (a + b) % N = if a + b < N then a + b else a + b - N := by
  by_cases h : a + b < N
  · simp [h, Nat.mod_eq_of_lt h]
  · have hle : N ≤ a + b := Nat.le_of_not_lt h
    have hlt : a + b < 2 * N := by omega
    have hlo : 1 * N ≤ a + b := by simpa using hle
    have hd : (a + b) / N = 1 := Nat.div_eq_of_lt_le hlo hlt
    have hm := Nat.mod_eq_sub (a + b) N
    rw [hd] at hm
    simp [h, hm]

-- The discrete nonlinear triad on Z/NZ.

/-- `(P_{a,b} u)_k = u_{k+a} u_{k+b} - u_{k-b} u_{k-a}`.
Offsets `a, b` are read modulo `N` through the representatives `a` and `N-a`
when `a ≤ N`. -/
def triad (N a b : Nat) (u : Nat → Int) (k : Nat) : Int :=
  u ((k + a) % N) * u ((k + b) % N) -
    u ((k + (N - a)) % N) * u ((k + (N - b)) % N)

/-- Contraction of `u` against `P_{a,b} u`, the raw derivative of `∑ u_k² / 2`. -/
def energyRaw (N a b : Nat) (u : Nat → Int) : Int :=
  sumN N (fun k => u (k % N) * triad N a b u k)

def leg3 (N p q : Nat) (u : Nat → Int) (k : Nat) : Int :=
  u (k % N) * u ((k + p) % N) * u ((k + q) % N)

theorem energyRaw_split {N a b : Nat} (ha : a ≤ N) (hb : b ≤ N) (u : Nat → Int) :
    energyRaw N a b u =
      sumN N (fun k => leg3 N a b u k) - sumN N (fun k => leg3 N (N - a) (N - b) u k) := by
  unfold energyRaw triad leg3
  have hpt : ∀ k, k < N →
      u (k % N) * (u ((k + a) % N) * u ((k + b) % N) -
        u ((k + (N - a)) % N) * u ((k + (N - b)) % N)) =
      u (k % N) * u ((k + a) % N) * u ((k + b) % N) -
        u (k % N) * u ((k + (N - a)) % N) * u ((k + (N - b)) % N) := by
    intro k hk
    grind
  rw [sumN_congr hpt, sumN_sub]

theorem triad_comm (N a b : Nat) (u : Nat → Int) (k : Nat) :
    triad N a b u k = triad N b a u k := by
  unfold triad
  grind

theorem energyRaw_comm (N a b : Nat) (u : Nat → Int) :
    energyRaw N a b u = energyRaw N b a u := by
  unfold energyRaw
  apply sumN_congr
  intro k hk
  rw [triad_comm]

/-- If `b ≡ -a`, the two quadratic legs are the same monomial and `P` is identically zero. -/
theorem triad_zero_of_opposite {N a b : Nat} (u : Nat → Int) (k : Nat)
    (ha : a ≤ N) (hb : b ≤ N) (hsum : a + b = N) : triad N a b u k = 0 := by
  have hb' : b = N - a := by omega
  have ha' : a = N - b := by omega
  unfold triad
  rw [hb', ha']
  grind

/-- On `N = 3` the standard width-3 field is the zero field: `k-2 ≡ k+1` and `k-1 ≡ k+2`. -/
theorem triad_zero_standard_N3 (u : Nat → Int) (k : Nat) : triad 3 1 2 u k = 0 :=
  triad_zero_of_opposite u k (by decide) (by decide) (by decide)

theorem leg3_periodic {N p q : Nat} (u : Nat → Int) (t : Nat) :
    leg3 N p q u (t + N) = leg3 N p q u t := by
  unfold leg3
  have h1 : (t + N) % N = t % N := add_mod_self_right t N
  have h2 : (t + N + p) % N = (t + p) % N := add_mod_add_right t N p
  have h3 : (t + N + q) % N = (t + q) % N := add_mod_add_right t N q
  rw [h1, h2, h3]

theorem double_leg_shift {N a b j : Nat} (u : Nat → Int)
    (hN : 0 < N) (ha : a < N) (hb : b < N) (hdbl : b = (2 * a) % N) :
    leg3 N (N - a) (N - b) u (j + b) = leg3 N a b u j := by
  have hback : j + b + (N - b) = j + N := by omega
  have hidx0 : (j + b + (N - b)) % N = j % N := by
    rw [hback, add_mod_self_right]
  have hidx1 : (j + b + (N - a)) % N = (j + a) % N := by
    by_cases h2 : 2 * a < N
    · have hb2 : b = 2 * a := by
        rw [hdbl, Nat.mod_eq_of_lt h2]
      have ha_le : a ≤ b := by omega
      have hsum : b + (N - a) = a + N := by omega
      have hj : j + b + (N - a) = j + a + N := by omega
      rw [hj, add_mod_self_right]
    · have hle : N ≤ 2 * a := Nat.le_of_not_lt h2
      have hlt : 2 * a < 2 * N := by omega
      have hlo : 1 * N ≤ 2 * a := by simpa using hle
      have hd : (2 * a) / N = 1 := Nat.div_eq_of_lt_le hlo hlt
      have hm := Nat.mod_eq_sub (2 * a) N
      rw [hd] at hm
      have hb_eq : b = 2 * a - N := by simpa [hdbl] using hm
      have hsum : b + (N - a) = a := by omega
      have hj : j + b + (N - a) = j + a := by omega
      rw [hj]
  unfold leg3
  rw [hidx0, hidx1]
  grind

/-- If `b ≡ 2a (mod N)`, the two cubic sums in `dE` are rotations of each other. -/
theorem energy_conserved_of_double {N a b : Nat} (u : Nat → Int)
    (hN : 0 < N) (ha : a < N) (hb : b < N) (hdbl : b = (2 * a) % N) :
    energyRaw N a b u = 0 := by
  have ha' : a ≤ N := Nat.le_of_lt ha
  have hb' : b ≤ N := Nat.le_of_lt hb
  rw [energyRaw_split ha' hb' u]
  have hper : ∀ t, leg3 N (N - a) (N - b) u (t + N) = leg3 N (N - a) (N - b) u t :=
    fun t => leg3_periodic u t
  have hrot := cyclic_sum_rotate N b (fun k => leg3 N (N - a) (N - b) u k) hper
  have hpt : ∀ k, k < N → leg3 N (N - a) (N - b) u (k + b) = leg3 N a b u k :=
    fun k _hk => double_leg_shift u hN ha hb hdbl
  have hsum := sumN_congr hpt
  rw [hrot] at hsum
  rw [hsum, Int.sub_self]

/-- If `a ≡ 2b`, swap the legs and apply the double-leg telescope. -/
theorem energy_conserved_of_swapped_double {N a b : Nat} (u : Nat → Int)
    (hN : 0 < N) (ha : a < N) (hb : b < N) (hdbl : a = (2 * b) % N) :
    energyRaw N a b u = 0 := by
  rw [energyRaw_comm]
  exact energy_conserved_of_double u hN hb ha hdbl

/-- The standard width-3 field `(Pu)_k = u_{k+1} u_{k+2} - u_{k-2} u_{k-1}` conserves `∑ u_k²`. -/
theorem standard_energy_conserved {N : Nat} (u : Nat → Int) (hN : 4 ≤ N) :
    energyRaw N 1 2 u = 0 := by
  have hpos : 0 < N := by omega
  have h2 : 2 < N := by omega
  have h1 : 1 < N := by omega
  have hdbl : 2 = (2 * 1) % N := by
    rw [Nat.mod_eq_of_lt h2]
  exact energy_conserved_of_double u hpos h1 h2 hdbl

-- Spike witness: indicator of `{0, a, b}`. Its energy derivative is 1 exactly off the wall.

def spike (N a b i : Nat) : Int :=
  if i % N = 0 ∨ i % N = a ∨ i % N = b then 1 else 0

theorem spike_of_lt {N a b i : Nat} (hi : i < N) :
    spike N a b i = if i = 0 ∨ i = a ∨ i = b then 1 else 0 := by
  unfold spike
  rw [Nat.mod_eq_of_lt hi]

theorem spike_zero_of_avoid {N a b x : Nat}
    (h0 : x % N ≠ 0) (ha : x % N ≠ a) (hb : x % N ≠ b) : spike N a b x = 0 := by
  unfold spike
  rw [ite_eq_right (by
    intro h
    rcases h with h | h | h
    · exact h0 h
    · exact ha h
    · exact hb h)]

theorem spike_one_of_hit {N a b x : Nat} (hx : x < N)
    (h : x = 0 ∨ x = a ∨ x = b) : spike N a b x = 1 := by
  rw [spike_of_lt hx, ite_eq_left h]

theorem plus_leg_avoids_third {N a b : Nat}
    (ha : a < N) (hb : b < N) (ha0 : 0 < a) (hb0 : 0 < b) (hsum : a + b ≠ N) :
    (a + b) % N ≠ 0 ∧ (a + b) % N ≠ a ∧ (a + b) % N ≠ b := by
  have hsplit := add_mod_split ha hb
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [hsplit] at h
    by_cases hlt : a + b < N
    · simp [hlt] at h
      omega
    · simp [hlt] at h
      omega
  · intro h
    rw [hsplit] at h
    by_cases hlt : a + b < N
    · simp [hlt] at h
      omega
    · simp [hlt] at h
      omega
  · intro h
    rw [hsplit] at h
    by_cases hlt : a + b < N
    · simp [hlt] at h
      omega
    · simp [hlt] at h
      omega

theorem spike_zero_lt {N a b x : Nat} (hx : x < N)
    (h0 : x ≠ 0) (ha : x ≠ a) (hb : x ≠ b) : spike N a b x = 0 := by
  have hmod : x % N = x := Nat.mod_eq_of_lt hx
  apply spike_zero_of_avoid
  · rw [hmod]; exact h0
  · rw [hmod]; exact ha
  · rw [hmod]; exact hb

theorem spike_plus_at_zero {N a b : Nat} (ha : a < N) (hb : b < N) :
    leg3 N a b (spike N a b) 0 = 1 := by
  unfold leg3
  rw [Nat.zero_mod, Nat.zero_add, Nat.zero_add]
  rw [spike_one_of_hit (Nat.zero_lt_of_lt ha) (Or.inl rfl)]
  rw [Nat.mod_eq_of_lt ha, spike_one_of_hit ha (Or.inr (Or.inl rfl))]
  rw [Nat.mod_eq_of_lt hb, spike_one_of_hit hb (Or.inr (Or.inr rfl))]
  decide

theorem spike_plus_off_zero {N a b k : Nat}
    (hN : 0 < N) (ha : a < N) (hb : b < N) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a ≠ b) (hsum : a + b ≠ N) (hk : k < N) (hk0 : k ≠ 0)
    (hna : b ≠ (2 * a) % N) (hnb : a ≠ (2 * b) % N) :
    leg3 N a b (spike N a b) k = 0 := by
  unfold leg3
  by_cases hka : k = a
  · rw [hka]
    by_cases hzero : (2 * a) % N = 0
    · have hthird := plus_leg_avoids_third ha hb ha0 hb0 hsum
      have hs : spike N a b ((a + b) % N) = 0 :=
        spike_zero_lt (Nat.mod_lt _ hN) hthird.1 hthird.2.1 hthird.2.2
      rw [hs]
      grind
    · have hne_a := two_mul_mod_ne_self hN ha ha0
      have hne_b : (2 * a) % N ≠ b := fun h => hna h.symm
      have hs : spike N a b ((2 * a) % N) = 0 :=
        spike_zero_lt (Nat.mod_lt _ hN) hzero hne_a hne_b
      have hidx : (a + a) % N = (2 * a) % N :=
        congrArg (fun z => z % N) (by omega : a + a = 2 * a)
      rw [hidx, hs]
      grind
  · by_cases hkb : k = b
    · rw [hkb]
      by_cases hzero : (2 * b) % N = 0
      · have hthird := plus_leg_avoids_third ha hb ha0 hb0 hsum
        have hsym : (b + a) % N = (a + b) % N :=
          congrArg (fun z => z % N) (by omega : b + a = a + b)
        have hs : spike N a b ((b + a) % N) = 0 := by
          rw [hsym]
          exact spike_zero_lt (Nat.mod_lt _ hN) hthird.1 hthird.2.1 hthird.2.2
        rw [hs]
        grind
      · have hne_b := two_mul_mod_ne_self hN hb hb0
        have hne_a : (2 * b) % N ≠ a := fun h => hnb h.symm
        have hs : spike N a b ((2 * b) % N) = 0 :=
          spike_zero_lt (Nat.mod_lt _ hN) hzero hne_a hne_b
        have hidx : (b + b) % N = (2 * b) % N :=
          congrArg (fun z => z % N) (by omega : b + b = 2 * b)
        rw [hidx, hs]
        grind
    · have hs : spike N a b k = 0 := by
        rw [spike_of_lt hk, ite_eq_right (by
          intro h
          rcases h with h | h | h
          · exact hk0 h
          · exact hka h
          · exact hkb h)]
      rw [Nat.mod_eq_of_lt hk, hs]
      grind

theorem spike_minus_zero {N a b k : Nat}
    (hN : 0 < N) (ha : a < N) (hb : b < N) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a ≠ b) (hsum : a + b ≠ N) (hk : k < N)
    (hna : b ≠ (2 * a) % N) (hnb : a ≠ (2 * b) % N) :
    leg3 N (N - a) (N - b) (spike N a b) k = 0 := by
  unfold leg3
  by_cases hk0 : k = 0
  · rw [hk0, Nat.zero_mod, Nat.zero_add, Nat.zero_add]
    by_cases hhalf : N = 2 * a
    · have hlt : N - b < N := by omega
      have hred : (N - b) % N = N - b := Nat.mod_eq_of_lt hlt
      have hs : spike N a b (N - b) = 0 := by
        apply spike_zero_lt hlt
        · intro h; omega
        · intro h
          have : b = a := by omega
          exact hab this.symm
        · intro h; omega
      rw [hred, hs]
      grind
    · have hlt : N - a < N := by omega
      have hred : (N - a) % N = N - a := Nat.mod_eq_of_lt hlt
      have hs : spike N a b (N - a) = 0 := by
        apply spike_zero_lt hlt
        · intro h; omega
        · intro h; exact hhalf (by omega)
        · intro h; exact hsum (by omega)
      rw [hred, hs]
      grind
  · by_cases hka : k = a
    · rw [hka, Nat.mod_eq_of_lt ha]
      have hdlt : (a + (N - b)) % N < N := Nat.mod_lt _ hN
      have hs : spike N a b ((a + (N - b)) % N) = 0 := by
        apply spike_zero_lt hdlt
        · intro h
          by_cases hba : b ≤ a
          · have hd_eq : (a + (N - b)) % N = a - b := by
              have hlt : a - b < N := by omega
              have hsum' : a + (N - b) = (a - b) + N := by omega
              rw [hsum', add_mod_self_right, Nat.mod_eq_of_lt hlt]
            rw [hd_eq] at h
            omega
          · have hlt : a + (N - b) < N := by omega
            rw [Nat.mod_eq_of_lt hlt] at h
            omega
        · intro h
          by_cases hba : b ≤ a
          · have hd_eq : (a + (N - b)) % N = a - b := by
              have hlt : a - b < N := by omega
              have hsum' : a + (N - b) = (a - b) + N := by omega
              rw [hsum', add_mod_self_right, Nat.mod_eq_of_lt hlt]
            rw [hd_eq] at h
            omega
          · have hlt : a + (N - b) < N := by omega
            rw [Nat.mod_eq_of_lt hlt] at h
            omega
        · intro h
          by_cases hba : b ≤ a
          · have hd_eq : (a + (N - b)) % N = a - b := by
              have hlt : a - b < N := by omega
              have hsum' : a + (N - b) = (a - b) + N := by omega
              rw [hsum', add_mod_self_right, Nat.mod_eq_of_lt hlt]
            rw [hd_eq] at h
            have ha2 : a = 2 * b := by omega
            have : a = (2 * b) % N := by
              rw [ha2, Nat.mod_eq_of_lt (by omega : 2 * b < N)]
            exact hnb this
          · have hlt : a + (N - b) < N := by omega
            rw [Nat.mod_eq_of_lt hlt] at h
            have h2 : 2 * b = a + N := by omega
            have hm := Nat.mod_eq_sub (2 * b) N
            have hd1 : (2 * b) / N = 1 := by
              have hlo : 1 * N ≤ 2 * b := by omega
              have hlt2 : 2 * b < 2 * N := by omega
              exact Nat.div_eq_of_lt_le hlo hlt2
            rw [hd1] at hm
            have : (2 * b) % N = a := by
              rw [hm, Nat.mul_one]
              omega
            exact hnb this.symm
      rw [hs]
      grind
    · by_cases hkb : k = b
      · rw [hkb, Nat.mod_eq_of_lt hb]
        have hdlt : (b + (N - a)) % N < N := Nat.mod_lt _ hN
        have hs : spike N a b ((b + (N - a)) % N) = 0 := by
          apply spike_zero_lt hdlt
          · intro h
            by_cases hab' : a ≤ b
            · have hd_eq : (b + (N - a)) % N = b - a := by
                have hlt : b - a < N := by omega
                have hsum' : b + (N - a) = (b - a) + N := by omega
                rw [hsum', add_mod_self_right, Nat.mod_eq_of_lt hlt]
              rw [hd_eq] at h
              omega
            · have hlt : b + (N - a) < N := by omega
              rw [Nat.mod_eq_of_lt hlt] at h
              omega
          · intro h
            by_cases hab' : a ≤ b
            · have hd_eq : (b + (N - a)) % N = b - a := by
                have hlt : b - a < N := by omega
                have hsum' : b + (N - a) = (b - a) + N := by omega
                rw [hsum', add_mod_self_right, Nat.mod_eq_of_lt hlt]
              rw [hd_eq] at h
              have hb2 : b = 2 * a := by omega
              have : b = (2 * a) % N := by
                rw [hb2, Nat.mod_eq_of_lt (by omega : 2 * a < N)]
              exact hna this
            · have hlt : b + (N - a) < N := by omega
              rw [Nat.mod_eq_of_lt hlt] at h
              have h2 : 2 * a = b + N := by omega
              have hm := Nat.mod_eq_sub (2 * a) N
              have hd1 : (2 * a) / N = 1 := by
                have hlo : 1 * N ≤ 2 * a := by omega
                have hlt2 : 2 * a < 2 * N := by omega
                exact Nat.div_eq_of_lt_le hlo hlt2
              rw [hd1] at hm
              have : (2 * a) % N = b := by
                rw [hm, Nat.mul_one]
                omega
              exact hna this.symm
          · intro h
            by_cases hab' : a ≤ b
            · have hd_eq : (b + (N - a)) % N = b - a := by
                have hlt : b - a < N := by omega
                have hsum' : b + (N - a) = (b - a) + N := by omega
                rw [hsum', add_mod_self_right, Nat.mod_eq_of_lt hlt]
              rw [hd_eq] at h
              omega
            · have hlt : b + (N - a) < N := by omega
              rw [Nat.mod_eq_of_lt hlt] at h
              omega
        rw [hs]
        grind
      · have hs : spike N a b k = 0 := by
          apply spike_zero_lt hk
          · exact hk0
          · exact hka
          · exact hkb
        rw [Nat.mod_eq_of_lt hk, hs]
        grind

/-- Off the chirality wall the indicator of `{0,a,b}` has energy derivative `1`. -/
theorem spike_energy_raw_eq_one {N a b : Nat}
    (hN : 0 < N) (ha : a < N) (hb : b < N) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a ≠ b) (hsum : a + b ≠ N)
    (hna : b ≠ (2 * a) % N) (hnb : a ≠ (2 * b) % N) :
    energyRaw N a b (spike N a b) = 1 := by
  have ha' : a ≤ N := Nat.le_of_lt ha
  have hb' : b ≤ N := Nat.le_of_lt hb
  rw [energyRaw_split (u := spike N a b) ha' hb']
  have hplus : ∀ k, k < N → leg3 N a b (spike N a b) k = if k = 0 then 1 else 0 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [spike_plus_at_zero ha hb, ite_eq_left rfl]
    · rw [spike_plus_off_zero hN ha hb ha0 hb0 hab hsum hk hk0 hna hnb,
        ite_eq_right hk0]
  have hminus : ∀ k, k < N → leg3 N (N - a) (N - b) (spike N a b) k = 0 :=
    fun k hk => spike_minus_zero hN ha hb ha0 hb0 hab hsum hk hna hnb
  rw [sumN_congr hplus, sumN_congr hminus, sumN_zero, Int.sub_zero]
  simpa using sumN_indicator (i := 0) (N := N) (c := 1) (by omega)

/-- Chirality wall: for a nondegenerate pair, `∑ u_k²` is conserved by `P_{a,b}`
if and only if one leg is twice the other. -/
theorem chirality_wall_iff {N a b : Nat}
    (hN : 4 ≤ N) (ha : a < N) (hb : b < N) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a ≠ b) (hsum : a + b ≠ N) :
    (∀ u : Nat → Int, energyRaw N a b u = 0) ↔
      (b = (2 * a) % N ∨ a = (2 * b) % N) := by
  constructor
  · intro hcons
    by_cases h1 : b = (2 * a) % N
    · exact Or.inl h1
    · by_cases h2 : a = (2 * b) % N
      · exact Or.inr h2
      · have hpos : 0 < N := by omega
        have hspike := spike_energy_raw_eq_one hpos ha hb ha0 hb0 hab hsum h1 h2
        have hzero := hcons (spike N a b)
        omega
  · intro hrigid u
    have hpos : 0 < N := by omega
    rcases hrigid with h | h
    · exact energy_conserved_of_double u hpos ha hb h
    · exact energy_conserved_of_swapped_double u hpos ha hb h

/-- Every nondegenerate pair on `Z/4Z` is rigid: the first counterexample is larger. -/
theorem n4_nondegenerate_pairs_rigid {a b : Nat}
    (ha : a < 4) (hb : b < 4) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a ≠ b) (hsum : a + b ≠ 4) :
    b = (2 * a) % 4 ∨ a = (2 * b) % 4 := by
  have ha3 : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha3 with rfl | rfl | rfl
  · have hb' : b = 2 := by omega
    subst hb'
    exact Or.inl (by decide)
  · have hb' : b = 1 ∨ b = 3 := by omega
    rcases hb' with rfl | rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
  · have hb' : b = 2 := by omega
    subst hb'
    exact Or.inl (by decide)

/-- Every nondegenerate pair on `Z/5Z` is rigid. `N = 6` is the first length with a break. -/
theorem n5_nondegenerate_pairs_rigid {a b : Nat}
    (ha : a < 5) (hb : b < 5) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a ≠ b) (hsum : a + b ≠ 5) :
    b = (2 * a) % 5 ∨ a = (2 * b) % 5 := by
  have ha4 : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha4 with rfl | rfl | rfl | rfl
  · have hb' : b = 2 ∨ b = 3 := by omega
    rcases hb' with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  · have hb' : b = 1 ∨ b = 4 := by omega
    rcases hb' with rfl | rfl
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
  · have hb' : b = 1 ∨ b = 4 := by omega
    rcases hb' with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  · have hb' : b = 2 ∨ b = 3 := by omega
    rcases hb' with rfl | rfl
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

/-- Minimal counterexample: `N = 6`, `(a,b) = (1,3)`. The spike derivative is `1`. -/
theorem minimal_counterexample_N6 :
    energyRaw 6 1 3 (spike 6 1 3) = 1 := by
  have h := spike_energy_raw_eq_one (N := 6) (a := 1) (b := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact h

theorem counterexample_N7_one_three :
    energyRaw 7 1 3 (spike 7 1 3) = 1 := by
  exact spike_energy_raw_eq_one (N := 7) (a := 1) (b := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

-- Diagonal leg weights. `(P_w u)_k = w_{k+1} u_{k+1} u_{k+2} - w_{k-2} u_{k-2} u_{k-1}`.

def weightedTriad (N : Nat) (w u : Nat → Int) (k : Nat) : Int :=
  w ((k + 1) % N) * u ((k + 1) % N) * u ((k + 2) % N) -
    w ((k + (N - 2)) % N) * u ((k + (N - 2)) % N) * u ((k + (N - 1)) % N)

def weightedRaw (N : Nat) (w u : Nat → Int) : Int :=
  sumN N (fun k => u (k % N) * weightedTriad N w u k)

def weightSummand (N : Nat) (w u : Nat → Int) (j : Nat) : Int :=
  (w ((j + 1) % N) - w (j % N)) * u (j % N) * u ((j + 1) % N) * u ((j + 2) % N)

theorem weightedRaw_split {N : Nat} (w u : Nat → Int) :
    weightedRaw N w u =
      sumN N (fun k => u (k % N) * w ((k + 1) % N) * u ((k + 1) % N) * u ((k + 2) % N)) -
      sumN N (fun k => u (k % N) * w ((k + (N - 2)) % N) *
        u ((k + (N - 2)) % N) * u ((k + (N - 1)) % N)) := by
  unfold weightedRaw weightedTriad
  have hpt : ∀ k, k < N →
      u (k % N) * (w ((k + 1) % N) * u ((k + 1) % N) * u ((k + 2) % N) -
        w ((k + (N - 2)) % N) * u ((k + (N - 2)) % N) * u ((k + (N - 1)) % N)) =
      u (k % N) * w ((k + 1) % N) * u ((k + 1) % N) * u ((k + 2) % N) -
        u (k % N) * w ((k + (N - 2)) % N) * u ((k + (N - 2)) % N) * u ((k + (N - 1)) % N) := by
    intro k hk
    grind
  rw [sumN_congr hpt, sumN_sub]

theorem weight_minus_shift {N j : Nat} (w u : Nat → Int) (hN : 2 ≤ N) :
    u ((j + 2) % N) * w ((j + 2 + (N - 2)) % N) * u ((j + 2 + (N - 2)) % N) *
        u ((j + 2 + (N - 1)) % N) =
      w (j % N) * u (j % N) * u ((j + 1) % N) * u ((j + 2) % N) := by
  have h0 : j + 2 + (N - 2) = j + N := by omega
  have h1 : j + 2 + (N - 1) = j + 1 + N := by omega
  rw [h0, h1, add_mod_self_right, add_mod_self_right]
  grind

/-- `∑ u_k (P_w u)_k = ∑_j (w_{j+1} - w_j) u_j u_{j+1} u_{j+2}`. -/
theorem weighted_energy_telescopes {N : Nat} (w u : Nat → Int) (hN : 2 ≤ N) :
    weightedRaw N w u = sumN N (fun j => weightSummand N w u j) := by
  rw [weightedRaw_split]
  let minus : Nat → Int := fun k =>
    u (k % N) * w ((k + (N - 2)) % N) * u ((k + (N - 2)) % N) * u ((k + (N - 1)) % N)
  have hfold :
      sumN N (fun k => u (k % N) * w ((k + (N - 2)) % N) *
        u ((k + (N - 2)) % N) * u ((k + (N - 1)) % N)) = sumN N minus := rfl
  rw [hfold]
  have hper : ∀ t, minus (t + N) = minus t := by
    intro t
    simp only [minus, add_mod_self_right, add_mod_add_right]
  have hrot := cyclic_sum_rotate N 2 minus hper
  have hpt : ∀ j, j < N →
      minus (j + 2) = w (j % N) * u (j % N) * u ((j + 1) % N) * u ((j + 2) % N) := by
    intro j _hj
    simpa [minus] using weight_minus_shift w u hN
  have hsum := sumN_congr hpt
  rw [hrot] at hsum
  have hdiff : ∀ j, j < N →
      u (j % N) * w ((j + 1) % N) * u ((j + 1) % N) * u ((j + 2) % N) -
        w (j % N) * u (j % N) * u ((j + 1) % N) * u ((j + 2) % N) =
      weightSummand N w u j := by
    intro j _hj
    unfold weightSummand
    grind
  have hs := sumN_sub N
    (fun j => u (j % N) * w ((j + 1) % N) * u ((j + 1) % N) * u ((j + 2) % N))
    (fun j => w (j % N) * u (j % N) * u ((j + 1) % N) * u ((j + 2) % N))
  rw [hsum, ← hs, sumN_congr hdiff]

theorem weight_differences_zero_of_constant {N : Nat} (w : Nat → Int) (c : Int)
    (hN : 0 < N) (hc : ∀ i, i < N → w i = c) (j : Nat) (hj : j < N) :
    w ((j + 1) % N) = w (j % N) := by
  rw [Nat.mod_eq_of_lt hj, hc j hj]
  have hlt : (j + 1) % N < N := Nat.mod_lt _ hN
  rw [hc _ hlt]

theorem constant_weight_conserves {N : Nat} (w u : Nat → Int) (c : Int)
    (hN : 2 ≤ N) (hc : ∀ i, i < N → w i = c) :
    weightedRaw N w u = 0 := by
  rw [weighted_energy_telescopes w u hN]
  have hpt : ∀ j, j < N → weightSummand N w u j = 0 := by
    intro j hj
    unfold weightSummand
    rw [weight_differences_zero_of_constant w c (by omega) hc j hj, Int.sub_self]
    grind
  rw [sumN_congr hpt, sumN_zero]

def triSpike (N t i : Nat) : Int :=
  if i % N = t % N ∨ i % N = (t + 1) % N ∨ i % N = (t + 2) % N then 1 else 0

theorem window_shift_outside {N t : Nat} (hN : 4 ≤ N) (ht : t < N) :
    (t + 3) % N ≠ t ∧ (t + 3) % N ≠ (t + 1) % N ∧ (t + 3) % N ≠ (t + 2) % N := by
  have h3 : 3 < N := by omega
  have h2 : 2 < N := by omega
  have h1 : 1 < N := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hne := shift_mod_ne (N := N) (t := t) (d := 3) (e := 0) h3 (by omega) (by decide)
    have hr0 : (t + 0) % N = t := by rw [Nat.add_zero, Nat.mod_eq_of_lt ht]
    exact fun h => hne (h.trans hr0.symm)
  · exact shift_mod_ne (N := N) (t := t) (d := 3) (e := 1) h3 h1 (by decide)
  · exact shift_mod_ne (N := N) (t := t) (d := 3) (e := 2) h3 h2 (by decide)

theorem triSpike_zero_of_avoid {N t x : Nat}
    (h0 : x % N ≠ t % N) (h1 : x % N ≠ (t + 1) % N) (h2 : x % N ≠ (t + 2) % N) :
    triSpike N t x = 0 := by
  unfold triSpike
  rw [ite_eq_right (by
    intro h
    rcases h with h | h | h
    · exact h0 h
    · exact h1 h
    · exact h2 h)]

theorem triSpike_one_of_eq {N t x : Nat} (hx : x < N) (ht : t < N)
    (h : x = t ∨ x = (t + 1) % N ∨ x = (t + 2) % N) : triSpike N t x = 1 := by
  unfold triSpike
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt ht, ite_eq_left h]

theorem window_product {N t j : Nat} (hN : 4 ≤ N) (ht : t < N) (hj : j < N) :
    triSpike N t j * triSpike N t ((j + 1) % N) * triSpike N t ((j + 2) % N) =
      if j = t then (1 : Int) else 0 := by
  by_cases hjt : j = t
  · rw [hjt, ite_eq_left rfl]
    have h0 : triSpike N t t = 1 := triSpike_one_of_eq ht ht (Or.inl rfl)
    have h1 : triSpike N t ((t + 1) % N) = 1 :=
      triSpike_one_of_eq (Nat.mod_lt _ (by omega)) ht (Or.inr (Or.inl rfl))
    have h2 : triSpike N t ((t + 2) % N) = 1 :=
      triSpike_one_of_eq (Nat.mod_lt _ (by omega)) ht (Or.inr (Or.inr rfl))
    rw [h0, h1, h2]
    decide
  · rw [ite_eq_right hjt]
    have hout := window_shift_outside hN ht
    have hred3 : (t + 3) % N % N = (t + 3) % N := Nat.mod_mod _ _
    have htmod : t % N = t := Nat.mod_eq_of_lt ht
    by_cases h1 : j = (t + 1) % N
    · have houtside : triSpike N t ((j + 2) % N) = 0 := by
        have hidx' : (j + 2) % N = (t + 3) % N := by
          rw [h1, mod_add_mod (t + 1) 2 N]
        rw [hidx']
        apply triSpike_zero_of_avoid
        · rw [hred3, htmod]; exact hout.1
        · rw [hred3]; exact hout.2.1
        · rw [hred3]; exact hout.2.2
      rw [houtside]
      grind
    · by_cases h2 : j = (t + 2) % N
      · have houtside : triSpike N t ((j + 1) % N) = 0 := by
          have hidx : (j + 1) % N = (t + 3) % N := by
            rw [h2, mod_add_mod (t + 2) 1 N]
          rw [hidx]
          apply triSpike_zero_of_avoid
          · rw [hred3, htmod]; exact hout.1
          · rw [hred3]; exact hout.2.1
          · rw [hred3]; exact hout.2.2
        rw [houtside]
        grind
      · have h0 : triSpike N t j = 0 := by
          unfold triSpike
          rw [ite_eq_right (by
            intro h
            rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt ht] at h
            rcases h with h | h | h
            · exact hjt h
            · exact h1 h
            · exact h2 h)]
        rw [h0]
        grind

theorem weightedRaw_on_window {N t : Nat} (w : Nat → Int) (hN : 4 ≤ N) (ht : t < N) :
    weightedRaw N w (triSpike N t) = w ((t + 1) % N) - w t := by
  have htel := weighted_energy_telescopes w (triSpike N t)
      (Nat.le_trans (by decide : 2 ≤ 4) hN)
  rw [htel]
  have hpt : ∀ j, j < N → weightSummand N w (triSpike N t) j =
      if j = t then w ((t + 1) % N) - w t else 0 := by
    intro j hj
    unfold weightSummand
    have hprod := window_product hN ht hj
    rw [Nat.mod_eq_of_lt hj]
    by_cases hjt : j = t
    · rw [hjt, ite_eq_left rfl]
      have h0 : triSpike N t t = 1 := triSpike_one_of_eq ht ht (Or.inl rfl)
      have h1 : triSpike N t ((t + 1) % N) = 1 :=
        triSpike_one_of_eq (Nat.mod_lt _ (by omega)) ht (Or.inr (Or.inl rfl))
      have h2 : triSpike N t ((t + 2) % N) = 1 :=
        triSpike_one_of_eq (Nat.mod_lt _ (by omega)) ht (Or.inr (Or.inr rfl))
      rw [h0, h1, h2]
      grind
    · have hz :
          triSpike N t j * triSpike N t ((j + 1) % N) * triSpike N t ((j + 2) % N) = 0 := by
        rw [hprod, ite_eq_right hjt]
      have hassoc :
          (w ((j + 1) % N) - w j) * triSpike N t j * triSpike N t ((j + 1) % N) *
              triSpike N t ((j + 2) % N) =
            (w ((j + 1) % N) - w j) *
              (triSpike N t j * triSpike N t ((j + 1) % N) * triSpike N t ((j + 2) % N)) := by
        grind
      rw [hassoc, hz, ite_eq_right hjt]
      grind
  rw [sumN_congr hpt]
  simpa using sumN_indicator ht (w ((t + 1) % N) - w t)

theorem cycle_constant_of_steps {N : Nat} (w : Nat → Int) (hN : 0 < N)
    (h : ∀ j, j < N → w ((j + 1) % N) = w j) :
    ∀ i, i < N → w i = w 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < N := by omega
    have hstep := h i hi'
    rw [Nat.mod_eq_of_lt (by omega : i + 1 < N)] at hstep
    rw [hstep, ih hi']

/-- Weight rigidity: `∑ u_k²` is invariant under `P_w` iff `w` is constant on the cycle. -/
theorem weight_rigidity_iff {N : Nat} (w : Nat → Int) (hN : 4 ≤ N) :
    (∀ u, weightedRaw N w u = 0) ↔ (∀ j, j < N → w ((j + 1) % N) = w j) := by
  constructor
  · intro hinv j hj
    have hspike := weightedRaw_on_window w hN hj
    have hzero := hinv (triSpike N j)
    omega
  · intro hdiff u
    have hconst : ∀ i, i < N → w i = w 0 :=
      cycle_constant_of_steps w (by omega) hdiff
    exact constant_weight_conserves w u (w 0) (by omega) hconst

-- Proposed dimension formula (arithmetic definition only). `g = gcd(N, 3)`, `p2 = gcd(N, 2)`.

def g3 (N : Nat) : Nat := Nat.gcd N 3
def p2 (N : Nat) : Nat := Nat.gcd N 2
def dimQ2 (N : Nat) : Nat := g3 N * (g3 N + 1) / 2 + p2 N

def mod6Dim : Nat → Nat
  | 0 => 8
  | 1 => 2
  | 2 => 3
  | 3 => 7
  | 4 => 3
  | 5 => 2
  | _ => 0

theorem gcd_mod_self (a d : Nat) : Nat.gcd a d = Nat.gcd (a % d) d := by
  rw [Nat.gcd_comm a d, Nat.gcd_rec d a]

theorem mod_two_of_mod_six (N : Nat) : N % 2 = (N % 6) % 2 := by
  have hN : 6 * (N / 6) + N % 6 = N := Nat.div_add_mod N 6
  have h6 : 6 * (N / 6) % 2 = 0 := by
    have : 6 * (N / 6) = 2 * (3 * (N / 6)) := by omega
    rw [this, Nat.mul_mod_right]
  have hleft : N % 2 = (6 * (N / 6) + N % 6) % 2 := congrArg (fun x => x % 2) hN.symm
  rw [hleft, Nat.add_mod, h6, Nat.zero_add, Nat.mod_mod]

theorem mod_three_of_mod_six (N : Nat) : N % 3 = (N % 6) % 3 := by
  have hN : 6 * (N / 6) + N % 6 = N := Nat.div_add_mod N 6
  have h6 : 6 * (N / 6) % 3 = 0 := by
    have : 6 * (N / 6) = 3 * (2 * (N / 6)) := by omega
    rw [this, Nat.mul_mod_right]
  have hleft : N % 3 = (6 * (N / 6) + N % 6) % 3 := congrArg (fun x => x % 3) hN.symm
  rw [hleft, Nat.add_mod, h6, Nat.zero_add, Nat.mod_mod]

/-- For every `N`, the quadratic-count formula equals the residue table
`8, 2, 3, 7, 3, 2` at `N mod 6`. This evaluates the proposed formula, not the dimension of an invariant space. -/
theorem dimQ2_mod6 (N : Nat) : dimQ2 N = mod6Dim (N % 6) := by
  have h2 : Nat.gcd N 2 = Nat.gcd ((N % 6) % 2) 2 := by
    rw [gcd_mod_self, mod_two_of_mod_six]
  have h3 : Nat.gcd N 3 = Nat.gcd ((N % 6) % 3) 3 := by
    rw [gcd_mod_self, mod_three_of_mod_six]
  have hr : N % 6 < 6 := Nat.mod_lt _ (by decide : 0 < 6)
  generalize hr' : N % 6 = r at hr h2 h3
  match r with
  | 0 => simp [dimQ2, g3, p2, mod6Dim, h2, h3, Nat.gcd_zero_left]
  | 1 => simp [dimQ2, g3, p2, mod6Dim, h2, h3]
  | 2 => simp [dimQ2, g3, p2, mod6Dim, h2, h3]
  | 3 => simp [dimQ2, g3, p2, mod6Dim, h2, h3, Nat.gcd_zero_left]
  | 4 => simp [dimQ2, g3, p2, mod6Dim, h2, h3]
  | 5 => simp [dimQ2, g3, p2, mod6Dim, h2, h3]
  | n + 6 => omega

theorem mod6_residue_table :
    mod6Dim 0 = 8 ∧ mod6Dim 1 = 2 ∧ mod6Dim 2 = 3 ∧
    mod6Dim 3 = 7 ∧ mod6Dim 4 = 3 ∧ mod6Dim 5 = 2 := by
  decide

theorem dimQ2_certified_lengths :
    dimQ2 4 = 3 ∧ dimQ2 5 = 2 ∧ dimQ2 6 = 8 ∧ dimQ2 7 = 2 ∧
    dimQ2 8 = 3 ∧ dimQ2 9 = 7 ∧ dimQ2 11 = 2 ∧ dimQ2 12 = 8 ∧
    dimQ2 15 = 7 ∧ dimQ2 16 = 3 ∧ dimQ2 21 = 7 ∧ dimQ2 30 = 8 := by
  decide

def symDim (N : Nat) : Nat := N * (N + 1) / 2

/-- The proposed formula is restricted to `N ≥ 4`: at `N = 3`, `P ≡ 0`, and the formula returns 7 against ambient dimension 6. -/
theorem n3_formula_exceeds_ambient :
    dimQ2 3 = 7 ∧ symDim 3 = 6 ∧ symDim 3 < dimQ2 3 := by
  decide

theorem coset_second_distinct {N r : Nat} (hN : 4 ≤ N) (hr : r < g3 N) :
    (r + 3) % N ≠ r ∧ ((r + 3) % N) % g3 N = r % g3 N := by
  have hgpos : 0 < g3 N := Nat.gcd_pos_of_pos_right N (by decide : 0 < 3)
  have hlt : r < N := by
    have hdv : g3 N ∣ N := Nat.gcd_dvd_left N 3
    have hle : g3 N ≤ N := Nat.le_of_dvd (by omega) hdv
    omega
  refine ⟨?_, ?_⟩
  · intro h
    have hne := shift_mod_ne (N := N) (t := r) (d := 3) (e := 0) (by omega) (by omega) (by decide)
    have hr0 : (r + 0) % N = r := by rw [Nat.add_zero, Nat.mod_eq_of_lt hlt]
    exact hne (h.trans hr0.symm)
  · have hg3 : 3 % g3 N = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right N 3)
    have hNg : N % g3 N = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left N 3)
    have hbridge : (r + 3) % N % g3 N = (r + 3) % g3 N := by
      have hsplit : r + 3 = N * ((r + 3) / N) + (r + 3) % N := (Nat.div_add_mod (r + 3) N).symm
      have hmul : N * ((r + 3) / N) % g3 N = 0 := by
        rw [Nat.mul_mod, hNg, Nat.zero_mul, Nat.zero_mod]
      have hright :
          (N * ((r + 3) / N) + (r + 3) % N) % g3 N = (r + 3) % N % g3 N := by
        rw [Nat.add_mod, hmul, Nat.zero_add, Nat.mod_mod]
      have hcong := congrArg (fun z => z % g3 N) hsplit
      rw [hright] at hcong
      exact hcong.symm
    have hadd : (r + 3) % g3 N = r % g3 N := by
      have hmod := Nat.add_mod r 3 (g3 N)
      rw [hmod, hg3, Nat.mod_eq_of_lt hr, Nat.add_zero, Nat.mod_eq_of_lt hr]
    rw [hbridge, hadd]

/-- For `N ≥ 4` every step-3 coset has at least two sites, so `L_r²` has an off-diagonal pair. -/
theorem coset_size_witness {N r : Nat} (hN : 4 ≤ N) (hr : r < g3 N) :
    r < N ∧ (r + 3) % N < N ∧ r ≠ (r + 3) % N ∧ r % g3 N = ((r + 3) % N) % g3 N := by
  have hsec := coset_second_distinct hN hr
  have hgpos : 0 < g3 N := Nat.gcd_pos_of_pos_right N (by decide : 0 < 3)
  have hdv : g3 N ∣ N := Nat.gcd_dvd_left N 3
  have hle : g3 N ≤ N := Nat.le_of_dvd (by omega) hdv
  have hrN : r < N := by omega
  refine ⟨hrN, Nat.mod_lt _ (by omega), hsec.1.symm, ?_⟩
  exact hsec.2.symm

-- Quadratic integrals of the standard width-3 field.

def derivQuad (N : Nat) (H : Nat → Nat → Int) (u : Nat → Int) : Int :=
  sumN N (fun i => sumN N (fun j => H i j * u i * triad N 1 2 u j))

def SymH (N : Nat) (H : Nat → Nat → Int) : Prop :=
  ∀ i j, i < N → j < N → H i j = H j i

theorem sumN_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero =>
    show (0 : Int) = 0 * c
    rw [Int.zero_mul]
  | succ k ih =>
    rw [sumN, sumN, ih, Int.add_mul]

theorem sumN_swap (n : Nat) (f : Nat → Nat → Int) :
    sumN n (fun i => sumN n (fun j => f i j)) =
      sumN n (fun j => sumN n (fun i => f i j)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hL : sumN (k + 1) (fun i => sumN (k + 1) (fun j => f i j)) =
        sumN k (fun i => sumN (k + 1) (fun j => f i j)) +
          sumN (k + 1) (fun j => f k j) := by rfl
    have hLin : sumN k (fun i => sumN (k + 1) (fun j => f i j)) =
        sumN k (fun i => sumN k (fun j => f i j) + f i k) := by
      apply sumN_congr
      intro i _hi
      rfl
    have hRend : sumN (k + 1) (fun j => f k j) =
        sumN k (fun j => f k j) + f k k := by rfl
    have hR : sumN (k + 1) (fun j => sumN (k + 1) (fun i => f i j)) =
        sumN k (fun j => sumN (k + 1) (fun i => f i j)) +
          sumN (k + 1) (fun i => f i k) := by rfl
    have hRin : sumN k (fun j => sumN (k + 1) (fun i => f i j)) =
        sumN k (fun j => sumN k (fun i => f i j) + f k j) := by
      apply sumN_congr
      intro j _hj
      rfl
    have hSend : sumN (k + 1) (fun i => f i k) =
        sumN k (fun i => f i k) + f k k := by rfl
    rw [hL, hLin, sumN_add, ih, hRend, hR, hRin, sumN_add, hSend]
    grind

theorem sumN_mask_scale {n : Nat} {p : Nat → Prop} [DecidablePred p] (c : Int) (f : Nat → Int) :
    sumN n (fun j => if p j then c * f j else 0) =
      c * sumN n (fun j => if p j then f j else 0) := by
  have hpt : ∀ j, j < n →
      (if p j then c * f j else 0) = c * (if p j then f j else 0) := by
    intro j _hj
    by_cases hp : p j
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp, Int.mul_zero]
  rw [sumN_congr hpt, sumN_mul_left]

theorem sumN_and_factor {n : Nat} {p q : Nat → Prop} [DecidablePred p] [DecidablePred q]
    (u v : Nat → Int) :
    sumN n (fun i => sumN n (fun j => if p i ∧ q j then u i * v j else 0)) =
      sumN n (fun i => if p i then u i else 0) *
        sumN n (fun j => if q j then v j else 0) := by
  let S : Int := sumN n (fun j => if q j then v j else 0)
  have hinner : ∀ i, i < n →
      sumN n (fun j => if p i ∧ q j then u i * v j else 0) =
        (if p i then u i else 0) * S := by
    intro i _hi
    by_cases hp : p i
    · have hpt : ∀ j, j < n →
          (if p i ∧ q j then u i * v j else 0) = if q j then u i * v j else 0 := by
        intro j _hj
        by_cases hq : q j
        · rw [ite_eq_left (And.intro hp hq), ite_eq_left hq]
        · have hn : ¬ (p i ∧ q j) := fun h => hq h.2
          rw [ite_eq_right hn, ite_eq_right hq]
      rw [sumN_congr hpt, sumN_mask_scale, ite_eq_left hp]
    · have hpt : ∀ j, j < n → (if p i ∧ q j then u i * v j else 0) = 0 := by
        intro j _hj
        have hn : ¬ (p i ∧ q j) := fun h => hp h.1
        rw [ite_eq_right hn]
      rw [sumN_congr hpt, sumN_zero, ite_eq_right hp, Int.zero_mul]
  have hfold : sumN n (fun i => (if p i then u i else 0) * S) =
      sumN n (fun i => if p i then u i else 0) * S := sumN_mul_right n S _
  have hsum := sumN_congr hinner
  rw [hsum, hfold]

/-- Contraction of a coefficient vector against the standard triad. -/
def linFlux (N : Nat) (c : Nat → Int) (u : Nat → Int) : Int :=
  sumN N (fun k => c k * triad N 1 2 u k)

theorem linFlux_expand {N : Nat} (c : Nat → Int) (u : Nat → Int) (hN : 2 ≤ N) :
    linFlux N c u =
      sumN N (fun m =>
        (c ((m + (N - 1)) % N) - c ((m + 2) % N)) * u m * u ((m + 1) % N)) := by
  unfold linFlux triad
  have hdis : ∀ k, k < N →
      c k * (u ((k + 1) % N) * u ((k + 2) % N) -
        u ((k + (N - 1)) % N) * u ((k + (N - 2)) % N)) =
      c k * u ((k + 1) % N) * u ((k + 2) % N) -
        c k * u ((k + (N - 2)) % N) * u ((k + (N - 1)) % N) := by
    intro k _hk
    grind
  rw [sumN_congr hdis, sumN_sub]
  let plus : Nat → Int := fun t =>
    c (t % N) * u ((t + 1) % N) * u ((t + 2) % N)
  let minus : Nat → Int := fun t =>
    c (t % N) * u ((t + (N - 2)) % N) * u ((t + (N - 1)) % N)
  have hplus0 : sumN N (fun k => c k * u ((k + 1) % N) * u ((k + 2) % N)) = sumN N plus := by
    apply sumN_congr
    intro k hk
    show c k * u ((k + 1) % N) * u ((k + 2) % N) = plus k
    dsimp only [plus]
    rw [Nat.mod_eq_of_lt hk]
  have hminus0 : sumN N (fun k =>
      c k * u ((k + (N - 2)) % N) * u ((k + (N - 1)) % N)) = sumN N minus := by
    apply sumN_congr
    intro k hk
    show c k * u ((k + (N - 2)) % N) * u ((k + (N - 1)) % N) = minus k
    dsimp only [minus]
    rw [Nat.mod_eq_of_lt hk]
  have hperP : ∀ t, plus (t + N) = plus t := by
    intro t
    show c ((t + N) % N) * u ((t + N + 1) % N) * u ((t + N + 2) % N) =
      c (t % N) * u ((t + 1) % N) * u ((t + 2) % N)
    rw [add_mod_self_right, add_mod_add_right, add_mod_add_right]
  have hperM : ∀ t, minus (t + N) = minus t := by
    intro t
    show c ((t + N) % N) * u ((t + N + (N - 2)) % N) * u ((t + N + (N - 1)) % N) =
      c (t % N) * u ((t + (N - 2)) % N) * u ((t + (N - 1)) % N)
    rw [add_mod_self_right, add_mod_add_right, add_mod_add_right]
  have hrotP := cyclic_sum_rotate N (N - 1) plus hperP
  have hrotM := cyclic_sum_rotate N 2 minus hperM
  have hagreeP : ∀ m, m < N → plus (m + (N - 1)) =
      c ((m + (N - 1)) % N) * u m * u ((m + 1) % N) := by
    intro m hm
    show c ((m + (N - 1)) % N) * u ((m + (N - 1) + 1) % N) * u ((m + (N - 1) + 2) % N) =
      c ((m + (N - 1)) % N) * u m * u ((m + 1) % N)
    have h1 : m + (N - 1) + 1 = m + N := by omega
    have h2 : m + (N - 1) + 2 = m + 1 + N := by omega
    rw [h1, h2, add_mod_self_right, Nat.mod_eq_of_lt hm, add_mod_self_right]
  have hagreeM : ∀ m, m < N → minus (m + 2) =
      c ((m + 2) % N) * u m * u ((m + 1) % N) := by
    intro m hm
    show c ((m + 2) % N) * u ((m + 2 + (N - 2)) % N) * u ((m + 2 + (N - 1)) % N) =
      c ((m + 2) % N) * u m * u ((m + 1) % N)
    have h1 : m + 2 + (N - 2) = m + N := by omega
    have h2 : m + 2 + (N - 1) = m + 1 + N := by omega
    rw [h1, h2, add_mod_self_right, Nat.mod_eq_of_lt hm, add_mod_self_right]
  have hsumP := sumN_congr hagreeP
  have hsumM := sumN_congr hagreeM
  rw [hrotP] at hsumP
  rw [hrotM] at hsumM
  rw [hplus0, hminus0, hsumP, hsumM, ← sumN_sub]
  apply sumN_congr
  intro m _hm
  grind

theorem period3_indices_agree {N : Nat} (c : Nat → Int)
    (hper : ∀ t, c ((t + 3) % N) = c (t % N)) (m : Nat) (hN : 2 ≤ N) :
    c ((m + 2) % N) = c ((m + (N - 1)) % N) := by
  have hsum : m + (N - 1) + 3 = m + 2 + N := by omega
  have hidx : ((m + (N - 1)) % N + 3) % N = (m + 2) % N := by
    rw [mod_add_mod, hsum, add_mod_self_right]
  have hstep := hper ((m + (N - 1)) % N)
  rw [hidx] at hstep
  have hred : (m + (N - 1)) % N % N = (m + (N - 1)) % N := Nat.mod_mod _ _
  rw [hred] at hstep
  exact hstep

/-- A coefficient vector of period 3 is a linear integral of `P`. -/
theorem period3_linear_integral {N : Nat} (c : Nat → Int) (u : Nat → Int) (hN : 2 ≤ N)
    (hper : ∀ t, c ((t + 3) % N) = c (t % N)) : linFlux N c u = 0 := by
  rw [linFlux_expand c u hN]
  have hpt : ∀ m, m < N →
      (c ((m + (N - 1)) % N) - c ((m + 2) % N)) * u m * u ((m + 1) % N) = 0 := by
    intro m _hm
    rw [period3_indices_agree c hper m hN, Int.sub_self]
    grind
  rw [sumN_congr hpt, sumN_zero]

theorem coset_mod_step {g i : Nat} (hg : g ∣ 3) (hg0 : 0 < g) :
    (i + 3) % g = i % g := by
  have h3 : 3 % g = 0 := Nat.mod_eq_zero_of_dvd hg
  rw [Nat.add_mod, h3, Nat.add_zero, Nat.mod_mod]

theorem cosetMask_period3 {g r i : Nat} (hg : g ∣ 3) (hg0 : 0 < g) :
    (if (i + 3) % g = r then (1 : Int) else 0) = if i % g = r then 1 else 0 := by
  rw [coset_mod_step hg hg0]

/-- Each step-3 coset charge has vanishing flux through `P`. -/
theorem coset_flux_zero {N r : Nat} (u : Nat → Int) (hN : 2 ≤ N) (hr : r < g3 N) :
    linFlux N (fun i => if i % g3 N = r then 1 else 0) u = 0 := by
  apply period3_linear_integral _ u hN
  intro t
  have hg : g3 N ∣ 3 := Nat.gcd_dvd_right N 3
  have hg0 : 0 < g3 N := Nat.gcd_pos_of_pos_right N (by decide : 0 < 3)
  have hres : ((t + 3) % N) % g3 N = t % N % g3 N := by
    have hdvd : g3 N ∣ N := Nat.gcd_dvd_left N 3
    rw [Nat.mod_mod_of_dvd (t + 3) hdvd, coset_mod_step hg hg0, Nat.mod_mod_of_dvd t hdvd]
  by_cases h0 : t % N % g3 N = r
  · rw [ite_eq_left (by rw [hres]; exact h0), ite_eq_left h0]
  · rw [ite_eq_right (by rw [hres]; exact h0), ite_eq_right h0]

def chargeHess (g r s i j : Nat) : Int :=
  if (i % g = r ∧ j % g = s) ∨ (i % g = s ∧ j % g = r) then 1 else 0

theorem chargeHess_same {g r i j : Nat} :
    chargeHess g r r i j = if i % g = r ∧ j % g = r then 1 else 0 := by
  unfold chargeHess
  by_cases h : i % g = r ∧ j % g = r
  · rw [ite_eq_left (Or.inl h), ite_eq_left h]
  · have hor : ¬ ((i % g = r ∧ j % g = r) ∨ (i % g = r ∧ j % g = r)) := by
      intro hc
      rcases hc with hc | hc
      · exact h hc
      · exact h hc
    rw [ite_eq_right hor, ite_eq_right h]

theorem chargeHess_split {g r s i j : Nat} (hrs : r ≠ s) :
    chargeHess g r s i j =
      (if i % g = r ∧ j % g = s then (1 : Int) else 0) +
        (if i % g = s ∧ j % g = r then 1 else 0) := by
  unfold chargeHess
  by_cases h1 : i % g = r ∧ j % g = s
  · have h2 : ¬ (i % g = s ∧ j % g = r) := by
      intro h
      exact hrs (h1.1.symm.trans h.1)
    rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right h2, Int.add_zero]
  · by_cases h2 : i % g = s ∧ j % g = r
    · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, Int.zero_add]
    · have hor : ¬ ((i % g = r ∧ j % g = s) ∨ (i % g = s ∧ j % g = r)) := by
        intro h
        rcases h with h | h
        · exact h1 h
        · exact h2 h
      rw [ite_eq_right hor, ite_eq_right h1, ite_eq_right h2, Int.zero_add]

/-- `L_r²` is a quadratic integral: its Hessian contraction is `L_r` times the coset flux. -/
theorem charge_square_integral {N r : Nat} (u : Nat → Int) (hN : 4 ≤ N) (hr : r < g3 N) :
    derivQuad N (chargeHess (g3 N) r r) u = 0 := by
  unfold derivQuad
  have hpt : ∀ i, i < N →
      sumN N (fun j => chargeHess (g3 N) r r i j * u i * triad N 1 2 u j) =
        (if i % g3 N = r then u i else 0) *
          linFlux N (fun t => if t % g3 N = r then 1 else 0) u := by
    intro i _hi
    simp only [chargeHess_same]
    have hmul : ∀ j, j < N →
        (if i % g3 N = r ∧ j % g3 N = r then (1 : Int) else 0) * u i * triad N 1 2 u j =
          if i % g3 N = r ∧ j % g3 N = r then u i * triad N 1 2 u j else 0 := by
      intro j _hj
      by_cases h : i % g3 N = r ∧ j % g3 N = r
      · rw [ite_eq_left h, ite_eq_left h, Int.one_mul]
      · rw [ite_eq_right h, ite_eq_right h, Int.zero_mul, Int.zero_mul]
    rw [sumN_congr hmul]
    by_cases hip : i % g3 N = r
    · have hpt2 : ∀ j, j < N →
          (if i % g3 N = r ∧ j % g3 N = r then u i * triad N 1 2 u j else 0) =
            u i * (if j % g3 N = r then triad N 1 2 u j else 0) := by
        intro j _hj
        by_cases hj : j % g3 N = r
        · rw [ite_eq_left (And.intro hip hj), ite_eq_left hj]
        · have hn : ¬ (i % g3 N = r ∧ j % g3 N = r) := fun h => hj h.2
          rw [ite_eq_right hn, ite_eq_right hj, Int.mul_zero]
      have hcf : ∀ j, j < N →
          (if j % g3 N = r then (1 : Int) else 0) * triad N 1 2 u j =
            if j % g3 N = r then triad N 1 2 u j else 0 := by
        intro j _hj
        by_cases hj : j % g3 N = r
        · rw [ite_eq_left hj, ite_eq_left hj, Int.one_mul]
        · rw [ite_eq_right hj, ite_eq_right hj, Int.zero_mul]
      rw [sumN_congr hpt2, sumN_mul_left, ← sumN_congr hcf, ite_eq_left hip]
      rfl
    · have hpt2 : ∀ j, j < N →
          (if i % g3 N = r ∧ j % g3 N = r then u i * triad N 1 2 u j else 0) = 0 := by
        intro j _hj
        have hn : ¬ (i % g3 N = r ∧ j % g3 N = r) := fun h => hip h.1
        rw [ite_eq_right hn]
      rw [sumN_congr hpt2, sumN_zero, ite_eq_right hip, Int.zero_mul]
  rw [sumN_congr hpt, sumN_mul_right, coset_flux_zero u (by omega) hr, Int.mul_zero]

/-- For `r ≠ s`, `L_r L_s` is a quadratic integral. -/
theorem charge_cross_integral {N r s : Nat} (u : Nat → Int) (hN : 4 ≤ N)
    (hr : r < g3 N) (hs : s < g3 N) (hrs : r ≠ s) :
    derivQuad N (chargeHess (g3 N) r s) u = 0 := by
  unfold derivQuad
  have hsplit : ∀ i j, chargeHess (g3 N) r s i j * u i * triad N 1 2 u j =
      (if i % g3 N = r ∧ j % g3 N = s then u i * triad N 1 2 u j else 0) +
        (if i % g3 N = s ∧ j % g3 N = r then u i * triad N 1 2 u j else 0) := by
    intro i j
    rw [chargeHess_split hrs]
    by_cases h1 : i % g3 N = r ∧ j % g3 N = s
    · have h2 : ¬ (i % g3 N = s ∧ j % g3 N = r) := by
        intro h
        exact hrs (h1.1.symm.trans h.1)
      simp only [ite_eq_left h1, ite_eq_right h2, Int.add_zero, Int.one_mul]
    · by_cases h2 : i % g3 N = s ∧ j % g3 N = r
      · simp only [ite_eq_right h1, ite_eq_left h2, Int.zero_add, Int.one_mul]
      · simp only [ite_eq_right h1, ite_eq_right h2, Int.add_zero, Int.zero_mul]
  have hrow : ∀ i, i < N →
      sumN N (fun j => chargeHess (g3 N) r s i j * u i * triad N 1 2 u j) =
        (if i % g3 N = r then u i else 0) *
            linFlux N (fun t => if t % g3 N = s then 1 else 0) u +
          (if i % g3 N = s then u i else 0) *
            linFlux N (fun t => if t % g3 N = r then 1 else 0) u := by
    intro i hi
    rw [sumN_congr (fun j _hj => hsplit i j), sumN_add]
    have hA : sumN N (fun j => if i % g3 N = r ∧ j % g3 N = s then u i * triad N 1 2 u j else 0) =
        (if i % g3 N = r then u i else 0) *
          linFlux N (fun t => if t % g3 N = s then 1 else 0) u := by
      by_cases hip : i % g3 N = r
      · have hpt : ∀ j, j < N →
            (if i % g3 N = r ∧ j % g3 N = s then u i * triad N 1 2 u j else 0) =
              u i * (if j % g3 N = s then triad N 1 2 u j else 0) := by
          intro j _hj
          by_cases hj : j % g3 N = s
          · rw [ite_eq_left (And.intro hip hj), ite_eq_left hj]
          · have hn : ¬ (i % g3 N = r ∧ j % g3 N = s) := fun h => hj h.2
            rw [ite_eq_right hn, ite_eq_right hj, Int.mul_zero]
        have hcf : ∀ j, j < N →
            (if j % g3 N = s then (1 : Int) else 0) * triad N 1 2 u j =
              if j % g3 N = s then triad N 1 2 u j else 0 := by
          intro j _hj
          by_cases hj : j % g3 N = s
          · rw [ite_eq_left hj, ite_eq_left hj, Int.one_mul]
          · rw [ite_eq_right hj, ite_eq_right hj, Int.zero_mul]
        rw [sumN_congr hpt, sumN_mul_left, ← sumN_congr hcf, ite_eq_left hip]
        rfl
      · have hpt : ∀ j, j < N →
            (if i % g3 N = r ∧ j % g3 N = s then u i * triad N 1 2 u j else 0) = 0 := by
          intro j _hj
          rw [ite_eq_right (fun h => hip h.1)]
        rw [sumN_congr hpt, sumN_zero, ite_eq_right hip, Int.zero_mul]
    have hB : sumN N (fun j => if i % g3 N = s ∧ j % g3 N = r then u i * triad N 1 2 u j else 0) =
        (if i % g3 N = s then u i else 0) *
          linFlux N (fun t => if t % g3 N = r then 1 else 0) u := by
      by_cases hip : i % g3 N = s
      · have hpt : ∀ j, j < N →
            (if i % g3 N = s ∧ j % g3 N = r then u i * triad N 1 2 u j else 0) =
              u i * (if j % g3 N = r then triad N 1 2 u j else 0) := by
          intro j _hj
          by_cases hj : j % g3 N = r
          · rw [ite_eq_left (And.intro hip hj), ite_eq_left hj]
          · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj, Int.mul_zero]
        have hcf : ∀ j, j < N →
            (if j % g3 N = r then (1 : Int) else 0) * triad N 1 2 u j =
              if j % g3 N = r then triad N 1 2 u j else 0 := by
          intro j _hj
          by_cases hj : j % g3 N = r
          · rw [ite_eq_left hj, ite_eq_left hj, Int.one_mul]
          · rw [ite_eq_right hj, ite_eq_right hj, Int.zero_mul]
        rw [sumN_congr hpt, sumN_mul_left, ← sumN_congr hcf, ite_eq_left hip]
        rfl
      · have hpt : ∀ j, j < N →
            (if i % g3 N = s ∧ j % g3 N = r then u i * triad N 1 2 u j else 0) = 0 := by
          intro j _hj
          rw [ite_eq_right (fun h => hip h.1)]
        rw [sumN_congr hpt, sumN_zero, ite_eq_right hip, Int.zero_mul]
    rw [hA, hB]
  rw [sumN_congr hrow, sumN_add, sumN_mul_right, sumN_mul_right,
    coset_flux_zero u (by omega) hs, coset_flux_zero u (by omega) hr, Int.mul_zero, Int.mul_zero,
    Int.add_zero]

/-- Every charge product `L_r L_s`, including squares, is a quadratic integral. -/
theorem charge_product_integral {N r s : Nat} (u : Nat → Int) (hN : 4 ≤ N)
    (hr : r < g3 N) (hs : s < g3 N) :
    derivQuad N (chargeHess (g3 N) r s) u = 0 := by
  by_cases hrs : r = s
  · rw [hrs]
    exact charge_square_integral u hN hs
  · exact charge_cross_integral u hN hr hs hrs
