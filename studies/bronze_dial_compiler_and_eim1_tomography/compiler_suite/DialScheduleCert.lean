/-!
Step 4: schedule certificates for copying `n` tiles through `b` one-tile buffers. Core `Init` only, no Mathlib, no `sorry`.
A read issued at `t` delivers at `t + ra`; a write issued at `t` frees its buffer at `t + wa`; `p` issues per cycle per direction.
Schedules are in tile order (tile `i` uses buffer `i % b`).

Main results
* `Cert.sound`             the Boolean checker accepts only legal schedules
* `Cert.lower_bound`       every accepted schedule obeys the chain bound, for all n b p ra wa
* `optimal_23`             n=16 b=4 ra=4 wa=1 p=1: nothing finishes before cycle 23, and `retimed_ok` reaches it
* `closed_legal`, `closed_makespan`   the O(1) closed form is legal and optimal for EVERY machine (reads in tile order)
* `Release.*`              zero-stall prefetch tables: sound checker, necessity of the margin, start-up obstruction
-/

structure Machine where
  n : Nat
  b : Nat
  ra : Nat
  wa : Nat
  p : Nat

/-- What tile `i` must satisfy: data ready, buffer freed, read port free, write port free. -/
def Legal (m : Machine) (r w : Nat → Nat) (i : Nat) : Prop :=
  r i + m.ra ≤ w i ∧
  (i + m.b < m.n → w i + m.wa ≤ r (i + m.b)) ∧
  (i + m.p < m.n → r i + 1 ≤ r (i + m.p)) ∧
  (i + m.p < m.n → w i + 1 ≤ w (i + m.p))

instance (m : Machine) (r w : Nat → Nat) (i : Nat) : Decidable (Legal m r w i) := by
  unfold Legal; infer_instance

def Schedule (m : Machine) (r w : Nat → Nat) : Prop := ∀ i, i < m.n → Legal m r w i

/-- `k` port steps and then `j` buffer reuses cost at least `k + j (ra + wa)` cycles. -/
theorem Schedule.chain {m : Machine} {r w : Nat → Nat} (h : Schedule m r w) (k j : Nat) :
    k * m.p + j * m.b < m.n → k + j * (m.ra + m.wa) ≤ r (k * m.p + j * m.b) := by
  induction j with
  | zero =>
    intro hk
    simp only [Nat.zero_mul, Nat.add_zero] at hk ⊢
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Nat.succ_mul] at hk ⊢
      have a := ih (by omega)
      have s := (h (k * m.p) (by omega)).2.2.1 hk
      omega
  | succ j ih =>
    intro hj
    rw [Nat.succ_mul, ← Nat.add_assoc] at hj
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc (k * m.p)]
    have a := ih (by omega)
    have s := h (k * m.p + j * m.b) (by omega)
    have d := s.1
    have f := s.2.1 hj
    omega

/-- Lower bound: tile `k p + j b` cannot finish before `k + (j+1)(ra + wa)`. -/
theorem Schedule.lower_bound {m : Machine} {r w : Nat → Nat} (h : Schedule m r w) (k j : Nat)
    (hi : k * m.p + j * m.b < m.n) :
    k + j * (m.ra + m.wa) + (m.ra + m.wa) ≤ w (k * m.p + j * m.b) + m.wa := by
  have a := h.chain k j hi
  have d := (h _ hi).1
  omega

/-! ### Finite certificates -/

structure Cert where
  m : Machine
  rd : Array Nat
  wr : Array Nat

def Cert.r (c : Cert) (i : Nat) : Nat := c.rd.getD i 0
def Cert.w (c : Cert) (i : Nat) : Nat := c.wr.getD i 0

def Cert.check (c : Cert) : Bool :=
  c.rd.size == c.m.n && c.wr.size == c.m.n && (List.range c.m.n).all fun i => decide (Legal c.m c.r c.w i)

theorem Cert.sound {c : Cert} (h : c.check = true) : Schedule c.m c.r c.w := by
  intro i hi
  simp only [Cert.check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.2 i hi

theorem Cert.lower_bound {c : Cert} (h : c.check = true) (k j : Nat) (hi : k * c.m.p + j * c.m.b < c.m.n) :
    k + j * (c.m.ra + c.m.wa) + (c.m.ra + c.m.wa) ≤ c.w (k * c.m.p + j * c.m.b) + c.m.wa :=
  (Cert.sound h).lower_bound k j hi

/-- n=16, b=4, read latency 4, write latency 1, one read and one write port. -/
def dial16 : Machine := ⟨16, 4, 4, 1, 1⟩

def retimed : Cert where
  m := dial16
  rd := #[0,1,2,3, 5,6,7,8, 10,11,12,13, 15,16,17,18]
  wr := #[4,5,6,7, 9,10,11,12, 14,15,16,17, 19,20,21,22]

theorem retimed_ok : retimed.check = true := by decide

theorem retimed_ends_23 : retimed.w 15 + dial16.wa = 23 := by decide

/-- No legal tile-order schedule for this machine finishes before cycle 23. -/
theorem optimal_23 {r w : Nat → Nat} (h : Schedule dial16 r w) : 23 ≤ w 15 + 1 := by
  have := h.lower_bound 3 3 (by decide)
  simpa [dial16] using this

/-- A fifth buffer: 20 cycles is the floor, so 23 → 20 is all that more buffers can give. -/
theorem optimal_20 {b : Nat} {r w : Nat → Nat} (h : Schedule ⟨16, b, 4, 1, 1⟩ r w) : 20 ≤ w 15 + 1 := by
  have := h.lower_bound 15 0 (by simp)
  simpa using this

/-! ### The closed form is legal and optimal for every machine -/

/-- Buffers beyond `p (ra + wa)` are never used. -/
def useful (m : Machine) : Nat := min m.b (m.p * (m.ra + m.wa))

def closedR (m : Machine) (i : Nat) : Nat := (m.ra + m.wa) * (i / useful m) + i % useful m / m.p
def closedW (m : Machine) (i : Nat) : Nat := closedR m i + m.ra

/-- Adding `B` tiles adds exactly one hold time. -/
theorem step_buffer (h B p i : Nat) (hB : 0 < B) :
    h * ((i + B) / B) + (i + B) % B / p = h * (i / B) + i % B / p + h := by
  rw [Nat.add_div_right _ hB, Nat.add_mod_right, Nat.mul_succ]
  omega

/-- Adding `p` tiles adds at least one cycle, provided `B ≤ p h`. -/
theorem step_port (h B p i : Nat) (hB : 0 < B) (hp : 0 < p) (hBh : B ≤ p * h) :
    h * (i / B) + i % B / p + 1 ≤ h * ((i + p) / B) + (i + p) % B / p := by
  have hx : i % B < B := Nat.mod_lt _ hB
  have hi : B * (i / B) + i % B = i := Nat.div_add_mod i B
  by_cases hc : i % B + p < B
  · have e : i + p = i % B + p + B * (i / B) := by omega
    have q : (i + p) / B = i / B := by
      rw [e, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hc, Nat.zero_add]
    have s : (i + p) % B = i % B + p := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    rw [q, s, Nat.add_div_right _ hp]
    omega
  · have q : i / B + 1 ≤ (i + p) / B := by
      rw [Nat.le_div_iff_mul_le hB, Nat.add_mul, Nat.mul_comm (i / B) B]
      omega
    have t : i % B / p < h := Nat.div_lt_of_lt_mul (by omega)
    have u : h * (i / B + 1) ≤ h * ((i + p) / B) := Nat.mul_le_mul_left h q
    rw [Nat.mul_succ] at u
    exact Nat.le_trans (by omega) (Nat.le_add_right _ _)

theorem useful_pos {m : Machine} (hb : 0 < m.b) (hp : 0 < m.p) (hh : 0 < m.ra + m.wa) : 0 < useful m :=
  Nat.lt_min.mpr ⟨hb, Nat.mul_pos hp hh⟩

theorem closed_mono (m : Machine) (i d : Nat) (hU : 0 < useful m) :
    closedR m i ≤ closedR m (i + d) := by
  by_cases hp : 0 < m.p
  · unfold closedR
    have hx : i % useful m < useful m := Nat.mod_lt _ hU
    have hUp : useful m ≤ m.p * (m.ra + m.wa) := Nat.min_le_right _ _
    by_cases hq : i / useful m = (i + d) / useful m
    · have e1 := Nat.div_add_mod i (useful m)
      have e2 := Nat.div_add_mod (i + d) (useful m)
      rw [← hq] at e2 ⊢
      exact Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _
    · have q : i / useful m + 1 ≤ (i + d) / useful m := by
        have := Nat.div_le_div_right (c := useful m) (Nat.le_add_right i d)
        omega
      have t : i % useful m / m.p < m.ra + m.wa := Nat.div_lt_of_lt_mul (by omega)
      have u := Nat.mul_le_mul_left (m.ra + m.wa) q
      rw [Nat.mul_succ] at u
      exact Nat.le_trans (by omega) (Nat.le_add_right _ _)
  · have : m.p = 0 := by omega
    simp [useful, this] at hU

/-- The closed form is a legal schedule on every machine with at least one buffer and one port. -/
theorem closed_legal (m : Machine) (hb : 0 < m.b) (hp : 0 < m.p) (hh : 0 < m.ra + m.wa) :
    Schedule m (closedR m) (closedW m) := by
  intro i _
  have hU := useful_pos hb hp hh
  have port := step_port (m.ra + m.wa) (useful m) m.p i hU hp (Nat.min_le_right _ _)
  have buf := step_buffer (m.ra + m.wa) (useful m) m.p i hU
  have mono := closed_mono m (i + useful m) (m.b - useful m) hU
  have hle : useful m ≤ m.b := Nat.min_le_left _ _
  have e : i + useful m + (m.b - useful m) = i + m.b := by omega
  rw [e] at mono
  refine ⟨Nat.le_refl _, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp only [closedW, closedR] at * <;> omega

/-- ... and every legal schedule starts every read no earlier. So its makespan is the least possible for every n. -/
theorem closed_optimal (m : Machine) {r w : Nat → Nat} (h : Schedule m r w)
    (hmono : ∀ i j, i ≤ j → j < m.n → r i ≤ r j) (i : Nat) (hi : i < m.n) : closedR m i ≤ r i := by
  unfold closedR
  by_cases hc : m.b ≤ m.p * (m.ra + m.wa)
  · have hu : useful m = m.b := Nat.min_eq_left hc
    rw [hu]
    have e := Nat.div_add_mod i m.b
    have f := Nat.div_mul_le_self (i % m.b) m.p
    rw [Nat.mul_comm] at e
    have c := h.chain (i % m.b / m.p) (i / m.b) (by omega)
    have g := hmono (i % m.b / m.p * m.p + i / m.b * m.b) i (by omega) hi
    rw [Nat.mul_comm (i / m.b)] at c
    omega
  · have hu : useful m = m.p * (m.ra + m.wa) := Nat.min_eq_right (by omega)
    rw [hu, Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
    have f := Nat.div_mul_le_self i m.p
    have c := h.chain (i / m.p) 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at c
    exact Nat.le_trans c (hmono _ i f hi)

/-- Makespan form: no legal schedule with reads in tile order finishes its last tile before the closed form does. -/
theorem closed_makespan (m : Machine) (hn : 0 < m.n) {r w : Nat → Nat} (h : Schedule m r w)
    (hmono : ∀ i j, i ≤ j → j < m.n → r i ≤ r j) : closedW m (m.n - 1) + m.wa ≤ w (m.n - 1) + m.wa := by
  have a := closed_optimal m h hmono (m.n - 1) (by omega)
  have b := (h (m.n - 1) (by omega)).1
  unfold closedW
  omega

/-! ### Release tables: zero-stall prefetch -/

/-- `need i` is the cycle the consumer takes tile `i`; `issue i` is when its read is issued. -/
structure Release where
  n : Nat
  b : Nat
  lat : Nat
  p : Nat
  need : Array Nat
  issue : Array Nat

def Release.d (t : Release) (i : Nat) : Nat := t.need.getD i 0
def Release.s (t : Release) (i : Nat) : Nat := t.issue.getD i 0

def Release.Ok (t : Release) (i : Nat) : Prop :=
  t.s i + t.lat ≤ t.d i ∧
  (i + t.b < t.n → t.d i + 1 ≤ t.s (i + t.b)) ∧
  (i + t.p < t.n → t.s i + 1 ≤ t.s (i + t.p))

instance (t : Release) (i : Nat) : Decidable (t.Ok i) := by unfold Release.Ok; infer_instance

def Release.check (t : Release) : Bool :=
  t.need.size == t.n && t.issue.size == t.n && (List.range t.n).all fun i => decide (t.Ok i)

theorem Release.sound {t : Release} (h : t.check = true) {i : Nat} (hi : i < t.n) : t.Ok i := by
  simp only [Release.check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.2 i hi

/-- The margin is NECESSARY: an accepted table has `need (i+b) ≥ need i + lat + 1`. The converse fails, see `burst`. -/
theorem Release.margin {t : Release} (h : t.check = true) {i : Nat} (hi : i + t.b < t.n) :
    t.d i + t.lat + 1 ≤ t.d (i + t.b) := by
  have a := (Release.sound h (i := i) (by omega)).2.1 hi
  have b := (Release.sound h hi).1
  omega

/-- Start-up obstruction: tile `k p` cannot be needed before `lat + k`. No number of buffers changes this. -/
theorem Release.startup {t : Release} (h : t.check = true) (k : Nat) (hk : k * t.p < t.n) :
    t.lat + k ≤ t.d (k * t.p) := by
  have key : ∀ k, k * t.p < t.n → k ≤ t.s (k * t.p) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      rw [Nat.succ_mul] at hk ⊢
      have a := ih (by omega)
      have s := (Release.sound h (i := k * t.p) (by omega)).2.2 hk
      omega
  have a := key k hk
  have b := (Release.sound h hk).1
  omega

/-- Four tiles needed at cycle 10 and four at 12, latency 1, one port: seven buffers work. -/
def burst : Release where
  n := 8
  b := 7
  lat := 1
  p := 1
  need := #[10,10,10,10,12,12,12,12]
  issue := #[0,1,2,3,4,5,6,11]

theorem burst_ok : burst.check = true := by decide

/-- With four buffers the margin test passes, yet no table exists. -/
theorem burst_four_impossible (t : Release) (h : t.check = true) (hn : t.n = 8) (hb : t.b = 4) (hl : t.lat = 1) (hp : t.p = 1)
    (hd : t.need = burst.need) : False := by
  have a := (Release.sound h (i := 0) (by omega)).2.1 (by omega)
  have b := (Release.sound h (i := 4) (by omega)).2.2 (by omega)
  have c := (Release.sound h (i := 5) (by omega)).1
  rw [hb] at a
  rw [hp] at b
  rw [hl] at c
  have d0 : t.d 0 = 10 := by simp [Release.d, hd, burst]
  have d5 : t.d 5 = 12 := by simp [Release.d, hd, burst]
  simp only [Nat.zero_add] at a
  have e : 4 + 1 = 5 := rfl
  rw [e] at b
  omega

#print axioms optimal_23
#print axioms closed_legal
#print axioms closed_makespan
#print axioms burst_four_impossible
