/-
Exact arithmetic core of "Fermat's exact polygonal multiplicity problem"
(hexagon:2612.04215v1).  Lean 4 core only: no Mathlib, no `sorry`,
no custom axioms, no `native_decide`.
Minimality of L(28) is NOT formalized here (it is an exhaustive sieve result).
-/
namespace HexagonFermat

/-- `T_r = r(r-1)/2`. -/
def T (r : Nat) : Nat := r * (r - 1) / 2
/-- `P_s(r) = r + (s-2) T_r`. -/
def P (s r : Nat) : Nat := r + (s - 2) * T r
/-- index `r ≥ 2` occurs for `N`: some side count `s ≥ 3` has `P_s(r) = N`. -/
def Occurs (N r : Nat) : Prop := 2 ≤ r ∧ ∃ s, 3 ≤ s ∧ P s r = N
/-- `A(N) = k`: the occurring indices are listed, without repetition, by a list of length `k`. -/
def HasMult (N k : Nat) : Prop :=
  ∃ l : List Nat, l.Nodup ∧ l.length = k ∧ ∀ r, r ∈ l ↔ Occurs N r
/-- positive divisors of `n` -/
def divisors (n : Nat) : List Nat := (List.range (n + 1)).filter (fun d => decide (1 ≤ d ∧ d ∣ n))
def tau (n : Nat) : Nat := (divisors n).length

theorem two_T (a : Nat) : 2 * T (a + 2) = (a + 2) * (a + 1) := by
  have h : 2 ∣ (a + 2) * (a + 1) := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · exact Nat.dvd_trans (by omega) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (by omega : 2 ∣ a + 1) (Nat.dvd_mul_left _ _)
  exact Nat.mul_div_cancel' h

/-- The multiplicity is well defined. -/
theorem HasMult.unique {N j k : Nat} (h : HasMult N j) (h' : HasMult N k) : j = k := by
  obtain ⟨l, nl, rfl, hl⟩ := h
  obtain ⟨l', nl', rfl, hl'⟩ := h'
  exact ((List.perm_ext_iff_of_nodup nl nl').2 (fun r => (hl r).trans (hl' r).symm)).length_eq

/-- Side counts are unique for each index, so counting indices counts representations. -/
theorem side_unique {s s' r : Nat} (hr : 2 ≤ r) (hs : 3 ≤ s) (hs' : 3 ≤ s')
    (h : P s r = P s' r) : s = s' := by
  obtain ⟨a, rfl⟩ : ∃ a, r = a + 2 := ⟨r - 2, by omega⟩
  have hT := two_T a
  have hpos : 0 < T (a + 2) := by
    have : 0 < (a + 2) * (a + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have h2 : (s - 2) * T (a + 2) = (s' - 2) * T (a + 2) := by unfold P at h; omega
  have := Nat.eq_of_mul_eq_mul_right hpos h2
  omega

/-- Lemma 2.1 (divisor form). -/
theorem occurs_iff (N r : Nat) :
    Occurs N r ↔ 2 ≤ r ∧ r * (r + 1) ≤ 2 * N ∧ r ∣ 2 * N ∧ (r - 1) ∣ 2 * (N - 1) := by
  constructor
  · rintro ⟨hr, s, hs, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, r = a + 2 := ⟨r - 2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, s = j + 3 := ⟨s - 3, by omega⟩
    have hT := two_T a
    have e : P (j + 3) (a + 2) = (a + 2) + (j + 1) * T (a + 2) := rfl
    have e2 : 2 * P (j + 3) (a + 2) = (a + 2) * (2 + (j + 1) * (a + 1)) := by rw [e]; grind
    have e3 : 2 * (P (j + 3) (a + 2) - 1) = (a + 1) * (2 + (j + 1) * (a + 2)) := by
      have : 2 * P (j + 3) (a + 2) = (a + 1) * (2 + (j + 1) * (a + 2)) + 2 := by rw [e]; grind
      omega
    refine ⟨hr, ?_, ⟨_, e2⟩, ⟨_, e3⟩⟩
    rw [e2]
    apply Nat.mul_le_mul_left
    have : 1 * (a + 1) ≤ (j + 1) * (a + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rintro ⟨hr, hle, h1, h2⟩
    obtain ⟨a, rfl⟩ : ∃ a, r = a + 2 := ⟨r - 2, by omega⟩
    have hT := two_T a
    have x1 : (a + 2) * (a + 2 + 1) = (a + 2) * (a + 1) + 2 * (a + 2) := by grind
    have d1 : (a + 2) ∣ 2 * N - 2 * (a + 2) := Nat.dvd_sub h1 (Nat.dvd_mul_left _ _)
    have d2 : (a + 1) ∣ 2 * N - 2 * (a + 2) := by
      have : 2 * N - 2 * (a + 2) = 2 * (N - 1) - 2 * (a + 1) := by omega
      rw [this]; exact Nat.dvd_sub h2 (Nat.dvd_mul_left _ _)
    have cop : Nat.Coprime (a + 2) (a + 1) := by
      have : Nat.gcd (a + 1 + 1) (a + 1) = 1 := by simp
      exact this
    obtain ⟨c, hc⟩ := cop.mul_dvd_of_dvd_of_dvd d1 d2
    have hpos : 0 < (a + 2) * (a + 1) := Nat.mul_pos (by omega) (by omega)
    have hc0 : c ≠ 0 := by rintro rfl; simp only [Nat.mul_zero] at hc; omega
    refine ⟨hr, c + 2, by omega, ?_⟩
    show (a + 2) + c * T (a + 2) = N
    rw [← hT, Nat.mul_assoc, Nat.mul_comm (T (a + 2)) c] at hc
    omega

/-! ### Divisibility cores -/

theorem cop2 {x : Nat} (h : x % 2 = 1) : Nat.Coprime x 2 := by
  show Nat.gcd x 2 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec, h]; rfl

theorem two_pow_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  rcases Nat.lt_trichotomy a b with l | l | l
  · have := Nat.pow_lt_pow_right (a := 2) (by omega) l; omega
  · exact l
  · have := Nat.pow_lt_pow_right (a := 2) (by omega) l; omega

theorem dvd_two_pow {n k : Nat} (h : k ∣ 2 ^ n) : ∃ d, k = 2 ^ d := by
  induction n generalizing k with
  | zero => exact ⟨0, by simpa using h⟩
  | succ n ih =>
    rw [Nat.pow_succ, Nat.dvd_mul] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := h
    obtain ⟨d, rfl⟩ := ih hx
    have := Nat.le_of_dvd (by omega) hy
    have : y = 1 ∨ y = 2 := by
      rcases y with _ | _ | _ | y <;> simp_all
    rcases this with rfl | rfl
    · exact ⟨d, by simp⟩
    · exact ⟨d + 1, by rw [Nat.pow_succ]⟩

/-- `2^d - 1 ∣ 2^m - 1 ↔ d ∣ m`. -/
theorem mersenne_dvd {d : Nat} (hd : 1 ≤ d) (m : Nat) : 2 ^ d - 1 ∣ 2 ^ m - 1 ↔ d ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < d
    · have h1 := Nat.pow_lt_pow_right (a := 2) (by omega) h
      have h0 := Nat.two_pow_pos m
      constructor
      · intro hh
        have z := Nat.eq_zero_of_dvd_of_lt hh (by omega)
        rcases m with _ | m
        · exact Nat.dvd_zero d
        · have := Nat.two_pow_pos m
          rw [Nat.pow_succ] at z; omega
      · intro hh
        have := Nat.eq_zero_of_dvd_of_lt hh h
        subst this; simp
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + d := ⟨m - d, by omega⟩
      have h0 := Nat.two_pow_pos t
      have h1 := Nat.two_pow_pos d
      have e : 2 ^ (t + d) - 1 = 2 ^ t * (2 ^ d - 1) + (2 ^ t - 1) := by
        rw [Nat.pow_add, Nat.mul_sub]
        have : 2 ^ t * 1 ≤ 2 ^ t * 2 ^ d := Nat.mul_le_mul_left _ h1
        omega
      rw [e, Nat.dvd_add_right (Nat.dvd_mul_left _ _), ih t (by omega)]
      exact (Nat.dvd_add_left (Nat.dvd_refl d)).symm

/-- The paper's exact criterion in the proof of Theorem 1.1. -/
theorem paper_core {d m : Nat} (hd : 1 ≤ d) (hdm : d ≤ m) :
    2 ^ d - 1 ∣ 2 ^ (m - d) - 1 ↔ d ∣ m := by
  rw [mersenne_dvd hd]
  obtain ⟨t, rfl⟩ : ∃ t, m = t + d := ⟨m - d, by omega⟩
  rw [Nat.add_sub_cancel]
  exact (Nat.dvd_add_left (Nat.dvd_refl d)).symm

/-- `2^d + 1 ∣ 2^m + 1` exactly when `m` is an odd multiple of `d`. -/
theorem plus_dvd {d : Nat} (hd : 1 ≤ d) (m : Nat) :
    2 ^ d + 1 ∣ 2 ^ m + 1 ↔ ∃ q, m = d * (2 * q + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < d
    · have h1 := Nat.pow_lt_pow_right (a := 2) (by omega) h
      constructor
      · intro hh; have := Nat.le_of_dvd (Nat.succ_pos _) hh; omega
      · rintro ⟨q, rfl⟩
        have : d * 1 ≤ d * (2 * q + 1) := Nat.mul_le_mul_left _ (by omega)
        omega
    · by_cases h2 : m < 2 * d
      · obtain ⟨t, rfl⟩ : ∃ t, m = t + d := ⟨m - d, by omega⟩
        have ht := Nat.pow_lt_pow_right (a := 2) (by omega) (by omega : t < d)
        have h0 := Nat.two_pow_pos t
        have e : 2 ^ t * (2 ^ d + 1) = (2 ^ (t + d) + 1) + (2 ^ t - 1) := by
          rw [Nat.pow_add, Nat.mul_add]; omega
        constructor
        · intro hh
          have h3 : 2 ^ d + 1 ∣ 2 ^ t - 1 :=
            (Nat.dvd_add_right hh).1 (e ▸ Nat.dvd_mul_left _ _)
          have z := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
          rcases t with _ | t
          · exact ⟨0, by simp⟩
          · have := Nat.two_pow_pos t
            rw [Nat.pow_succ] at z; omega
        · rintro ⟨q, hq⟩
          rcases q with _ | q
          · have : t = 0 := by simpa using hq
            subst this; simp
          · have : d * 2 ≤ d * (2 * (q + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
            omega
      · obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 * d := ⟨m - 2 * d, by omega⟩
        have h1 := Nat.two_pow_pos d
        have e : 2 ^ (t + 2 * d) + 1 = (2 ^ t * (2 ^ d - 1)) * (2 ^ d + 1) + (2 ^ t + 1) := by
          rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]
          obtain ⟨x, hx⟩ : ∃ x, 2 ^ d = x + 1 := ⟨2 ^ d - 1, by omega⟩
          rw [hx, Nat.add_sub_cancel]; grind
        rw [e, Nat.dvd_add_right (Nat.dvd_mul_left _ _), ih t (by omega)]
        constructor
        · rintro ⟨q, rfl⟩; exact ⟨q + 1, by grind⟩
        · rintro ⟨q, hq⟩
          rcases q with _ | q
          · simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hq; omega
          · exact ⟨q, by grind⟩

/-! ### Theorem 1.1 -/

/-- Occurring indices of `2^m` are exactly `2^d`, `d` a positive proper divisor of `m`. -/
theorem occurs_two_pow (m r : Nat) :
    Occurs (2 ^ m) r ↔ ∃ d, 1 ≤ d ∧ d < m ∧ d ∣ m ∧ r = 2 ^ d := by
  rw [occurs_iff]
  constructor
  · rintro ⟨hr, hle, h1, h2⟩
    obtain ⟨d, rfl⟩ := dvd_two_pow (n := m + 1) (by rw [Nat.pow_succ, Nat.mul_comm]; exact h1)
    have hd : 1 ≤ d := by rcases d with _ | d; simp at hr; omega
    have hodd : Nat.Coprime (2 ^ d - 1) 2 := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have := Nat.two_pow_pos e
      apply cop2; rw [Nat.pow_succ]; omega
    have hdm := (mersenne_dvd hd m).1 (hodd.dvd_of_dvd_mul_left h2)
    refine ⟨d, hd, ?_, hdm, rfl⟩
    apply Nat.lt_of_not_le
    intro hmd
    have hp := Nat.pow_le_pow_right (n := 2) (by omega) hmd
    have : 2 ^ d * 3 ≤ 2 ^ d * (2 ^ d + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  · rintro ⟨d, hd, hlt, hdm, rfl⟩
    have h2 : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hd
    refine ⟨h2, ?_, ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := hdm
      have hc : 2 ≤ c := by
        rcases c with _ | _ | c
        · simp at hlt
        · simp at hlt
        · omega
      have a1 : 2 ^ d * 2 ^ d ≤ 2 ^ (d * c) := by
        rw [← Nat.pow_add]
        apply Nat.pow_le_pow_right (by omega)
        have := Nat.mul_le_mul_left d hc; omega
      have a2 := Nat.pow_le_pow_right (n := 2) (by omega) (Nat.le_of_lt hlt)
      rw [Nat.mul_add]; omega
    · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt hlt)) (Nat.dvd_mul_left _ _)
    · exact Nat.dvd_trans ((mersenne_dvd hd m).2 hdm) (Nat.dvd_mul_left _ _)

theorem nodup_map_on {f : Nat → Nat} : ∀ {l : List Nat},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: l, h, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on (fun x hx y hy => h x (by simp [hx]) y (by simp [hy])) hn.2⟩
    intro hm
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
    have := h y (by simp [hy]) a (by simp) e
    subst this; exact hn.1 hy

theorem nodup_filter_range (p : Nat → Bool) (n : Nat) : ((List.range n).filter p).Nodup :=
  List.Pairwise.filter p List.nodup_range

/-- **Theorem 1.1**: `A(2^m) = τ(m) - 1` (here for every `m ≥ 1`; the paper takes `m ≥ 2`). -/
theorem theorem_1_1 {m : Nat} (hm : 1 ≤ m) : HasMult (2 ^ m) (tau m - 1) := by
  refine ⟨((List.range m).filter (fun d => decide (1 ≤ d ∧ d ∣ m))).map (2 ^ ·), ?_, ?_, ?_⟩
  · exact nodup_map_on (fun x _ y _ h => two_pow_inj h)
      (nodup_filter_range _ _)
  · unfold tau divisors
    rw [List.range_succ, List.filter_append]
    simp [hm]
  · intro r
    rw [occurs_two_pow]
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨d, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨d, h2, h1, h3, rfl⟩
    · rintro ⟨d, h1, h2, h3, rfl⟩; exact ⟨d, ⟨h2, h1, h3⟩, rfl⟩

/-! ### Theorem 2.3 -/

theorem occurs_two_pow_add_one {m : Nat} (hm : 1 ≤ m) (r : Nat) :
    Occurs (2 ^ m + 1) r ↔
      r = 2 ∨ ∃ d q, 1 ≤ d ∧ 1 ≤ q ∧ m = d * (2 * q + 1) ∧ r = 2 ^ d + 1 := by
  rw [occurs_iff, Nat.add_sub_cancel]
  constructor
  · rintro ⟨hr, hle, h1, h2⟩
    obtain ⟨d, hd⟩ := dvd_two_pow (n := m + 1) (by rw [Nat.pow_succ, Nat.mul_comm]; exact h2)
    obtain rfl : r = 2 ^ d + 1 := by omega
    by_cases h0 : d = 0
    · subst h0; left; rfl
    right
    have hodd : Nat.Coprime (2 ^ d + 1) 2 := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      apply cop2; rw [Nat.pow_succ]; omega
    obtain ⟨q, hq⟩ := (plus_dvd (by omega) m).1 (hodd.dvd_of_dvd_mul_left h1)
    refine ⟨d, q, by omega, ?_, hq, rfl⟩
    rcases q with _ | q
    · simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hq
      subst hq
      have := Nat.two_pow_pos m
      have : (2 ^ m + 1) * 3 ≤ (2 ^ m + 1) * (2 ^ m + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    · omega
  · have hm2 : 2 ≤ 2 ^ m := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hm
    rintro (rfl | ⟨d, q, hd, hq, hmq, rfl⟩)
    · exact ⟨by omega, by omega, Nat.dvd_mul_right _ _, Nat.one_dvd _⟩
    · have h2 : 2 ≤ 2 ^ d := by simpa using Nat.pow_le_pow_right (n := 2) (by omega) hd
      have h3 : d * 3 ≤ m := by rw [hmq]; exact Nat.mul_le_mul_left _ (by omega)
      refine ⟨by omega, ?_, ?_, ?_⟩
      · have a1 : 2 ^ d * 2 ^ d * 2 ^ d ≤ 2 ^ m := by
          rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        have a2 : 2 ^ d * 2 ^ d * 2 ≤ 2 ^ d * 2 ^ d * 2 ^ d := Nat.mul_le_mul_left _ h2
        have a3 : 2 ^ d * 2 ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_left _ h2
        have a4 : (2 ^ d + 1) * (2 ^ d + 1 + 1) = 2 ^ d * 2 ^ d + 3 * 2 ^ d + 2 := by grind
        omega
      · exact Nat.dvd_trans ((plus_dvd hd m).2 ⟨q, hmq⟩) (Nat.dvd_mul_left _ _)
      · rw [Nat.add_sub_cancel]
        exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : d ≤ m)) (Nat.dvd_mul_left _ _)

/-- **Theorem 2.3**: if `m = 2^a u` with `u` odd then `A(2^m + 1) = τ(u)`. -/
theorem theorem_2_3 (a u : Nat) (hu : u % 2 = 1) : HasMult (2 ^ (2 ^ a * u) + 1) (tau u) := by
  have ha := Nat.two_pow_pos a
  have hm : 1 ≤ 2 ^ a * u := Nat.mul_pos ha (by omega)
  -- cofactor q ↦ index
  let f : Nat → Nat := fun q => if q = 1 then 2 else 2 ^ (2 ^ a * (u / q)) + 1
  have key : ∀ q, 1 ≤ q → q ∣ u → 1 ≤ u / q ∧ u = q * (u / q) := fun q h1 h2 =>
    ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h2) h1, (Nat.mul_div_cancel' h2).symm⟩
  refine ⟨(divisors u).map f, ?_, by simp [tau], ?_⟩
  · apply nodup_map_on _ (nodup_filter_range _ _)
    intro x hx y hy hxy
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    obtain ⟨kx, ex⟩ := key x hx.2.1 hx.2.2
    obtain ⟨ky, ey⟩ := key y hy.2.1 hy.2.2
    have big : ∀ z, 1 ≤ z → 2 ≤ 2 ^ (2 ^ a * z) := fun z hz => by
      simpa using Nat.pow_le_pow_right (n := 2) (by omega) (Nat.mul_pos ha hz)
    have bx := big _ kx
    have bY := big _ ky
    simp only [f] at hxy
    split at hxy <;> split at hxy
    · omega
    · omega
    · omega
    · have e1 := two_pow_inj (Nat.succ.inj hxy)
      have e2 := Nat.eq_of_mul_eq_mul_left ha e1
      rw [← e2] at ey
      exact Nat.eq_of_mul_eq_mul_right kx (ex.symm.trans ey)
  · intro r
    rw [occurs_two_pow_add_one hm]
    simp only [divisors, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨q, ⟨_, h1, h2⟩, rfl⟩
      by_cases hq : q = 1
      · left; simp [f, hq]
      · right
        obtain ⟨k1, k2⟩ := key q h1 h2
        have qodd : q % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one q with h | h
          · have := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) h2; omega
          · exact h
        refine ⟨2 ^ a * (u / q), q / 2, Nat.mul_pos ha k1, by omega, ?_, by simp [f, hq]⟩
        have : 2 * (q / 2) + 1 = q := by omega
        rw [this, Nat.mul_assoc, Nat.mul_comm (u / q) q, ← k2]
    · rintro (rfl | ⟨d, q, hd, hq, hmq, rfl⟩)
      · exact ⟨1, ⟨by omega, by omega, Nat.one_dvd _⟩, by simp [f]⟩
      · have hc : Nat.Coprime (2 * q + 1) (2 ^ a) := by
          apply Nat.Coprime.pow_right
          apply cop2; omega
        have hdv : 2 * q + 1 ∣ u := hc.dvd_of_dvd_mul_left (hmq ▸ Nat.dvd_mul_left _ _)
        have hle := Nat.le_of_dvd (by omega) hdv
        refine ⟨2 * q + 1, ⟨by omega, by omega, hdv⟩, ?_⟩
        have hne : ¬ (2 * q + 1 = 1) := by omega
        simp only [f, hne, ite_false]
        obtain ⟨_, k2⟩ := key (2 * q + 1) (by omega) hdv
        have : d = 2 ^ a * (u / (2 * q + 1)) := by
          apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * q + 1)
          rw [← hmq, Nat.mul_assoc, Nat.mul_comm (u / (2 * q + 1)), ← k2]
        rw [← this]

/-! ### Theorem 3.1 certificate, `k = 3`, `M = 21`, `D = 168` -/

/-- The congruences (3.2) have one solution class modulo 168: no hidden gcd clash. -/
theorem crt_class (N : Nat) : (N % 8 = 4 ∧ N % 21 = 1) ↔ N % 168 = 148 := by omega

theorem crt_occurs {N : Nat} (h : N % 168 = 148) : Occurs N 2 ∧ Occurs N 4 ∧ Occurs N 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [occurs_iff] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The bound's final arithmetic: `1/(D·4D) - 2/(16D²) = 1/(8D²)` at `D = 168`, cleared. -/
theorem density_arith : 8 * 168 ^ 2 = 225792 ∧ 16 * 168 ^ 2 = (4 * 168) ^ 2 ∧
    16 * 168 ^ 2 = 2 * 225792 ∧ 168 * (4 * 168) * 2 = 225792 := by decide

/-! ### The witness `H = 14189300403201` -/

def H : Nat := 14189300403201
def witnesses : List Nat :=
  [2, 3, 6, 9, 11, 14, 18, 21, 27, 33, 53, 66, 69, 86, 129, 161, 171, 198, 209,
   378, 513, 726, 801, 1089, 1161, 10241, 45657, 140481]

def mulAll (l l' : List Nat) : List Nat := l.flatMap fun a => l'.map (a * ·)

theorem mem_mulAll {a b : Nat} {l l' : List Nat} (h : ∀ k, k ∣ a → k ∈ l)
    (h' : ∀ k, k ∣ b → k ∈ l') : ∀ k, k ∣ a * b → k ∈ mulAll l l' := by
  intro k hk
  obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.1 hk
  exact List.mem_flatMap.2 ⟨x, h x hx, List.mem_map.2 ⟨y, h' y hy, rfl⟩⟩

theorem small_divs {a : Nat} {l : List Nat} (ha : 0 < a)
    (h : ∀ k, k < a + 1 → k ∣ a → k ∈ l) : ∀ k, k ∣ a → k ∈ l :=
  fun k hk => h k (Nat.lt_succ_of_le (Nat.le_of_dvd ha hk)) hk

def divs2H : List Nat :=
  mulAll [1, 2, 3, 6, 9, 18, 27, 54] (mulAll [1, 7, 49] (mulAll [1, 11, 121] (mulAll [1, 19]
    (mulAll [1, 23] (mulAll [1, 43] (mulAll [1, 53] [1, 89]))))))

theorem dvd_2H : ∀ k, k ∣ 2 * H → k ∈ divs2H := by
  have e : 2 * H = 54 * (49 * (121 * (19 * (23 * (43 * (53 * 89)))))) := by decide
  rw [e]
  refine mem_mulAll (small_divs (by omega) (by decide +kernel)) ?_
  refine mem_mulAll (small_divs (by omega) (by decide +kernel)) ?_
  refine mem_mulAll (small_divs (by omega) (by decide +kernel)) ?_
  refine mem_mulAll (small_divs (by omega) (by decide +kernel)) ?_
  refine mem_mulAll (small_divs (by omega) (by decide +kernel)) ?_
  refine mem_mulAll (small_divs (by omega) (by decide +kernel)) ?_
  exact mem_mulAll (small_divs (by omega) (by decide +kernel)) (small_divs (by omega) (by decide +kernel))

theorem occurs_H (r : Nat) : r ∈ witnesses ↔ Occurs H r := by
  rw [occurs_iff]
  constructor
  · revert r; decide +kernel
  · intro h
    have key : ∀ r ∈ divs2H, (2 ≤ r ∧ r * (r + 1) ≤ 2 * H ∧ r ∣ 2 * H ∧ (r - 1) ∣ 2 * (H - 1)) →
        r ∈ witnesses := by decide +kernel
    exact key r (dvd_2H r h.2.2.1) h

/-- `A(14189300403201) = 28` exactly. -/
theorem mult_H : HasMult H 28 := ⟨witnesses, by decide +kernel, by decide, occurs_H⟩

end HexagonFermat

#print axioms HexagonFermat.theorem_1_1
#print axioms HexagonFermat.theorem_2_3
#print axioms HexagonFermat.paper_core
#print axioms HexagonFermat.crt_class
#print axioms HexagonFermat.crt_occurs
#print axioms HexagonFermat.mult_H
#print axioms HexagonFermat.HasMult.unique
#print axioms HexagonFermat.side_unique
