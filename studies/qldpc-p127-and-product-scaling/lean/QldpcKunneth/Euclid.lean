import QldpcKunneth.Poly
import QldpcKunneth.Linear

/-!
# Division, greatest common divisors and ideals

Euclidean division, Bezout's identity and the dimension of the space of multiples of a polynomial
below a size bound.
-/

namespace QldpcKunneth

namespace Poly

/-! ## Division with remainder -/

/-- Quotient and remainder. Division by zero returns quotient zero. -/
def divMod (q : Poly) : Poly → Poly × Poly
  | zero => (0, 0)
  | pos p => go p
where
  /-- One step of long division, given the quotient and remainder of the higher terms. -/
  step (b : Bool) (r : Poly × Poly) : Poly × Poly :=
    let s := cons b r.2
    if size s < size q then (cons false r.1, s)
    else if q = 0 then (0, s) else (cons true r.1, s + q)
  /-- Long division of a nonzero polynomial. -/
  go : Pos → Poly × Poly
  | Pos.one => step true (0, 0)
  | Pos.b0 p => step false (go p)
  | Pos.b1 p => step true (go p)

/-- The quotient. -/
def quo (p q : Poly) : Poly := (divMod q p).1

/-- The remainder. -/
def rem (p q : Poly) : Poly := (divMod q p).2

theorem divMod_step {q : Poly} (hq : q ≠ 0) (b : Bool) {p : Poly} {r : Poly × Poly}
    (h : p = r.1 * q + r.2) (hs : size r.2 < size q) :
    cons b p = (divMod.step q b r).1 * q + (divMod.step q b r).2 ∧
      size (divMod.step q b r).2 < size q := by
  have e0 : cons b p = cons false (r.1 * q) + cons b r.2 := by
    rw [cons_add, ← h]
    cases b <;> rfl
  by_cases hlt : size (cons b r.2) < size q
  · have e : divMod.step q b r = (cons false r.1, cons b r.2) := by
      simp only [divMod.step, hlt, ↓reduceIte]
    rw [e]
    exact ⟨by rw [e0, shift_mul], hlt⟩
  · have e : divMod.step q b r = (cons true r.1, cons b r.2 + q) := by
      simp only [divMod.step, eq_false hlt, eq_false hq, ↓reduceIte]
    rw [e]
    refine ⟨?_, ?_⟩
    · show _ = cons true r.1 * q + (cons b r.2 + q)
      rw [e0, cons_mul]
      show _ = q + _ + _
      xor_ring
    · have hle : size (cons b r.2) = size q := Nat.le_antisymm
        (Nat.le_trans (size_cons_le b r.2) hs) (Nat.le_of_not_lt hlt)
      cases hn : size q with
      | zero => exact absurd (size_eq_zero hn) hq
      | succ n => exact Nat.lt_succ_of_le (size_add_lt (hle.trans hn) hn)

/-- Euclidean division. -/
theorem quo_rem (p : Poly) {q : Poly} (hq : q ≠ 0) :
    p = quo p q * q + rem p q ∧ size (rem p q) < size q :=
  match p with
  | zero => ⟨rfl, size_pos hq⟩
  | pos p => go p
where
  /-- The nonzero case. -/
  go : ∀ p : Pos, pos p = quo (pos p) q * q + rem (pos p) q ∧ size (rem (pos p) q) < size q
  | Pos.one => divMod_step hq true (p := 0) (r := (0, 0)) rfl (size_pos hq)
  | Pos.b0 p => divMod_step hq false (go p).1 (go p).2
  | Pos.b1 p => divMod_step hq true (go p).1 (go p).2

/-! ## Divisibility -/

instance : Dvd Poly := ⟨fun a b => ∃ c, b = a * c⟩

theorem dvd_refl (a : Poly) : a ∣ a := ⟨1, (mul_one a).symm⟩
theorem dvd_zero (a : Poly) : a ∣ 0 := ⟨0, (mul_zero a).symm⟩
theorem dvd_trans {a b c : Poly} (h : a ∣ b) (g : b ∣ c) : a ∣ c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := g
  exact ⟨x * y, mul_assoc _ _ _⟩
theorem dvd_add {a b c : Poly} (h : a ∣ b) (g : a ∣ c) : a ∣ b + c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := g
  exact ⟨x + y, (mul_add _ _ _).symm⟩
theorem dvd_mul_left {a b : Poly} (c : Poly) (h : a ∣ b) : a ∣ c * b := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨c * x, mul_left_comm _ _ _⟩
theorem dvd_mul_right {a b : Poly} (c : Poly) (h : a ∣ b) : a ∣ b * c := by
  rw [mul_comm]; exact dvd_mul_left c h

theorem ne_zero_of_dvd {a b : Poly} (hb : b ≠ 0) (h : a ∣ b) : a ≠ 0 := fun ha => by
  obtain ⟨c, rfl⟩ := h
  exact hb (by rw [ha]; exact zero_mul c)

theorem deg_le_of_dvd {a b : Poly} (hb : b ≠ 0) (h : a ∣ b) : deg a ≤ deg b := by
  have ha := ne_zero_of_dvd hb h
  obtain ⟨c, rfl⟩ := h
  have hc : c ≠ 0 := fun hc => hb (by rw [hc, mul_zero])
  rw [deg_mul ha hc]; exact Nat.le_add_right _ _

theorem eq_zero_of_dvd_of_size_lt {a b : Poly} (h : a ∣ b) (hs : size b < size a) : b = 0 := by
  by_cases hb : b = 0
  · exact hb
  · have h1 := deg_le_of_dvd hb h
    rw [size_eq_deg_add_one hb, size_eq_deg_add_one (ne_zero_of_dvd hb h)] at hs
    exact absurd (Nat.lt_of_succ_lt_succ hs) (Nat.not_lt_of_le h1)

theorem dvd_antisymm {a b : Poly} (h : a ∣ b) (g : b ∣ a) : a = b := by
  by_cases hb : b = 0
  · obtain ⟨c, rfl⟩ := g
    rw [hb]; exact zero_mul c
  · obtain ⟨c, hc⟩ := h
    have ha : a ≠ 0 := fun ha => hb (by rw [hc, ha]; exact zero_mul c)
    have hc0 : c ≠ 0 := fun h0 => hb (by rw [hc, h0, mul_zero])
    have hd := deg_le_of_dvd ha g
    rw [hc, deg_mul ha hc0] at hd
    have hd0 : deg c = 0 := Nat.le_antisymm
      (Nat.le_of_add_le_add_left (a := deg a) hd) (Nat.zero_le _)
    have : c = 1 := match c, hc0, hd0 with
      | zero, h, _ => absurd rfl h
      | pos Pos.one, _, _ => rfl
      | pos (Pos.b0 p), _, h => by
        have := size_pos (p := pos p) fun e => nomatch e
        exact absurd h (Nat.ne_of_gt this)
      | pos (Pos.b1 p), _, h => by
        have := size_pos (p := pos p) fun e => nomatch e
        exact absurd h (Nat.ne_of_gt this)
    rw [hc, this, mul_one]

theorem rem_eq_zero_iff {p q : Poly} (hq : q ≠ 0) : rem p q = 0 ↔ q ∣ p := by
  obtain ⟨h, hs⟩ := quo_rem p hq
  constructor
  · intro h0
    rw [h0, add_zero] at h
    exact ⟨quo p q, h.trans (mul_comm _ _)⟩
  · intro hd
    refine eq_zero_of_dvd_of_size_lt ?_ hs
    have h2 := dvd_add hd (dvd_mul_left (quo p q) (dvd_refl q))
    have e : p + quo p q * q = rem p q := by
      have := congrArg (· + quo p q * q) h
      refine this.trans ?_
      show quo p q * q + rem p q + quo p q * q = _
      rw [add_comm (quo p q * q), add_self_right]
    rwa [e] at h2

/-- The remainder is the only representative of its class of small size. -/
theorem rem_unique {p q r : Poly} (hq : q ≠ 0) (hd : q ∣ p + r) (hr : size r < size q) :
    rem p q = r := by
  obtain ⟨h, hs⟩ := quo_rem p hq
  cases hn : size q with
  | zero => exact absurd (size_eq_zero hn) hq
  | succ n =>
    refine eq_of_add_eq_zero (eq_zero_of_dvd_of_size_lt (a := q) ?_ ?_)
    · have h2 := dvd_add hd (dvd_mul_left (quo p q) (dvd_refl q))
      have e : p + r + quo p q * q = rem p q + r := by
        have h3 : p + quo p q * q = rem p q := by
          refine (congrArg (· + quo p q * q) h).trans ?_
          show quo p q * q + rem p q + quo p q * q = _
          rw [add_comm (quo p q * q), add_self_right]
        rw [← h3]; xor_ring
      rwa [e] at h2
    · rw [hn] at hs hr ⊢
      exact Nat.lt_succ_of_le (size_add_le (Nat.le_of_lt_succ hs) (Nat.le_of_lt_succ hr))

/-! ## Greatest common divisors -/

/-- Euclid's algorithm with a step bound. -/
def gcdAux : Nat → Poly → Poly → Poly
  | 0, p, _ => p
  | n + 1, p, q => if q = 0 then p else gcdAux n q (rem p q)

/-- The greatest common divisor. -/
def gcd (p q : Poly) : Poly := gcdAux (size q) p q

theorem gcdAux_spec : ∀ (n : Nat) (p q : Poly), size q ≤ n →
    (gcdAux n p q ∣ p ∧ gcdAux n p q ∣ q) ∧ ∃ x y, gcdAux n p q = x * p + y * q
  | 0, p, q, h => by
    have hq : q = 0 := size_eq_zero (Nat.le_antisymm h (Nat.zero_le _))
    rw [hq]
    exact ⟨⟨dvd_refl p, dvd_zero p⟩, 1, 0, by rw [mul_zero, add_zero]; rfl⟩
  | n + 1, p, q, h => by
    by_cases hq : q = 0
    · have e : gcdAux (n + 1) p q = p := by simp only [gcdAux, hq, ↓reduceIte]
      rw [e, hq]
      exact ⟨⟨dvd_refl p, dvd_zero p⟩, 1, 0, by rw [mul_zero, add_zero]; rfl⟩
    · have e : gcdAux (n + 1) p q = gcdAux n q (rem p q) := by
        simp only [gcdAux, eq_false hq, ↓reduceIte]
      obtain ⟨hdiv, hs⟩ := quo_rem p hq
      obtain ⟨⟨h1, h2⟩, x, y, hxy⟩ :=
        gcdAux_spec n q (rem p q) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hs h))
      rw [e]
      refine ⟨⟨?_, h1⟩, y, x + y * quo p q, ?_⟩
      · have := dvd_add (dvd_mul_left (quo p q) h1) h2
        rwa [← hdiv] at this
      · have hr : rem p q = p + quo p q * q := by
          refine Eq.symm ((congrArg (· + quo p q * q) hdiv).trans ?_)
          show quo p q * q + rem p q + quo p q * q = _
          rw [add_comm (quo p q * q), add_self_right]
        rw [hxy]
        conv => lhs; rw [hr]
        rw [mul_add, add_mul, mul_assoc]
        xor_ring

theorem gcd_dvd_left (p q : Poly) : gcd p q ∣ p := (gcdAux_spec _ p q (Nat.le_refl _)).1.1
theorem gcd_dvd_right (p q : Poly) : gcd p q ∣ q := (gcdAux_spec _ p q (Nat.le_refl _)).1.2

/-- Bezout's identity. -/
theorem bezout (p q : Poly) : ∃ x y, gcd p q = x * p + y * q :=
  (gcdAux_spec _ p q (Nat.le_refl _)).2

theorem dvd_gcd {d p q : Poly} (hp : d ∣ p) (hq : d ∣ q) : d ∣ gcd p q := by
  obtain ⟨x, y, h⟩ := bezout p q
  rw [h]; exact dvd_add (dvd_mul_left x hp) (dvd_mul_left y hq)

theorem dvd_gcd_iff {d p q : Poly} : d ∣ gcd p q ↔ d ∣ p ∧ d ∣ q :=
  ⟨fun h => ⟨dvd_trans h (gcd_dvd_left p q), dvd_trans h (gcd_dvd_right p q)⟩,
    fun h => dvd_gcd h.1 h.2⟩

/-- The greatest common divisor is determined by the common divisors. -/
theorem gcd_eq_of {g p q : Poly} (h : ∀ d, d ∣ g ↔ d ∣ p ∧ d ∣ q) : gcd p q = g :=
  dvd_antisymm ((h _).mpr ⟨gcd_dvd_left p q, gcd_dvd_right p q⟩)
    (dvd_gcd_iff.mpr ((h g).mp (dvd_refl g)))

theorem gcd_comm (p q : Poly) : gcd p q = gcd q p :=
  gcd_eq_of fun _ => dvd_gcd_iff.trans And.comm

theorem gcd_assoc (p q r : Poly) : gcd (gcd p q) r = gcd p (gcd q r) :=
  gcd_eq_of fun _ => by rw [dvd_gcd_iff, dvd_gcd_iff, dvd_gcd_iff, and_assoc]

theorem gcd_eq_left {p q : Poly} (h : p ∣ q) : gcd p q = p :=
  gcd_eq_of fun _ => ⟨fun h' => ⟨h', dvd_trans h' h⟩, And.left⟩

/-! ## Dimension of an ideal below a size bound -/

/-- Multiples of `d` of size at most `deg d + e` form a space of dimension `e`. -/
theorem hasDim_multiples {d : Poly} (hd : d ≠ 0) : ∀ e : Nat,
    HasDim (fun p : Poly => d ∣ p ∧ size p ≤ deg d + e) e
  | 0 => hasDim_zero.congr fun p => by
    constructor
    · rintro rfl; exact ⟨dvd_zero d, Nat.zero_le _⟩
    · rintro ⟨h, hs⟩
      refine eq_zero_of_dvd_of_size_lt h ?_
      rw [size_eq_deg_add_one hd]; exact Nat.lt_succ_of_le hs
  | e + 1 => by
    obtain ⟨l, hl, hi, hs⟩ := hasDim_multiples hd e
    have hb : size (X e * d) = deg d + e + 1 := by
      rw [size_eq_deg_add_one (mul_ne_zero (X_ne_zero e) hd), deg_mul (X_ne_zero e) hd, deg_X,
        Nat.add_comm e]
    have hdb : d ∣ X e * d := dvd_mul_left _ (dvd_refl d)
    refine ⟨X e * d :: l, by rw [List.length_cons, hl], ⟨fun h => ?_, hi⟩, fun p => ⟨?_, ?_⟩⟩
    · have := ((hs _).mpr h).2
      rw [hb] at this
      exact Nat.not_succ_le_self _ this
    · rintro ⟨h, hp⟩
      rcases Nat.eq_or_lt_of_le hp with he | hlt
      · exact Or.inr ((hs _).mp ⟨dvd_add h hdb, size_add_lt he hb⟩)
      · exact Or.inl ((hs _).mp ⟨h, Nat.le_of_lt_succ hlt⟩)
    · rintro (h | h)
      · have := (hs _).mpr h
        exact ⟨this.1, Nat.le_succ_of_le this.2⟩
      · have := (hs _).mpr h
        have h1 := dvd_add this.1 hdb
        have h2 := size_add_le (Nat.le_succ_of_le this.2) (Nat.le_of_eq hb)
        rw [add_self_right] at h1 h2
        exact ⟨h1, h2⟩

end Poly

end QldpcKunneth
