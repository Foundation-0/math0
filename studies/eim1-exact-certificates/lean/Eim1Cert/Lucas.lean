import Eim1Cert.Basic
/-!
# The return grid of a Lucas sequence

For every integer `m` and every `n >= 1`, the greatest common divisor of `U n` and
`U (n-1) - 1` has a closed form in terms of `U (n/2)` and `V (n/2)`.
-/
namespace Eim1.Lucas

def U (m : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => m * U m (n + 1) + U m n

def V (m : Int) : Nat → Int
  | 0 => 2
  | 1 => m
  | n + 2 => m * V m (n + 1) + V m n

/-- The largest `g` for which every multiple of `1/g` is home at age `n`. -/
def grid (m : Int) (n : Nat) : Nat := Int.gcd (U m n) (U m (n - 1) - 1)

theorem V_eq (m : Int) : ∀ n, V m n = 2 * U m (n + 1) - m * U m n ∧
    V m (n + 1) = 2 * U m (n + 2) - m * U m (n + 1)
  | 0 => ⟨by simp only [V, U]; ring_int [m], by simp only [V, U]; ring_int [m]⟩
  | n + 1 => by
    have ⟨h1, h2⟩ := V_eq m n
    refine ⟨h2, ?_⟩
    show m * V m (n + 1) + V m n = 2 * (m * U m (n + 2) + U m (n + 1)) - m * (m * U m (n + 1) + U m n)
    rw [h1, h2]
    ring_int [m, U m n, U m (n + 1), U m (n + 2)]

/-- The companion sequence is the sum of the two neighbours. -/
theorem V_neighbours (m : Int) (n : Nat) : V m (n + 1) = U m n + U m (n + 2) := by
  rw [(V_eq m n).2]
  show 2 * (m * U m (n + 1) + U m n) - m * U m (n + 1) = U m n + (m * U m (n + 1) + U m n)
  ring_int [m, U m n, U m (n + 1)]

theorem doubling (m : Int) : ∀ r, U m (2 * r) = U m r * V m r ∧
    U m (2 * r + 1) = U m r * U m r + U m (r + 1) * U m (r + 1)
  | 0 => ⟨(Int.zero_mul _).symm, rfl⟩
  | r + 1 => by
    have ⟨h1, h2⟩ := doubling m r
    have e1 : U m (2 * (r + 1)) = m * U m (2 * r + 1) + U m (2 * r) := rfl
    have e2 : U m (2 * (r + 1) + 1) = m * U m (2 * (r + 1)) + U m (2 * r + 1) := rfl
    have e3 : U m (r + 1 + 1) = m * U m (r + 1) + U m r := rfl
    have h1' : U m (2 * (r + 1)) = U m (r + 1) * V m (r + 1) := by
      rw [e1, h1, h2, (V_eq m r).1, (V_eq m r).2, e3]
      ring_int [m, U m r, U m (r + 1)]
    refine ⟨h1', ?_⟩
    rw [e2, h1', h2, (V_eq m r).2, e3]
    ring_int [m, U m r, U m (r + 1)]

theorem cassini (m : Int) : ∀ j,
    U m (2 * j + 1) * U m (2 * j + 1) - m * U m (2 * j) * U m (2 * j + 1) - U m (2 * j) * U m (2 * j) = 1 ∧
    U m (2 * j + 2) * U m (2 * j + 2) - m * U m (2 * j + 1) * U m (2 * j + 2)
      - U m (2 * j + 1) * U m (2 * j + 1) = -1
  | 0 => ⟨by simp only [U]; ring_int [m], by simp only [U]; ring_int [m]⟩
  | j + 1 => by
    have ⟨_, h2⟩ := cassini m j
    have e1 : U m (2 * (j + 1)) = U m (2 * j + 2) := rfl
    have e2 : U m (2 * (j + 1) + 1) = m * U m (2 * j + 2) + U m (2 * j + 1) := rfl
    have e3 : U m (2 * (j + 1) + 2) = m * U m (2 * (j + 1) + 1) + U m (2 * j + 2) := rfl
    have h3 : U m (2 * (j + 1) + 1) * U m (2 * (j + 1) + 1) - m * U m (2 * (j + 1)) * U m (2 * (j + 1) + 1)
        - U m (2 * (j + 1)) * U m (2 * (j + 1)) = 1 := by
      rw [e1, e2]
      generalize U m (2 * j + 2) = b at *
      generalize U m (2 * j + 1) = a at *
      have : (m * b + a) * (m * b + a) - m * b * (m * b + a) - b * b = -(b * b - m * a * b - a * a) := by
        ring_int [m, a, b]
      rw [this, h2]; rfl
    refine ⟨h3, ?_⟩
    rw [e3]
    generalize U m (2 * (j + 1) + 1) = b at *
    rw [e1] at h3
    generalize U m (2 * j + 2) = a at *
    have : (m * b + a) * (m * b + a) - m * b * (m * b + a) - b * b = -(b * b - m * a * b - a * a) := by
      ring_int [m, a, b]
    rw [this, h3]

/-- Even age, odd half: the grid is `|V r|`, with `r = 2 j + 1`. -/
theorem grid_even_odd (m : Int) (j : Nat) :
    grid m (2 * (2 * j + 1)) = (V m (2 * j + 1)).natAbs := by
  apply gcd_unique
  intro d
  have e1 := (doubling m (2 * j + 1)).1
  have e2 : U m (2 * (2 * j + 1) - 1) = U m (2 * (2 * j) + 1) := rfl
  rw [e1, e2, (doubling m (2 * j)).2, dvd_abs, (V_eq m (2 * j)).2]
  have e3 : U m (2 * j + 2) = m * U m (2 * j + 1) + U m (2 * j) := rfl
  have c := (cassini m j).1
  rw [e3]
  generalize U m (2 * j + 1) = b at *
  generalize U m (2 * j) = a at *
  have f : a * a + b * b - 1 = a * (2 * (m * b + a) - m * b) := by
    rw [← c]; ring_int [m, a, b]
  rw [f]
  constructor
  · intro ⟨h1, h2⟩
    have : 2 * (m * b + a) - m * b =
        (b - m * a) * (b * (2 * (m * b + a) - m * b)) - a * (a * (2 * (m * b + a) - m * b)) := by
      have : (b - m * a) * (b * (2 * (m * b + a) - m * b)) - a * (a * (2 * (m * b + a) - m * b))
        = (b * b - m * a * b - a * a) * (2 * (m * b + a) - m * b) := by ring_int [m, a, b]
      rw [this, c, Int.one_mul]
    rw [this]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h1) (Int.dvd_mul_of_dvd_right h2)
  · intro h
    exact ⟨Int.dvd_mul_of_dvd_right h, Int.dvd_mul_of_dvd_right h⟩

/-- Even age, even half: the grid is `gcd(|m|, 2) |U r|`, with `r = 2 j + 2`. -/
theorem grid_even_even (m : Int) (j : Nat) :
    grid m (2 * (2 * j + 2)) = Nat.gcd m.natAbs 2 * (U m (2 * j + 2)).natAbs := by
  have e1 := (doubling m (2 * j + 2)).1
  have e2 : U m (2 * (2 * j + 2) - 1) = U m (2 * (2 * j + 1) + 1) := rfl
  have c := (cassini m j).2
  have v := (V_eq m (2 * j + 1)).2
  have e3 : U m (2 * j + 1 + 2) = m * U m (2 * j + 2) + U m (2 * j + 1) := rfl
  have e4 : U m (2 * j + 1 + 1) = U m (2 * j + 2) := rfl
  have e5 : V m (2 * j + 1 + 1) = V m (2 * j + 2) := rfl
  rw [e3, e4, e5] at v
  unfold grid
  rw [e1, e2, (doubling m (2 * j + 1)).2, e4, v]
  generalize U m (2 * j + 2) = b at *
  generalize U m (2 * j + 1) = a at *
  have f : a * a + b * b - 1 = b * (2 * b - m * a) := by
    have : b * (2 * b - m * a) = a * a + b * b + (b * b - m * a * b - a * a) := by ring_int [m, a, b]
    rw [this, c]; rfl
  have f1 : b * (2 * (m * b + a) - m * b) = b * (m * b + 2 * a) := by ring_int [m, a, b]
  rw [f, f1]
  have hg : Int.gcd (m * b + 2 * a) (2 * b - m * a) = Nat.gcd m.natAbs 2 := by
    apply gcd_unique
    intro d
    have two : a * (m * b + 2 * a) - b * (2 * b - m * a) = 2 := by
      have : a * (m * b + 2 * a) - b * (2 * b - m * a) = -(2 * (b * b - m * a * b - a * a)) := by
        ring_int [m, a, b]
      rw [this, c]; rfl
    constructor
    · intro ⟨h1, h2⟩
      have hd : (d : Int) ∣ 2 := by
        rw [← two]; exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h1) (Int.dvd_mul_of_dvd_right h2)
      cases dvd_two hd with
      | inl h => rw [h]; exact Nat.one_dvd _
      | inr h =>
        rw [h] at h1 h2 ⊢
        apply dvd_gcd_of _ _ _ (Nat.dvd_refl 2)
        rw [dvd_abs]
        cases int_even_or_odd m with
        | inl e => obtain ⟨k, e⟩ := e; exact ⟨k, e⟩
        | inr e =>
          exfalso
          obtain ⟨k, e⟩ := e
          obtain ⟨x, h1⟩ := h1
          obtain ⟨y, h2⟩ := h2
          have hb : b = 2 * (x - a - k * b) := by
            rw [e] at h1
            have h1' : (2 * k + 1) * b + 2 * a = 2 * x := h1
            lin_int [b, x, a, k] [] [h1']
          have ha : a = 2 * (b - y - k * a) := by
            rw [e] at h2
            have h2' : 2 * b - (2 * k + 1) * a = 2 * y := h2
            lin_int [b, y, a, k] [] [h2']
          generalize x - a - k * b = p at hb
          generalize b - y - k * a = q at ha
          rw [ha, hb] at c
          have : 2 * (2 * p * p - 2 * m * q * p - 2 * q * q) + 1 = 2 * 0 := by
            have : 2 * p * (2 * p) - m * (2 * q) * (2 * p) - 2 * q * (2 * q)
              = 2 * (2 * p * p - 2 * m * q * p - 2 * q * q) := by ring_int [m, p, q]
            rw [this] at c
            rw [c]; rfl
          exact not_two_dvd_odd ⟨0, this⟩
    · intro h
      have hm : (d : Int) ∣ m := dvd_abs.mp (Nat.dvd_trans h (gcd_both _ _).1)
      have h2 : (d : Int) ∣ 2 := cast_dvd.mpr (Nat.dvd_trans h (gcd_both m.natAbs 2).2)
      exact ⟨Int.dvd_add (Int.dvd_mul_of_dvd_left hm) (Int.dvd_mul_of_dvd_left h2),
        Int.dvd_sub (Int.dvd_mul_of_dvd_left h2) (Int.dvd_mul_of_dvd_left hm)⟩
  have hs : Int.gcd (b * (m * b + 2 * a)) (b * (2 * b - m * a))
      = b.natAbs * Int.gcd (m * b + 2 * a) (2 * b - m * a) := by
    unfold Int.gcd
    rw [Int.natAbs_mul, Int.natAbs_mul]
    apply Nat.dvd_antisymm
    · generalize (m * b + 2 * a).natAbs = x
      generalize (2 * b - m * a).natAbs = y
      cases Nat.eq_zero_or_pos b.natAbs with
      | inl h => rw [h]; simp only [Nat.zero_mul]; exact Nat.dvd_refl 0
      | inr h =>
        obtain ⟨g, hg⟩ := dvd_gcd_of _ _ (Nat.dvd_mul_right b.natAbs x) (Nat.dvd_mul_right b.natAbs y)
        have h1 := (gcd_both (b.natAbs * x) (b.natAbs * y)).1
        have h2 := (gcd_both (b.natAbs * x) (b.natAbs * y)).2
        rw [hg] at h1 h2 ⊢
        exact Nat.mul_dvd_mul_left _
          (dvd_gcd_of _ _ (Nat.dvd_of_mul_dvd_mul_left h h1) (Nat.dvd_of_mul_dvd_mul_left h h2))
    · exact dvd_gcd_of _ _ (Nat.mul_dvd_mul_left _ (gcd_both _ _).1) (Nat.mul_dvd_mul_left _ (gcd_both _ _).2)
  rw [hs, hg, Nat.mul_comm]

/-- At odd ages the grid is 1 or 2. -/
theorem grid_odd_dvd_two (m : Int) (j d : Nat) (h1 : (d : Int) ∣ U m (2 * j + 1))
    (h2 : (d : Int) ∣ U m (2 * j) - 1) : (d : Int) ∣ 2 := by
  have c := (cassini m j).1
  generalize U m (2 * j + 1) = b at *
  generalize U m (2 * j) = a at *
  have : (2 : Int) = (b - m * a) * b - (a + 1) * (a - 1) := by
    have : (b - m * a) * b - (a + 1) * (a - 1) = (b * b - m * a * b - a * a) + 1 := by ring_int [m, a, b]
    rw [this, c]; rfl
  rw [this]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h1) (Int.dvd_mul_of_dvd_right h2)

theorem parity_odd (k : Int) : ∀ i, (∃ x, U (2 * k + 1) (3 * i) = 2 * x) ∧
    (∃ y, U (2 * k + 1) (3 * i + 1) = 2 * y + 1) ∧ (∃ z, U (2 * k + 1) (3 * i + 2) = 2 * z + 1)
  | 0 => ⟨⟨0, rfl⟩, ⟨0, rfl⟩, ⟨k, by simp only [U]; ring_int [k]⟩⟩
  | i + 1 => by
    obtain ⟨_, ⟨y, hy⟩, z, hz⟩ := parity_odd k i
    have e1 : U (2 * k + 1) (3 * (i + 1)) = 2 * (2 * k * z + k + z + y + 1) := by
      show (2 * k + 1) * U (2 * k + 1) (3 * i + 2) + U (2 * k + 1) (3 * i + 1) = _
      rw [hy, hz]; ring_int [k, y, z]
    have e2 : U (2 * k + 1) (3 * (i + 1) + 1)
        = 2 * ((2 * k + 1) * (2 * k * z + k + z + y + 1) + z) + 1 := by
      show (2 * k + 1) * U (2 * k + 1) (3 * (i + 1)) + U (2 * k + 1) (3 * i + 2) = _
      rw [e1, hz]; ring_int [k, y, z]
    refine ⟨⟨_, e1⟩, ⟨_, e2⟩, ⟨(2 * k + 1) * ((2 * k + 1) * (2 * k * z + k + z + y + 1) + z) + k
        + (2 * k * z + k + z + y + 1), ?_⟩⟩
    show (2 * k + 1) * U (2 * k + 1) (3 * (i + 1) + 1) + U (2 * k + 1) (3 * (i + 1)) = _
    rw [e1, e2]; ring_int [k, y, z]

theorem parity_even (k : Int) : ∀ i, (∃ x, U (2 * k) (2 * i) = 2 * x) ∧
    (∃ y, U (2 * k) (2 * i + 1) = 2 * y + 1)
  | 0 => ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  | i + 1 => by
    obtain ⟨⟨x, hx⟩, y, hy⟩ := parity_even k i
    have e1 : U (2 * k) (2 * (i + 1)) = 2 * (k * (2 * y + 1) + x) := by
      show 2 * k * U (2 * k) (2 * i + 1) + U (2 * k) (2 * i) = _
      rw [hx, hy]; ring_int [k, x, y]
    refine ⟨⟨_, e1⟩, ⟨2 * k * (k * (2 * y + 1) + x) + y, ?_⟩⟩
    show 2 * k * U (2 * k) (2 * (i + 1)) + U (2 * k) (2 * i + 1) = _
    rw [e1, hy]; ring_int [k, x, y]

theorem grid_one {m : Int} {j : Nat} (h : ¬ ((2 : Int) ∣ U m (2 * j + 1) ∧ (2 : Int) ∣ U m (2 * j) - 1)) :
    grid m (2 * j + 1) = 1 := by
  apply gcd_unique
  intro d
  constructor
  · intro ⟨h1, h2⟩
    cases dvd_two (grid_odd_dvd_two m j d h1 h2) with
    | inl e => rw [e]; exact Nat.dvd_refl 1
    | inr e => rw [e] at h1 h2; exact absurd ⟨h1, h2⟩ h
  · intro h
    have : d = 1 := Nat.dvd_antisymm h (Nat.one_dvd d)
    rw [this]; exact ⟨Int.one_dvd _, Int.one_dvd _⟩

theorem grid_two {m : Int} {j : Nat} (h1 : (2 : Int) ∣ U m (2 * j + 1)) (h2 : (2 : Int) ∣ U m (2 * j) - 1) :
    grid m (2 * j + 1) = 2 := by
  apply gcd_unique
  intro d
  constructor
  · intro ⟨g1, g2⟩; exact cast_dvd.mp (grid_odd_dvd_two m j d g1 g2)
  · intro h
    have h : (d : Int) ∣ 2 := cast_dvd.mpr h
    exact ⟨Int.dvd_trans h h1, Int.dvd_trans h h2⟩

theorem mod_three (n : Nat) : ∃ i, n = 3 * i ∨ n = 3 * i + 1 ∨ n = 3 * i + 2 := by
  induction n with
  | zero => exact ⟨0, .inl rfl⟩
  | succ n ih =>
    obtain ⟨i, h⟩ := ih
    rcases h with h | h | h
    · exact ⟨i, .inr (.inl (by rw [h]))⟩
    · exact ⟨i, .inr (.inr (by rw [h]))⟩
    · exact ⟨i + 1, .inl (by rw [h]; rfl)⟩

/-- Odd age, odd `m`, age divisible by three: the grid is 2. -/
theorem grid_odd_three (k : Int) (j i : Nat) (h : 2 * j + 1 = 3 * i) : grid (2 * k + 1) (2 * j + 1) = 2 := by
  cases i with
  | zero => cases h
  | succ i =>
    have h' : 2 * j = 3 * i + 2 := Nat.succ.inj h
    obtain ⟨x, hx⟩ := (parity_odd k (i + 1)).1
    obtain ⟨_, _, z, hz⟩ := parity_odd k i
    apply grid_two
    · rw [h]; exact ⟨x, hx⟩
    · rw [h', hz]; exact ⟨z, by ring_int [z]⟩

theorem grid_odd_other (k : Int) (j : Nat) (h : ¬ 3 ∣ 2 * j + 1) : grid (2 * k + 1) (2 * j + 1) = 1 := by
  apply grid_one
  intro ⟨h1, _⟩
  obtain ⟨i, e | e | e⟩ := mod_three (2 * j + 1)
  · exact h ⟨i, e⟩
  · obtain ⟨_, ⟨y, hy⟩, _⟩ := parity_odd k i
    rw [e, hy] at h1; exact not_two_dvd_odd h1
  · obtain ⟨_, _, z, hz⟩ := parity_odd k i
    rw [e, hz] at h1; exact not_two_dvd_odd h1

theorem grid_odd_even (k : Int) (j : Nat) : grid (2 * k) (2 * j + 1) = 1 := by
  apply grid_one
  intro ⟨h1, _⟩
  obtain ⟨_, y, hy⟩ := parity_even k j
  rw [hy] at h1; exact not_two_dvd_odd h1

/-- The closed form of the return grid. -/
def closed (m : Int) (n : Nat) : Nat :=
  if n % 2 = 0 then
    if (n / 2) % 2 = 1 then (V m (n / 2)).natAbs else Nat.gcd m.natAbs 2 * (U m (n / 2)).natAbs
  else if m % 2 = 1 ∧ n % 3 = 0 then 2 else 1

/-- **Return grid.** The closed form holds for every integer `m` and every `n >= 1`. -/
theorem return_grid (m : Int) (n : Nat) (hn : 1 ≤ n) : grid m n = closed m n := by
  unfold closed
  cases even_or_odd n with
  | inl h =>
    obtain ⟨r, h⟩ := h
    have h0 : n % 2 = 0 := by rw [h]; exact Nat.mul_mod_right 2 r
    have h1 : n / 2 = r := by rw [h]; exact Nat.mul_div_cancel_left r (by decide)
    rw [h1]
    simp only [h0, ↓reduceIte]
    cases even_or_odd r with
    | inl g =>
      obtain ⟨s, g⟩ := g
      have g0 : ¬ r % 2 = 1 := by rw [g, Nat.mul_mod_right]; decide
      simp only [g0, ↓reduceIte]
      cases s with
      | zero => rw [h, g] at hn; exact absurd hn (by decide)
      | succ j => rw [h, g]; exact grid_even_even m j
    | inr g =>
      obtain ⟨j, g⟩ := g
      have g0 : r % 2 = 1 := by rw [g, Nat.mul_add_mod]
      simp only [g0, ↓reduceIte]
      rw [h, g]; exact grid_even_odd m j
  | inr h =>
    obtain ⟨j, h⟩ := h
    have h0 : ¬ n % 2 = 0 := by rw [h, Nat.mul_add_mod]; decide
    simp only [h0, ↓reduceIte]
    cases int_even_or_odd m with
    | inl e =>
      obtain ⟨k, e⟩ := e
      have e0 : ¬ (m % 2 = 1 ∧ n % 3 = 0) := by
        rw [e, Int.mul_emod_right]; intro w; exact absurd w.1 (by decide)
      simp only [e0, ↓reduceIte]
      rw [e, h]; exact grid_odd_even k j
    | inr e =>
      obtain ⟨k, e⟩ := e
      have e0 : m % 2 = 1 := by rw [e, Int.add_comm, Int.add_mul_emod_self_left]; rfl
      by_cases t : n % 3 = 0
      · simp only [e0, t, and_self, ↓reduceIte]
        obtain ⟨i, t⟩ := Nat.dvd_of_mod_eq_zero t
        rw [e, h]; exact grid_odd_three k j i (h ▸ t)
      · simp only [e0, t, and_false, ↓reduceIte]
        rw [e, h]; exact grid_odd_other k j fun d => t (h ▸ Nat.mod_eq_zero_of_dvd d)

/-- At 24 years the golden clock has a mark every ten minutes. -/
theorem grid_24 : grid 1 24 = 144 := by rw [return_grid 1 24 (by decide)]; decide +kernel
theorem grid_20 : grid 1 20 = 55 := by rw [return_grid 1 20 (by decide)]; decide +kernel
theorem grid_silver_24 : grid 2 24 = 27720 := by rw [return_grid 2 24 (by decide)]; decide +kernel
theorem grid_negative : grid (-3) 6 = 36 := by rw [return_grid (-3) 6 (by decide)]; decide +kernel
/-- At `m = 0` every even age returns everything and the gcd is 0. -/
theorem grid_zero : grid 0 4 = 0 := by rw [return_grid 0 4 (by decide)]; decide +kernel

/-- Powers of the root of `x^2 = m x + 1`, as pairs `(a, b)` for `a + b x`. -/
def powB (m : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => ((powB m n).2, (powB m n).1 + m * (powB m n).2)

theorem powB_eq (m : Int) : ∀ n, powB m (n + 1) = (U m n, U m (n + 1))
  | 0 => by simp only [powB, U]; rw [Int.mul_zero]; rfl
  | n + 1 => by
    show ((powB m (n + 1)).2, (powB m (n + 1)).1 + m * (powB m (n + 1)).2) = _
    rw [powB_eq m n]
    show (U m (n + 1), U m n + m * U m (n + 1)) = (U m (n + 1), m * U m (n + 1) + U m n)
    rw [Int.add_comm]

/-- `q` divides `x^n - 1` in `Z[x]/(x^2 - m x - 1)` exactly when `q` divides the grid. -/
theorem home_iff (m : Int) (n q : Nat) (hn : 1 ≤ n) :
    ((q : Int) ∣ (powB m n).2 ∧ (q : Int) ∣ (powB m n).1 - 1) ↔ q ∣ closed m n := by
  rw [← return_grid m n hn]
  cases n with
  | zero => exact absurd hn (by decide)
  | succ n => rw [powB_eq]; exact dvd_int_gcd.symm

end Eim1.Lucas
