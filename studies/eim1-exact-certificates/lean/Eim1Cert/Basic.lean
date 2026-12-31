import Eim1Cert.Arith
/-!
# Small facts that the core library proves only with choice

Strong induction, the defining property of the greatest common divisor, and finite sums.
-/
namespace Eim1

theorem strong {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have key : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih => intro m hm; exact h m fun j hj => ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hm))
  exact key (n + 1) n (Nat.lt_succ_self n)

theorem gcd_both : ∀ a b : Nat, Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b := by
  intro a
  induction a using strong with
  | h a ih =>
    intro b
    cases Nat.eq_zero_or_pos a with
    | inl h => rw [h, Nat.gcd_zero_left]; exact ⟨Nat.dvd_zero b, Nat.dvd_refl b⟩
    | inr h =>
      rw [Nat.gcd_rec]
      have ⟨h1, h2⟩ := ih (b % a) (Nat.mod_lt b h) a
      exact ⟨h2, (Nat.dvd_mod_iff h2).mp h1⟩

theorem dvd_gcd_of {d : Nat} : ∀ a b : Nat, d ∣ a → d ∣ b → d ∣ Nat.gcd a b := by
  intro a
  induction a using strong with
  | h a ih =>
    intro b ha hb
    cases Nat.eq_zero_or_pos a with
    | inl h => rw [h, Nat.gcd_zero_left]; exact hb
    | inr h => rw [Nat.gcd_rec]; exact ih (b % a) (Nat.mod_lt b h) a ((Nat.dvd_mod_iff ha).mpr hb) ha

theorem cast_dvd {a b : Nat} : (a : Int) ∣ (b : Int) ↔ a ∣ b :=
  ⟨fun h => Int.natAbs_dvd_natAbs.mpr h, fun h => Int.natAbs_dvd_natAbs.mp h⟩

theorem dvd_abs {d : Nat} {x : Int} : d ∣ x.natAbs ↔ (d : Int) ∣ x :=
  ⟨fun h => Int.natAbs_dvd_natAbs.mp h, fun h => Int.natAbs_dvd_natAbs.mpr h⟩

theorem dvd_int_gcd {d : Nat} {a b : Int} : d ∣ Int.gcd a b ↔ (d : Int) ∣ a ∧ (d : Int) ∣ b :=
  ⟨fun h => ⟨dvd_abs.mp (Nat.dvd_trans h (gcd_both _ _).1), dvd_abs.mp (Nat.dvd_trans h (gcd_both _ _).2)⟩,
   fun h => dvd_gcd_of _ _ (dvd_abs.mpr h.1) (dvd_abs.mpr h.2)⟩

/-- A gcd is determined by its divisors. -/
theorem gcd_unique {a b : Int} {g : Nat} (h : ∀ d : Nat, ((d : Int) ∣ a ∧ (d : Int) ∣ b) ↔ d ∣ g) :
    Int.gcd a b = g :=
  Nat.dvd_antisymm ((h _).mp (dvd_int_gcd.mp (Nat.dvd_refl _)))
    (dvd_int_gcd.mpr ((h g).mpr (Nat.dvd_refl g)))

theorem natAbs_two_dvd {m : Int} : 2 ∣ m.natAbs ↔ (2 : Int) ∣ m := dvd_abs

theorem even_or_odd (n : Nat) : (∃ r, n = 2 * r) ∨ (∃ r, n = 2 * r + 1) := by
  induction n with
  | zero => exact .inl ⟨0, rfl⟩
  | succ n ih =>
    cases ih with
    | inl h => obtain ⟨r, h⟩ := h; exact .inr ⟨r, by rw [h]⟩
    | inr h => obtain ⟨r, h⟩ := h; exact .inl ⟨r + 1, by rw [h]; rfl⟩

theorem int_even_or_odd (m : Int) : (∃ k, m = 2 * k) ∨ (∃ k, m = 2 * k + 1) := by
  cases even_or_odd m.natAbs with
  | inl h =>
    obtain ⟨r, h⟩ := h
    cases Int.natAbs_eq m with
    | inl e => exact .inl ⟨r, by rw [e, h]; rfl⟩
    | inr e => exact .inl ⟨-r, by rw [e, h]; ring_int [(r : Int)]⟩
  | inr h =>
    obtain ⟨r, h⟩ := h
    cases Int.natAbs_eq m with
    | inl e => exact .inr ⟨r, by rw [e, h]; rfl⟩
    | inr e => exact .inr ⟨-r - 1, by rw [e, h]; ring_int [(r : Int)]⟩

theorem not_two_dvd_odd {k : Int} : ¬ (2 : Int) ∣ 2 * k + 1 := fun ⟨c, h⟩ => by
  lin_int [k, c] [] [h]

theorem dvd_two {d : Nat} (h : (d : Int) ∣ 2) : d = 1 ∨ d = 2 := by
  have h : d ∣ 2 := cast_dvd.mp h
  have := Nat.le_of_dvd (by decide) h
  match d, this, h with
  | 0, _, h => obtain ⟨c, h⟩ := h; rw [Nat.zero_mul] at h; cases h
  | 1, _, _ => exact .inl rfl
  | 2, _, _ => exact .inr rfl

/-! ### Finite sums and counts over `0, ..., n-1` -/

def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i = g i) → sum n f = sum n g
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sum]
    rw [sum_congr n fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem sum_add (f g : Nat → Nat) : ∀ n, sum n (fun i => f i + g i) = sum n f + sum n g
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_add f g n, Nat.add_assoc, Nat.add_left_comm]

theorem sum_mul (c : Nat) (f : Nat → Nat) : ∀ n, sum n (fun i => c * f i) = c * sum n f
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_mul c f n, Nat.mul_add]

theorem sum_const (c : Nat) : ∀ n, sum n (fun _ => c) = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by simp only [sum, sum_const c n, Nat.succ_mul]

theorem sum_le {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i ≤ g i) → sum n f ≤ sum n g
  | 0, _ => Nat.le_refl 0
  | n + 1, h => Nat.add_le_add (sum_le n fun i hi => h i (Nat.lt_succ_of_lt hi)) (h n (Nat.lt_succ_self n))

theorem sum_comm (f : Nat → Nat → Nat) (m : Nat) :
    ∀ n, sum n (fun i => sum m fun j => f i j) = sum m fun j => sum n fun i => f i j
  | 0 => by simp only [sum, sum_const, Nat.mul_zero]
  | n + 1 => by simp only [sum, sum_comm f m n, sum_add]

theorem le_sum {f : Nat → Nat} : ∀ {n i}, i < n → f i ≤ sum n f
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    cases Nat.lt_or_ge i n with
    | inl h => exact Nat.le_trans (le_sum h) (Nat.le_add_right _ _)
    | inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ h) g]; exact Nat.le_add_left _ _

end Eim1
