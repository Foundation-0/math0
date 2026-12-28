/-
  Integer arithmetic used throughout (Init only): primes, Bezout, inverses modulo a prime,
  and Euclid's lemma.
-/
namespace Delta2SegreTangent

/-- Standard primality of a natural number. -/
def NatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ m : Nat, m ∣ p → m = 1 ∨ m = p

theorem bezout_nat (m n : Nat) :
    ∃ x y : Int, (m : Int) * x + (n : Int) * y = (Nat.gcd m n : Int) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n _ ih =>
    obtain ⟨x, y, h⟩ := ih
    rw [Nat.gcd_rec]
    have h1 := Nat.mod_add_div n m
    have h2 : ((n % m : Nat) : Int) + (m : Int) * ((n / m : Nat) : Int) = (n : Int) := by
      rw [← Int.natCast_mul, ← Int.natCast_add, h1]
    refine ⟨y - x * ((n / m : Nat) : Int), x, ?_⟩
    rw [← h]
    have h3 : ((n % m : Nat) : Int) = (n : Int) - (m : Int) * ((n / m : Nat) : Int) := by
      omega
    rw [h3]
    grind

theorem prime_pos {p : Nat} (hp : NatPrime p) : (0 : Int) < (p : Int) := by
  have := hp.1; omega

theorem prime_ne_zero {p : Nat} (hp : NatPrime p) : (p : Int) ≠ 0 := by
  have := hp.1; omega

/-- Inverse modulo a prime. -/
theorem exists_inv {p : Nat} (hp : NatPrime p) {a : Int} (ha : ¬ (p : Int) ∣ a) :
    ∃ b : Int, (p : Int) ∣ a * b - 1 := by
  have hp0 : (p : Int) ≠ 0 := prime_ne_zero hp
  have hnn : 0 ≤ a % (p : Int) := Int.emod_nonneg a hp0
  let r : Nat := (a % (p : Int)).toNat
  have hr : (r : Int) = a % (p : Int) := Int.toNat_of_nonneg hnn
  have hdiv : a % (p : Int) + (p : Int) * (a / (p : Int)) = a := Int.emod_add_mul_ediv a p
  have hg : Nat.gcd r p = 1 := by
    rcases hp.2 (Nat.gcd r p) (Nat.gcd_dvd_right r p) with h | h
    · exact h
    · exfalso
      apply ha
      have hd : p ∣ r := by
        have := Nat.gcd_dvd_left r p
        rw [h] at this
        exact this
      obtain ⟨c, hc⟩ := hd
      refine ⟨c + a / (p : Int), ?_⟩
      have hc' : (r : Int) = (p : Int) * (c : Int) := by
        rw [hc, Int.natCast_mul]
      rw [hr] at hc'
      grind
  obtain ⟨x, y, hxy⟩ := bezout_nat r p
  rw [hg, hr] at hxy
  refine ⟨x, ⟨(a / (p : Int)) * x - y, ?_⟩⟩
  simp only [Int.natCast_one] at hxy
  grind

/-- Euclid's lemma for a prime. -/
theorem prime_dvd_mul {p : Nat} (hp : NatPrime p) {a b : Int} (h : (p : Int) ∣ a * b) :
    (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  by_cases ha : (p : Int) ∣ a
  · exact Or.inl ha
  · right
    obtain ⟨c, hc⟩ := exists_inv hp ha
    obtain ⟨k, hk⟩ := hc
    obtain ⟨l, hl⟩ := h
    refine ⟨l * c - k * b, ?_⟩
    have : b = a * b * c - (a * c - 1) * b := by grind
    rw [this, hk, hl]
    grind

theorem not_dvd_mul {p : Nat} (hp : NatPrime p) {a b : Int} (ha : ¬ (p : Int) ∣ a)
    (hb : ¬ (p : Int) ∣ b) : ¬ (p : Int) ∣ a * b := by
  intro h
  rcases prime_dvd_mul hp h with h | h
  · exact ha h
  · exact hb h

theorem dvd_mul_r {p a : Int} (h : p ∣ a) (b : Int) : p ∣ a * b := by
  obtain ⟨c, hc⟩ := h; exact ⟨c * b, by rw [hc]; grind⟩

theorem dvd_mul_l {p a : Int} (h : p ∣ a) (b : Int) : p ∣ b * a := by
  obtain ⟨c, hc⟩ := h; exact ⟨b * c, by rw [hc]; grind⟩

/-- Cancel a factor `p` from `p * p ∣ p * x`. -/
theorem dvd_of_sq_dvd_mul {p x : Int} (hp : p ≠ 0) (h : p * p ∣ p * x) : p ∣ x :=
  Int.dvd_of_mul_dvd_mul_left hp h

end Delta2SegreTangent
