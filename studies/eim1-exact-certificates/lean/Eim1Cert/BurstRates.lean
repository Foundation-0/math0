import Eim1Cert.Burst
/-!
# Burst prices to fifteen decimal places

`Rate B c N` says that the price of a burst lies between `c/N` and `(c+1)/N`.
-/
namespace Eim1.Burst
open Digits

def Gn : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | B + 1, p, q => q * Gn B p q + p ^ (B + 1)
def Gn' : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | B + 1, p, q => q * Gn' B p q + (B + 1) * p ^ B

theorem Gn_cast (p q : Nat) : ∀ B, ((Gn B p q : Nat) : Int) = G B p q
  | 0 => rfl
  | B + 1 => by
    simp only [Gn, G]
    rw [Int.natCast_add, Int.natCast_mul, Gn_cast p q B, Int.natCast_pow]
theorem Gn'_cast (p q : Nat) : ∀ B, ((Gn' B p q : Nat) : Int) = G' B p q
  | 0 => rfl
  | B + 1 => by
    simp only [Gn', G']
    rw [Int.natCast_add, Int.natCast_mul, Gn'_cast p q B, Int.natCast_mul, Int.natCast_pow]; rfl

/-- The price lies above `c/N` when it does so at every `x = p/q > 1`. -/
def RateAbove (B c N : Nat) : Prop :=
  ∀ p q : Nat, 0 < q → q < p → LogAbove (q * Gn B p q) (q ^ B * (p - q)) c N
/-- The price lies below `c/N` when it does so at one `x = p/q > 1`. -/
def RateBelow (B c N : Nat) : Prop :=
  ∃ p q : Nat, 0 < q ∧ q < p ∧ LogBelow (q * Gn B p q) (q ^ B * (p - q)) c N
def Rate (B c N : Nat) : Prop := RateAbove B c N ∧ RateBelow B (c + 1) N

theorem rate_above {B c N : Nat} (u v : Nat) (hv : 0 < v) (huv : v < u) (hH : H B u v ≤ 0)
    (hl : LogAbove (v * Gn' B u v) (v ^ B) c N) : RateAbove B c N := by
  intro p q hq hp
  have hu : 0 < u := Nat.lt_trans hv huv
  have h := price_lower (B := B) (u := u) (v := v) (p := p) (q := q) (Int.ofNat_lt.mpr hu)
    (Int.ofNat_lt.mpr hv) (Int.ofNat_lt.mpr hq) (Int.ofNat_lt.mpr hp) hH
  rw [← Gn_cast, ← Gn'_cast, ← Int.natCast_pow, ← Int.natCast_pow, ← Int.ofNat_sub (Nat.le_of_lt hp),
    ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul] at h
  have h := Int.ofNat_le.mp h
  have hX : 0 < q ^ B * (p - q) := Nat.mul_pos (Nat.pow_pos hq) (Nat.sub_pos_of_lt hp)
  unfold LogAbove at *
  generalize v * Gn' B u v = a at *; generalize v ^ B = b at *
  generalize q ^ B * (p - q) = X at *; generalize q * Gn B p q = Y at *
  have h2 := Nat.pow_le_pow_left h N
  rw [Nat.mul_pow, Nat.mul_pow] at h2
  have h3 := Nat.mul_lt_mul_of_pos_right hl (Nat.pow_pos hX (n := N))
  apply Nat.lt_of_not_le; intro bad
  refine absurd (Nat.mul_le_mul_left (b ^ N) bad) (Nat.not_le.mpr ?_)
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (Nat.lt_of_lt_of_le h3 h2)
  rw [Nat.mul_left_comm, Nat.mul_assoc]

theorem rate_below {B c N : Nat} (u v : Nat) (hv : 0 < v) (huv : v < u)
    (hl : LogBelow (v * Gn B u v) (v ^ B * (u - v)) c N) : RateBelow B c N := ⟨u, v, hv, huv, hl⟩

/-- All conditions for a price, as one computation. -/
def rateCheck (B u c e : Nat) : Bool :=
  Nat.blt (10 ^ 20) u && decide (H B u (10 ^ 20 : Nat) ≤ 0) &&
  (checkAbove (10 ^ 20 * Gn' B u (10 ^ 20)) ((10 ^ 20) ^ B) c (10 ^ 15) 128 62 e &&
   checkBelow (10 ^ 20 * Gn B u (10 ^ 20)) ((10 ^ 20) ^ B * (u - 10 ^ 20)) (c + 1) (10 ^ 15) 128 62 e)

theorem rate_of {B : Nat} (u c e : Nat) (h : rateCheck B u c e = true) : Rate B c (10 ^ 15) := by
  obtain ⟨h1, h2, h3⟩ := and3 h
  have h1 : 10 ^ 20 < u := Nat.le_of_ble_eq_true h1
  have h2 := of_decide_eq_true h2
  have h3 := (Bool.and_eq_true _ _).mp h3
  have hv : 0 < 10 ^ 20 := two_pos_ten
  exact ⟨rate_above u (10 ^ 20) hv h1 h2 (above 128 62 e h3.1), rate_below u (10 ^ 20) hv h1 (below 128 62 e h3.2)⟩
where two_pos_ten : 0 < 10 ^ 20 := Nat.pow_pos (by decide)

/-- `R_2 = 2.543106606327223...` -/
theorem rate_2 : Rate 2 2543106606327223 (10 ^ 15) := rate_of 241421356237309504880 _ 2 (by decide +kernel)
/-- `R_3 = 3.761461235540771...` -/
theorem rate_3 : Rate 3 3761461235540771 (10 ^ 15) := rate_of 173990787437757277832 _ 3 (by decide +kernel)
/-- `R_4 = 4.607306164344508...` -/
theorem rate_4 : Rate 4 4607306164344508 (10 ^ 15) := rate_of 150327281343049288358 _ 4 (by decide +kernel)
/-- `R_5 = 5.258278165954617...` -/
theorem rate_5 : Rate 5 5258278165954617 (10 ^ 15) := rate_of 138179917669741835277 _ 5 (by decide +kernel)
/-- `R_6 = 5.788165855995968...` -/
theorem rate_6 : Rate 6 5788165855995968 (10 ^ 15) := rate_of 130771416586404226064 _ 5 (by decide +kernel)
/-- `R_8 = 6.622006369264837...` -/
theorem rate_8 : Rate 8 6622006369264837 (10 ^ 15) := rate_of 122179806681345324824 _ 6 (by decide +kernel)
/-- `R_16 = 8.625608052955048...` -/
theorem rate_16 : Rate 16 8625608052955048 (10 ^ 15) := rate_of 110488423288118587272 _ 8 (by decide +kernel)

/-! ### The exact price for two arrivals -/

/-- **`λ_2 = 3 + 2√2`.** A fraction `a/b` lies below every value of `(x+x^2)/(x-1)` exactly when
it is at most `3` or `(a/b - 3)^2 ≤ 8`. -/
theorem price_two (a b : Int) (hb : 0 < b) :
    (∀ p q : Int, 0 < q → q < p → a * (q * (p - q)) ≤ b * (p * p + p * q)) ↔
      a ≤ 3 * b ∨ (a - 3 * b) * (a - 3 * b) ≤ 8 * (b * b) := by
  constructor
  · intro h
    by_cases g : a ≤ 3 * b
    · exact Or.inl g
    · have g := Int.not_le.mp g
      right
      have := h (a - b) (2 * b) (by lin_int [b] [] [hb]) (by lin_int [a, b] [] [g])
      apply Int.le_of_mul_le_mul_left _ hb
      lin_int [a, b] [] [this]
  · intro h p q hq hp
    have key : (a - 3 * b) * (a - 3 * b) ≤ 8 * (b * b) → a * (q * (p - q)) ≤ b * (p * p + p * q) := by
      intro g
      have s : 0 ≤ (2 * b * p - (a - b) * q) * (2 * b * p - (a - b) * q) := by
        cases Int.le_total 0 (2 * b * p - (a - b) * q) with
        | inl z => exact Int.mul_nonneg z z
        | inr z => exact Int.mul_nonneg_of_nonpos_of_nonpos z z
      have t := Int.mul_nonneg (Int.sub_nonneg_of_le g) (Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt hq))
      apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (by decide : (0:Int) < 4) hb)
      lin_int [a, b, p, q] [] [s, t]
    cases h with
    | inr g => exact key g
    | inl g =>
      have s : 0 ≤ (p - q) * (p - q) := Int.mul_nonneg (Int.le_of_lt (Int.sub_pos_of_lt hp)) (Int.le_of_lt (Int.sub_pos_of_lt hp))
      have t := Int.mul_le_mul_of_nonneg_right g (Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt (Int.sub_pos_of_lt hp)))
      have r := Int.mul_nonneg (Int.le_of_lt hb) s
      have w := Int.mul_nonneg (Int.le_of_lt hb) (Int.mul_nonneg (Int.le_of_lt hq) (Int.le_of_lt hq))
      refine Int.le_trans t ?_
      lin_int [b, p, q] [] [r, w]

end Eim1.Burst
