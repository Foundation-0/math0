import Eim1Cert.Digits
/-!
# The price of a burst

With at most `B` arrivals in a place, the price of a burst is the base two logarithm of
`λ_B = min g(x)/(x-1)` over `x > 1`, where `g(x) = x + x^2 + ... + x^B`.
For `x = p/q` all sums are written over the common denominator, so everything is an integer.
-/
namespace Eim1.Burst
open Digits

/-- `q^B g(p/q)`. -/
def G : Nat → Int → Int → Int
  | 0, _, _ => 0
  | B + 1, p, q => q * G B p q + p ^ (B + 1)
/-- `q^(B-1) g'(p/q)`. -/
def G' : Nat → Int → Int → Int
  | 0, _, _ => 0
  | B + 1, p, q => q * G' B p q + (B + 1 : Int) * p ^ B
/-- `q^B H(p/q)`, where `H(x) = (B-1) x^B - 2 (x + ... + x^(B-1)) - 1`. -/
def H (B : Nat) (p q : Int) : Int := (B + 1 : Int) * p ^ B - 2 * G B p q - q ^ B

/-- `H = (x-1) g' - g`: the derivative of the quotient vanishes where `H` does. -/
theorem slope (p q : Int) : ∀ B, (p - q) * G' B p q - G B p q = H B p q
  | 0 => by
    show (p - q) * 0 - 0 = ((0 : Nat) + 1 : Int) * p ^ 0 - 2 * 0 - q ^ 0
    rw [Int.pow_zero, Int.pow_zero]; lin_int [p, q] [] []
  | B + 1 => by
    have h := slope p q B
    unfold H at *
    simp only [G, G', Int.pow_succ, Int.natCast_add, Int.natCast_one]
    generalize p ^ B = P at *; generalize q ^ B = Q at *
    generalize G B p q = g at *; generalize G' B p q = d at *
    generalize (B : Int) = b at *
    have h' : d * p - d * q = (b + 1) * P - g - Q := by lin_int [p, q, P, Q, g, d, b] [] [h]
    have k : q * (d * p - d * q) = q * ((b + 1) * P - g - Q) := by rw [h']
    lin_int [p, q, P, Q, g, d, b] [] [k]

/-- A power lies above its tangent. -/
theorem tangent {X Y : Int} (hX : 0 ≤ X) (hY : 0 ≤ Y) : ∀ i : Nat,
    Y ^ (i + 1) + (i + 1 : Int) * Y ^ i * (X - Y) ≤ X ^ (i + 1)
  | 0 => by
    rw [Int.pow_zero, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.pow_zero]
    have : ((0 : Nat) : Int) = 0 := rfl
    rw [this]; lin_int [X, Y] [] []
  | i + 1 => by
    have h := Int.mul_le_mul_of_nonneg_left (tangent hX hY i) hX
    have s : 0 ≤ (i + 1 : Int) * Y ^ i * ((X - Y) * (X - Y)) := by
      apply Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg (i + 1)) (Int.pow_nonneg hY))
      cases Int.le_total 0 (X - Y) with
      | inl z => exact Int.mul_nonneg z z
      | inr z => exact Int.mul_nonneg_of_nonpos_of_nonpos z z
    simp only [Int.pow_succ, Int.natCast_add, Int.natCast_one] at *
    generalize Y ^ i = P at *; generalize X ^ i = Q at *; generalize (i : Int) = c at *
    lin_int [X, Y, P, Q, c] [] [h, s]

theorem tangent_sum {X Y w : Int} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hw : 0 ≤ w) : ∀ B,
    G B Y w + G' B Y w * (X - Y) ≤ G B X w
  | 0 => by simp only [G, G']; lin_int [X, Y] [] []
  | B + 1 => by
    have h := Int.mul_le_mul_of_nonneg_left (tangent_sum hX hY hw B) hw
    have t := tangent hX hY B
    simp only [G, G']
    generalize G B Y w = a at *; generalize G' B Y w = b at *; generalize G B X w = c at *
    generalize Y ^ (B + 1) = P at *; generalize X ^ (B + 1) = Q at *; generalize Y ^ B = R at *
    generalize (B : Int) = n at *
    lin_int [X, Y, w, a, b, c, P, Q, R, n] [] [h, t]

theorem G_scale (c p q : Int) : ∀ B, G B (p * c) (q * c) = c ^ B * G B p q
  | 0 => by simp only [G, Int.mul_zero]
  | B + 1 => by
    simp only [G]
    rw [G_scale c p q B, Int.mul_pow, Int.pow_succ c]
    generalize G B p q = g; generalize p ^ (B + 1) = P; generalize c ^ B = C
    ring_int [p, q, c, g, P, C]

theorem G'_scale (c p q : Int) : ∀ B, c * G' B (p * c) (q * c) = c ^ B * G' B p q
  | 0 => by simp only [G', Int.mul_zero]
  | B + 1 => by
    have h := G'_scale c p q B
    simp only [G']
    rw [Int.mul_pow, Int.pow_succ c]
    generalize G' B p q = g at *; generalize G' B (p * c) (q * c) = d at *
    generalize p ^ B = P; generalize c ^ B = C at *; generalize (B : Int) = n
    have k : q * c * (c * d) = q * c * (C * g) := by rw [h]
    lin_int [p, q, c, g, d, P, C, n] [] [k]

/-- **Every slope up to the critical point is a lower bound for the whole minimum.**
If `H(u/v) ≤ 0` then `g'(u/v) ≤ g(x)/(x-1)` for each `x = p/q > 1`. -/
theorem price_lower {B : Nat} {u v p q : Int} (hu : 0 < u) (hv : 0 < v) (hq : 0 < q) (hp : q < p)
    (hH : H B u v ≤ 0) : v * G' B u v * (q ^ B * (p - q)) ≤ v ^ B * (q * G B p q) := by
  have t := tangent_sum (X := p * v) (Y := u * q) (w := v * q) (B := B)
    (Int.mul_nonneg (Int.le_of_lt (Int.lt_trans hq hp)) (Int.le_of_lt hv))
    (Int.mul_nonneg (Int.le_of_lt hu) (Int.le_of_lt hq)) (Int.mul_nonneg (Int.le_of_lt hv) (Int.le_of_lt hq))
  have e1 : G B (p * v) (v * q) = v ^ B * G B p q := by rw [Int.mul_comm v q]; exact G_scale v p q B
  have e2 := G_scale q u v B
  have e3 := G'_scale q u v B
  have s := slope u v B
  rw [e1, e2] at t
  have t' := Int.mul_le_mul_of_nonneg_left t (Int.le_of_lt hq)
  have z : 0 ≤ q * q ^ B * (-(H B u v)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hq) (Int.pow_nonneg (Int.le_of_lt hq))) (Int.neg_nonneg_of_nonpos hH)
  rw [← s] at z
  generalize G' B (u * q) (v * q) = d at *
  have k : (p * v - u * q) * (q * d) = (p * v - u * q) * (q ^ B * G' B u v) := by rw [e3]
  generalize G B p q = g at *; generalize G B u v = g0 at *; generalize G' B u v = d0 at *
  generalize v ^ B = V at *; generalize q ^ B = Q at *
  have k' : q * (d * (p * v - u * q)) = (p * v - u * q) * (Q * d0) := by rw [← k]; ring_int [p, q, u, v, d]
  have t2 : q * (Q * g0) + (p * v - u * q) * (Q * d0) ≤ q * (V * g) := by
    rw [← k', ← Int.mul_add]; exact t'
  have z2 : q * Q * ((u - v) * d0) ≤ q * (Q * g0) := by
    have : q * Q * -((u - v) * d0 - g0) = q * (Q * g0) - q * Q * ((u - v) * d0) := by
      ring_int [q, Q, u, v, d0, g0]
    rw [this] at z; exact Int.le_of_sub_nonneg z
  have g1 : v * d0 * (Q * (p - q)) = q * Q * ((u - v) * d0) + (p * v - u * q) * (Q * d0) := by
    ring_int [p, q, u, v, Q, d0]
  rw [Int.mul_left_comm V, g1]
  exact Int.le_trans (Int.add_le_add_right z2 _) t2

end Eim1.Burst
