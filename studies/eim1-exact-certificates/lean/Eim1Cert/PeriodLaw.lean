import Eim1Cert.Copying
import Eim1Cert.Lucas
/-!
# The period law, for every denominator

Let `β > 1` satisfy `β^2 = m β + 1` for a whole number `m ≥ 1`. The golden clock is `m = 1`. Each year
a time of day `y` moves to `β y - d`, where the digit `d` brings it back below one. A time
`(a + b β)/q` is kept as the pair `(a, b)`.

Init has no real numbers, and none are needed. `a + b β` is positive exactly when
`a U_k + b U_(k+1)` is positive for all large `k`, since `U_(k+1)/U_k` tends to `β` and `β` is
irrational. That is the definition of `Pos` below. Multiplying by `β` moves `k` by one.
-/
namespace Eim1.Period
open Eim1 Lucas

/-- `a U_k + b U_(k+1)`. -/
def form (m a b : Int) (k : Nat) : Int := a * U m k + b * U m (k + 1)
/-- `a + b β > 0`. -/
def Pos (m a b : Int) : Prop := ∃ K, ∀ k, K ≤ k → 0 < form m a b k
/-- `a + b β ≥ 0`. -/
def Nonneg (m a b : Int) : Prop := (a = 0 ∧ b = 0) ∨ Pos m a b

theorem U_pos {m : Int} (hm : 1 ≤ m) : ∀ k, 0 ≤ U m k ∧ 0 < U m (k + 1)
  | 0 => ⟨Int.le_refl 0, show (0 : Int) < 1 by decide⟩
  | k + 1 => by
    have ⟨h1, h2⟩ := U_pos hm k
    refine ⟨Int.le_of_lt h2, ?_⟩
    show 0 < m * U m (k + 1) + U m k
    have := Int.mul_pos (Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) hm) h2
    lin_int [U m k, m * U m (k + 1)] [] [h1, this]

theorem form_shift (m a b : Int) (k : Nat) : form m b (a + m * b) k = form m a b (k + 1) := by
  show b * U m k + (a + m * b) * U m (k + 1) = a * U m (k + 1) + b * (m * U m (k + 1) + U m k)
  ring_int [a, b, m, U m k, U m (k + 1)]

/-- `β (a + b β) = b + (a + m b) β` has the sign of `a + b β`. -/
theorem pos_shift {m a b : Int} : Pos m b (a + m * b) ↔ Pos m a b := by
  constructor
  · intro ⟨K, h⟩
    refine ⟨K + 1, fun k hk => ?_⟩
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero K)
    | succ k => rw [← form_shift]; exact h k (Nat.le_of_succ_le_succ hk)
  · intro ⟨K, h⟩
    exact ⟨K, fun k hk => by rw [form_shift]; exact h (k + 1) (Nat.le_succ_of_le hk)⟩

theorem nonneg_shift {m a b : Int} (h : Nonneg m a b) : Nonneg m b (a + m * b) := by
  cases h with
  | inl h => exact .inl ⟨h.2, by rw [h.1, h.2, Int.mul_zero]; rfl⟩
  | inr h => exact .inr (pos_shift.mpr h)

theorem nonneg_form {m a b : Int} (h : Nonneg m a b) : ∃ K, ∀ k, K ≤ k → 0 ≤ form m a b k := by
  cases h with
  | inl h => exact ⟨0, fun k _ => by unfold form; rw [h.1, h.2, Int.zero_mul, Int.zero_mul]; exact Int.le_refl 0⟩
  | inr h => obtain ⟨K, h⟩ := h; exact ⟨K, fun k hk => Int.le_of_lt (h k hk)⟩

theorem pos_of_coeffs {m a b : Int} (hm : 1 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) : Pos m a b := by
  refine ⟨1, fun k hk => ?_⟩
  cases k with
  | zero => exact absurd hk (by decide)
  | succ k =>
    have h1 := (U_pos hm k).2
    have h2 := (U_pos hm (k + 1)).2
    unfold form
    have p1 := Int.mul_nonneg ha (Int.le_of_lt h1)
    have p2 := Int.mul_nonneg hb (Int.le_of_lt h2)
    cases Int.lt_or_le 0 a with
    | inl g => have := Int.mul_pos g h1; lin_int [a * U m (k + 1), b * U m (k + 1 + 1)] [] [this, p2]
    | inr g =>
      have hb' : 0 < b := by lin_int [a, b] [] [g, h]
      have := Int.mul_pos hb' h2; lin_int [a * U m (k + 1), b * U m (k + 1 + 1)] [] [this, p1]

/-- **Every number is positive, zero or negative**, and the proof finds out which. When the two
coefficients have opposite signs, multiplying by `β` makes them smaller. -/
theorem trichotomy {m : Int} (hm : 1 ≤ m) : ∀ (N : Nat) (a b : Int), a.natAbs + b.natAbs ≤ N →
    Pos m a b ∨ (a = 0 ∧ b = 0) ∨ Pos m (-a) (-b) := by
  have mixed : ∀ (N : Nat), (∀ (a b : Int), a.natAbs + b.natAbs ≤ N →
      Pos m a b ∨ (a = 0 ∧ b = 0) ∨ Pos m (-a) (-b)) → ∀ (a b : Int), 0 < a → b < 0 →
      a.natAbs + b.natAbs ≤ N + 1 → Pos m a b ∨ (a = 0 ∧ b = 0) ∨ Pos m (-a) (-b) := by
    intro N ih a b ha hb hN
    have e : ∀ x y : Int, -x + m * -y = -(x + m * y) := fun x y => by ring_int [x, y, m]
    cases Int.lt_or_le 0 (a + m * b) with
    | inr g =>
      refine .inr (.inr (pos_shift.mp ?_))
      rw [e]
      exact pos_of_coeffs hm (by lin_int [b] [] [hb]) (by lin_int [a, m * b] [] [g])
        (by lin_int [a, m * b, b] [] [g, hb])
    | inl g =>
      have c1 : ((a.natAbs : Nat) : Int) = a := Int.natAbs_of_nonneg (Int.le_of_lt ha)
      have c2 : ((b.natAbs : Nat) : Int) = -b := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hb)
      have c3 : (((a + m * b).natAbs : Nat) : Int) = a + m * b := Int.natAbs_of_nonneg (Int.le_of_lt g)
      have k : 0 ≤ (m - 1) * -b := Int.mul_nonneg (by lin_int [m] [] [hm]) (by lin_int [b] [] [hb])
      have w := ih b (a + m * b) (by
        lin_int [a, b, m] [a.natAbs, b.natAbs, (a + m * b).natAbs, N] [c1, c2, c3, k, hN, hb])
      cases w with
      | inl w => exact .inl (pos_shift.mp w)
      | inr w => cases w with
        | inl w => exact absurd w.1 (Int.ne_of_lt hb)
        | inr w => exact .inr (.inr (pos_shift.mp (by rw [e]; exact w)))
  intro N
  induction N with
  | zero =>
    intro a b h
    have h := Nat.add_eq_zero_iff.mp (Nat.le_zero.mp h)
    exact .inr (.inl ⟨Int.natAbs_eq_zero.mp h.1, Int.natAbs_eq_zero.mp h.2⟩)
  | succ N ih =>
    intro a b h
    cases Int.lt_or_le 0 a with
    | inl ha => cases Int.lt_or_le b 0 with
      | inl hb => exact mixed N ih a b ha hb h
      | inr hb => exact .inl (pos_of_coeffs hm (Int.le_of_lt ha) hb (by lin_int [a, b] [] [ha, hb]))
    | inr ha => cases Int.lt_or_le 0 b with
      | inr hb =>
        cases Int.lt_or_le (a + b) 0 with
        | inl g => exact .inr (.inr (pos_of_coeffs hm (by lin_int [a] [] [ha]) (by lin_int [b] [] [hb]) (by lin_int [a, b] [] [g])))
        | inr g => exact .inr (.inl ⟨by lin_int [a, b] [] [ha, hb, g], by lin_int [a, b] [] [ha, hb, g]⟩)
      | inl hb =>
        cases Int.lt_or_le a 0 with
        | inr ha' => exact .inl (pos_of_coeffs hm ha' (Int.le_of_lt hb) (by lin_int [a, b] [] [ha', hb]))
        | inl ha' =>
          have w := mixed N ih (-a) (-b) (by lin_int [a] [] [ha']) (by lin_int [b] [] [hb])
            (by rw [Int.natAbs_neg, Int.natAbs_neg]; exact h)
          rw [Int.neg_neg, Int.neg_neg] at w
          cases w with
          | inl w => exact .inr (.inr w)
          | inr w => cases w with
            | inl w => exact absurd (Int.neg_eq_zero.mp w.1) (Int.ne_of_lt ha')
            | inr w => exact .inl w

/-- Contradiction from finitely many inequalities, read at one large `k`. -/
theorem pos_absurd {m : Int} (hm : 1 ≤ m) {a b : Int} (h : Pos m a b) (ha : a ≤ 0) (hb : b ≤ 0) : False := by
  obtain ⟨K, h⟩ := h
  have h := h K (Nat.le_refl K)
  have ⟨u, w⟩ := U_pos hm K
  have p1 := Int.mul_nonneg (show 0 ≤ -a by lin_int [a] [] [ha]) u
  have p2 := Int.mul_nonneg (show 0 ≤ -b by lin_int [b] [] [hb]) (Int.le_of_lt w)
  unfold form at h
  lin_int [a, b, U m K, U m (K + 1)] [] [h, p1, p2]

/-! ### The clock -/

/-- `0 ≤ (a + b β)/q < 1`. -/
def Inside (m : Int) (q : Nat) (a b : Int) : Prop := Nonneg m a b ∧ Pos m (q - a) (-b)

/-- `Run m q p ds a b`: starting from `p/q`, the clock has read the digits `ds`, newest first, one a
year, and now stands at `(a + b β)/q`. -/
inductive Run (m : Int) (q p : Nat) : List Nat → Int → Int → Prop
  | start : Run m q p [] p 0
  | year {ds a b} (d : Nat) : Run m q p ds a b → Inside m q (b - d * q) (a + m * b) →
      Run m q p (d :: ds) (b - d * q) (a + m * b)

theorem run_inside {m : Int} (hm : 1 ≤ m) {q p : Nat} (hp : p < q) {ds a b} (h : Run m q p ds a b) : Inside m q a b := by
  cases h with
  | start =>
    refine ⟨?_, pos_of_coeffs hm (by lin_int [] [p, q] [hp]) (by decide) (by lin_int [] [p, q] [hp])⟩
    cases Nat.eq_zero_or_pos p with
    | inl e => exact .inl ⟨by rw [e]; rfl, rfl⟩
    | inr e => exact .inr (pos_of_coeffs hm (Int.natCast_nonneg p) (Int.le_refl 0) (by lin_int [] [p] [e]))
  | year d _ h => exact h

/-- Digits are at most `m`. -/
theorem digit_le {m : Int} (hm : 1 ≤ m) {q : Nat} {a b : Int} {d : Nat} (h : Pos m (q - a) (-b))
    (g : Nonneg m (b - d * q) (a + m * b)) : (d : Int) ≤ m := by
  cases Int.lt_or_le m d with
  | inr k => exact k
  | inl k =>
    obtain ⟨K, h⟩ := h; obtain ⟨J, g⟩ := nonneg_form g
    have h := h (K + J + 1 + 1) (Nat.le_trans (Nat.le_add_right K J) (Nat.le_add_right _ 2))
    have g := g (K + J + 1) (Nat.le_succ_of_le (Nat.le_add_left J K))
    rw [← form_shift] at h
    unfold form at h g
    have ⟨t, u⟩ := U_pos hm (K + J)
    have ew : U m (K + J + 1 + 1) = m * U m (K + J + 1) + U m (K + J) := rfl
    rw [ew] at h g
    -- `U (k+1) ≥ U k`
    have step : 0 ≤ U m (K + J + 1) - U m (K + J) := by
      cases K + J with
      | zero => exact show (0 : Int) ≤ 1 - 0 by decide
      | succ i =>
        have ⟨t, u⟩ := U_pos hm i
        show 0 ≤ (m * U m (i + 1) + U m i) - U m (i + 1)
        have := Int.mul_nonneg (show 0 ≤ m - 1 by lin_int [m] [] [hm]) (Int.le_of_lt u)
        lin_int [m, U m (i + 1), U m i] [] [this, t]
    have q0 : (0 : Int) ≤ q := Int.natCast_nonneg q
    have p1 := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ (d : Int) - m - 1 by lin_int [m] [d] [k]) q0) (Int.le_of_lt u)
    have p2 := Int.mul_nonneg q0 step
    exfalso
    lin_int [a, b, m, U m (K + J), U m (K + J + 1)] [d, q] [h, g, p1, p2]

/-- **The clock never stops.** Some digit always leads on. -/
theorem next {m : Int} (hm : 1 ≤ m) {q : Nat} {a b : Int} (h : Inside m q a b) :
    ∃ d : Nat, Inside m q (b - d * q) (a + m * b) := by
  have search : ∀ n : Nat, (∃ d : Nat, Inside m q (b - d * q) (a + m * b)) ∨ Nonneg m (b - n * q) (a + m * b) := by
    intro n
    induction n with
    | zero =>
      refine .inr ?_
      have e : b - ((0 : Nat) : Int) * q = b := by show b - 0 * (q : Int) = b; rw [Int.zero_mul, Int.sub_zero]
      rw [e]; exact nonneg_shift h.1
    | succ n ih =>
      cases ih with
      | inl g => exact .inl g
      | inr g =>
        have e : b - ((n + 1 : Nat) : Int) * q = -(q - (b - n * q)) := by ring_int [b, (n : Int), (q : Int)]
        cases trichotomy hm _ (q - (b - n * q)) (-(a + m * b)) (Nat.le_refl _) with
        | inl w => exact .inl ⟨n, g, w⟩
        | inr w =>
          refine .inr ?_
          rw [e]
          cases w with
          | inl w => exact .inl ⟨by rw [w.1]; rfl, Int.neg_eq_zero.mp w.2⟩
          | inr w => rw [Int.neg_neg] at w; exact .inr w
  cases search (m.natAbs + 1) with
  | inl g => exact g
  | inr g =>
    have := digit_le hm h.2 g
    have e : ((m.natAbs : Nat) : Int) = m := Int.natAbs_of_nonneg (by lin_int [m] [] [hm])
    exfalso; lin_int [m] [m.natAbs] [this, e]

theorem run_exists {m : Int} (hm : 1 ≤ m) {q p : Nat} (hp : p < q) : ∀ n, ∃ ds a b, ds.length = n ∧ Run m q p ds a b
  | 0 => ⟨[], p, 0, rfl, .start⟩
  | n + 1 => by
    obtain ⟨ds, a, b, hl, h⟩ := run_exists hm hp n
    obtain ⟨d, hd⟩ := next hm (run_inside hm hp h)
    exact ⟨d :: ds, _, _, by rw [List.length_cons, hl], .year d h hd⟩

/-- Only one digit leads on. -/
theorem digit_unique {m : Int} (hm : 1 ≤ m) {q : Nat} {a b : Int} {d e : Nat} (h : Inside m q (b - d * q) a)
    (g : Inside m q (b - e * q) a) : d = e := by
  have key : ∀ d e : Nat, Inside m q (b - d * q) a → Inside m q (b - e * q) a → ¬ d < e := by
    intro d e h g k
    obtain ⟨K, h⟩ := h.2; obtain ⟨J, g⟩ := nonneg_form g.1
    have h := h (K + J) (Nat.le_add_right K J)
    have g := g (K + J) (Nat.le_add_left J K)
    unfold form at h g
    have p := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ (e : Int) - d - 1 by lin_int [] [d, e] [k]) (Int.natCast_nonneg q)) (U_pos hm (K + J)).1
    lin_int [a, b, U m (K + J), U m (K + J + 1)] [d, e, q] [h, g, p]
  exact Nat.le_antisymm (Nat.not_lt.mp (key e d g h)) (Nat.not_lt.mp (key d e h g))

/-- The digits and the place after `n` years are determined. -/
theorem run_unique {m : Int} (hm : 1 ≤ m) {q p : Nat} {ds a b} (h : Run m q p ds a b) :
    ∀ {ds' a' b'}, Run m q p ds' a' b' → ds'.length = ds.length → ds' = ds ∧ a' = a ∧ b' = b := by
  induction h with
  | start => intro ds' a' b' h' hl; cases h' with
    | start => exact ⟨rfl, rfl, rfl⟩
    | year d _ _ => cases hl
  | year d h hi ih => intro ds' a' b' h' hl; cases h' with
    | start => cases hl
    | year d' g gi =>
      obtain ⟨e1, e2, e3⟩ := ih g (Nat.succ.inj hl)
      subst e1; subst e2; subst e3
      have e := digit_unique hm hi gi
      subst e; exact ⟨rfl, rfl, rfl⟩

/-! ### The twin

The conjugate of `a + b β` is `(a + m b) - b β`. It stays between `-β` and 1. -/

def Twin (m : Int) (q : Nat) (a b : Int) : Prop := Pos m (a + m * b) (q - b) ∧ Pos m (q - (a + m * b)) b

theorem pos_more {m a b c : Int} (hm : 1 ≤ m) (h : Pos m a b) (hc : 0 ≤ c) : Pos m a (b + c) := by
  obtain ⟨K, h⟩ := h
  refine ⟨K, fun k hk => ?_⟩
  have h := h k hk
  have p := Int.mul_nonneg hc (Int.le_of_lt (U_pos hm k).2)
  unfold form at h ⊢
  lin_int [a, b, c, U m k, U m (k + 1)] [] [h, p]

theorem run_twin {m : Int} (hm : 1 ≤ m) {q p : Nat} (hp : p < q) {ds a b} (h : Run m q p ds a b) : Twin m q a b := by
  induction h with
  | start =>
    have e : (p : Int) + m * 0 = p := by rw [Int.mul_zero, Int.add_zero]
    unfold Twin; rw [e, Int.sub_zero]
    exact ⟨pos_of_coeffs hm (Int.natCast_nonneg p) (Int.natCast_nonneg q) (by lin_int [] [p, q] [hp]),
      pos_of_coeffs hm (by lin_int [] [p, q] [hp]) (Int.le_refl 0) (by lin_int [] [p, q] [hp])⟩
  | @year ds a b d h hi ih =>
    have hd := digit_le hm (run_inside hm hp h).2 hi.1
    have q0 : (0 : Int) ≤ q := Int.natCast_nonneg q
    constructor
    · refine pos_shift.mp ?_
      have := pos_more hm ih.2 (Int.mul_nonneg (show 0 ≤ m - d by lin_int [m] [d] [hd]) q0)
      have e : b + (m - d) * q = b - d * q + m * (a + m * b) + m * (q - (a + m * b)) := by
        ring_int [a, b, m, (d : Int), (q : Int)]
      rw [← e]; exact this
    · refine pos_shift.mp ?_
      have := pos_more hm ih.1 (Int.mul_nonneg (Int.natCast_nonneg d) q0)
      have e : q - b + d * q = q - (b - d * q + m * (a + m * b)) + m * (a + m * b) := by
        ring_int [a, b, m, (d : Int), (q : Int)]
      rw [← e]; exact this

/-! ### Coming home -/

/-- After `n` years the clock stands at `β^n p/q` up to a whole element. -/
theorem run_mod {m : Int} {q p : Nat} {ds a b} (h : Run m q p ds a b) :
    ∃ e f : Int, a = p * (powB m ds.length).1 + q * e ∧ b = p * (powB m ds.length).2 + q * f := by
  induction h with
  | start => exact ⟨0, 0, by show (p : Int) = p * 1 + q * 0; ring_int [(p : Int), (q : Int)], by show (0 : Int) = p * 0 + q * 0; ring_int [(p : Int), (q : Int)]⟩
  | @year ds a b d h hi ih =>
    obtain ⟨e, f, h1, h2⟩ := ih
    refine ⟨f - d, e + m * f, ?_, ?_⟩
    · show b - d * q = p * (powB m ds.length).2 + q * (f - d)
      rw [h2]; ring_int [(p : Int), (q : Int), (d : Int), f, (powB m ds.length).2]
    · show a + m * b = p * ((powB m ds.length).1 + m * (powB m ds.length).2) + q * (e + m * f)
      rw [h1, h2]; ring_int [(p : Int), (q : Int), m, e, f, (powB m ds.length).1, (powB m ds.length).2]

/-- **No way past home.** If a year ends at a whole element away from `p/q`, it ends at `p/q`. -/
theorem home_of_whole {m : Int} (hm : 1 ≤ m) {q p : Nat} (hp : p < q) {d : Nat} {ds a b}
    (h : Run m q p (d :: ds) a b) {A B : Int} (ha : a = p + q * A) (hb : b = q * B) : a = p ∧ b = 0 := by
  have hi := run_inside hm hp h
  have ht := run_twin hm hp h
  have q1 : (1 : Int) ≤ q := by lin_int [] [p, q] [hp]
  have q0 : (0 : Int) ≤ q := Int.natCast_nonneg q
  have zero : B = 0 → a = p ∧ b = 0 := by
    intro e
    have hb : b = 0 := by rw [hb, e, Int.mul_zero]
    subst hb
    refine ⟨?_, rfl⟩
    have a0 : 0 ≤ a := by
      cases Int.lt_or_le a 0 with
      | inr g => exact g
      | inl g => cases hi.1 with
        | inl w => rw [w.1]; exact Int.le_refl 0
        | inr w => exact (pos_absurd hm w (Int.le_of_lt g) (Int.le_refl 0)).elim
    have a1 : a < q := by
      cases Int.lt_or_le a q with
      | inl g => exact g
      | inr g => exact (pos_absurd hm hi.2 (by lin_int [a] [q] [g]) (by decide)).elim
    have : A = 0 := by
      cases Int.lt_or_le A 0 with
      | inl g =>
        have := Int.mul_nonneg q0 (show 0 ≤ -A - 1 by lin_int [A] [] [g])
        exfalso; lin_int [a, A] [p, q] [ha, a0, this, hp]
      | inr g => cases Int.lt_or_le 0 A with
        | inl g' =>
          have := Int.mul_nonneg q0 (show 0 ≤ A - 1 by lin_int [A] [] [g'])
          exfalso; lin_int [a, A] [p, q] [ha, a1, this, hp]
        | inr g' => exact Int.le_antisymm g' g
    rw [ha, this, Int.mul_zero, Int.add_zero]
  -- all bounds, read at one large `k`
  obtain ⟨K1, h1⟩ := nonneg_form hi.1
  obtain ⟨K2, h2⟩ := hi.2
  obtain ⟨K3, h3⟩ := ht.1
  obtain ⟨K4, h4⟩ := ht.2
  have h1 := h1 (K1 + K2 + (K3 + K4) + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have h2 := h2 (K1 + K2 + (K3 + K4) + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
  have h3 := h3 (K1 + K2 + (K3 + K4) + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)))
  have h4 := h4 (K1 + K2 + (K3 + K4) + 1) (Nat.le_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)))
  revert h1 h2 h3 h4
  generalize K1 + K2 + (K3 + K4) = k
  intro h1 h2 h3 h4
  have ⟨t0, u0⟩ := U_pos hm k
  unfold form at h1 h2 h3 h4
  have ew : U m (k + 1 + 1) = m * U m (k + 1) + U m k := rfl
  rw [ew, ha, hb] at h1 h2 h3 h4
  revert t0 u0 h1 h2 h3 h4
  generalize U m k = t; generalize U m (k + 1) = u
  intro h1 h2 h3 h4 t0 u0
  have u0' := Int.le_of_lt u0
  have m1 : 0 ≤ m - 1 := by lin_int [m] [] [hm]
  have s1 := Int.mul_nonneg q0 (Int.mul_nonneg m1 u0')
  have s2 := Int.mul_nonneg q0 t0
  have s3 := Int.mul_nonneg q0 (Int.mul_nonneg (show 0 ≤ m by lin_int [m] [] [hm]) u0')
  cases Int.lt_or_le B 0 with
  | inl g =>
    have j := show 0 ≤ -B - 1 by lin_int [B] [] [g]
    have r1 := Int.mul_nonneg j s3
    have r2 := Int.mul_nonneg j s2
    exfalso; lin_int [m, A, B, t, u] [p, q] [h1, h4, s1, s2, r1, r2]
  | inr g => cases Int.lt_or_le 1 B with
    | inl g' =>
      have j := show 0 ≤ B - 2 by lin_int [B] [] [g']
      have r1 := Int.mul_nonneg j s3
      have r2 := Int.mul_nonneg j s2
      exfalso; lin_int [m, A, B, t, u] [p, q] [h2, h3, s1, s2, r1, r2]
    | inr g' => cases Int.lt_or_le 0 B with
      | inr g'' => exact zero (Int.le_antisymm g'' g)
      | inl g'' =>
        have B1 : B = 1 := Int.le_antisymm g' g''
        subst B1
        have pu := Int.mul_nonneg (Int.natCast_nonneg p) u0'
        have pq := Int.mul_nonneg (show 0 ≤ (q : Int) - p - 1 by lin_int [] [p, q] [hp]) u0'
        have Am : A = -m := by
          cases Int.lt_or_le A (-m) with
          | inl w =>
            have r := Int.mul_nonneg (Int.mul_nonneg q0 (show 0 ≤ -m - A - 1 by lin_int [A, m] [] [w])) u0'
            exfalso; lin_int [m, A, t, u] [p, q] [h3, r, pq, u0]
          | inr w => cases Int.lt_or_le (-m) A with
            | inr w' => exact Int.le_antisymm w' w
            | inl w' =>
              have r := Int.mul_nonneg (Int.mul_nonneg q0 (show 0 ≤ A + m - 1 by lin_int [A, m] [] [w'])) u0'
              exfalso; lin_int [m, A, t, u] [p, q] [h2, r, pu, s2]
        subst Am
        exfalso
        -- the last digit
        generalize hds : d :: ds = es at h
        cases h with
        | start => cases hds
        | @year ds' a0 b0 d' h0 hi0 =>
          have ei := run_inside hm hp h0
          have et := run_twin hm hp h0
          have dm := digit_le hm ei.2 hi0.1
          cases Int.lt_or_le d' m with
          | inr w =>
            have ed : (d' : Int) = m := Int.le_antisymm dm w
            rw [ed] at ha
            exact pos_absurd hm (pos_shift.mpr ei.2) (by lin_int [b0, m] [p, q] [ha])
              (by lin_int [a0, b0, m] [q] [hb])
          | inl w =>
            have r := Int.mul_nonneg q0 (show 0 ≤ m - d' - 1 by lin_int [m] [d'] [w])
            exact pos_absurd hm et.2 (by lin_int [a0, b0, m] [q] [hb])
              (by lin_int [b0, m] [d', p, q] [ha, r, hp])

/-- A common divisor of two multiples of `x` divides the gcd times `x`. -/
theorem dvd_gcd_mul {d x : Nat} : ∀ a b : Nat, d ∣ a * x → d ∣ b * x → d ∣ Nat.gcd a b * x := by
  intro a
  induction a using strong with
  | h a ih =>
    intro b ha hb
    cases Nat.eq_zero_or_pos a with
    | inl h => rw [h, Nat.gcd_zero_left]; exact hb
    | inr h =>
      rw [Nat.gcd_rec]
      refine ih (b % a) (Nat.mod_lt b h) a ?_ ha
      have e : b * x = b / a * (a * x) + b % a * x := by
        rw [← Nat.mul_assoc, ← Nat.add_mul, Nat.mul_comm (b / a) a, Nat.div_add_mod]
      rw [e] at hb
      exact (Nat.dvd_add_iff_right (Nat.dvd_trans ha (Nat.dvd_mul_left _ _))).mpr hb

theorem cancel {p q : Nat} (hc : Nat.gcd p q = 1) {x : Int} (h : (q : Int) ∣ p * x) : (q : Int) ∣ x := by
  refine dvd_abs.mp ?_
  have h1 := dvd_abs.mpr h
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have := dvd_gcd_mul p q h1 (Nat.dvd_mul_right q _)
  rw [hc, Nat.one_mul] at this
  exact this

/-- The second half needs no lowest terms. -/
theorem home_of_divides {m : Int} (hm : 1 ≤ m) {q p : Nat} (hp : p < q) {ds a b} (h : Run m q p ds a b)
    (hn : 1 ≤ ds.length) (w : (q : Int) ∣ (powB m ds.length).2 ∧ (q : Int) ∣ (powB m ds.length).1 - 1) :
    a = p ∧ b = 0 := by
  obtain ⟨e, f, h1, h2⟩ := run_mod h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := w
  cases ds with
  | nil => exact absurd hn (by decide)
  | cons d ds =>
    refine home_of_whole hm hp h (A := p * y + e) (B := p * x + f) ?_ ?_
    · have hy : (powB m (d :: ds).length).1 = 1 + q * y := by
        lin_int [(powB m (d :: ds).length).1, y] [q] [hy]
      rw [h1, hy]; ring_int [(p : Int), (q : Int), y, e]
    · rw [h2, hx]; ring_int [(p : Int), (q : Int), x, f]

/-- **The period law.** Let `p/q` be in lowest terms with `0 ≤ p < q`. For every `m ≥ 1` and every age
`n ≥ 1`, the clock stands at `p/q` after `n` years exactly when `q` divides the return grid `g_n`. -/
theorem period_law {m : Int} (hm : 1 ≤ m) {q p : Nat} (hp : p < q) (hc : Nat.gcd p q = 1) {ds a b}
    (h : Run m q p ds a b) (hn : 1 ≤ ds.length) : (a = p ∧ b = 0) ↔ q ∣ closed m ds.length := by
  rw [← home_iff m ds.length q hn]
  obtain ⟨e, f, h1, h2⟩ := run_mod h
  constructor
  · intro ⟨ea, eb⟩
    refine ⟨cancel hc ⟨-f, ?_⟩, cancel hc ⟨-e, ?_⟩⟩
    · lin_int [a, b, f, (powB m ds.length).2] [p, q] [h2, eb]
    · lin_int [a, b, e, (powB m ds.length).1] [p, q] [h1, ea]
  · intro w
    exact home_of_divides hm hp h hn w

/-- A return always falls at the end of a letter: the last digit is not the `m` that opens the
two-year letter `m 0`. -/
theorem home_ends_letter {m : Int} (hm : 1 ≤ m) {q p : Nat} (hp : p < q) {d ds} (h : Run m q p (d :: ds) p 0) :
    (d : Int) < m := by
  generalize hds : d :: ds = es at h
  generalize ha : (p : Int) = a at h
  generalize hb : (0 : Int) = b at h
  cases h with
  | start => cases hds
  | @year ds' a0 b0 d' h0 hi0 =>
    obtain ⟨e1, e2⟩ := List.cons.inj hds
    subst e1
    cases Int.lt_or_le d m with
    | inl g => exact g
    | inr g =>
      have et := run_twin hm hp h0
      have r := Int.mul_nonneg (Int.natCast_nonneg q) (show 0 ≤ (d : Int) - 1 by lin_int [m] [d] [g, hm])
      exact (pos_absurd hm et.1 (by lin_int [a0, b0, m] [] [hb]) (by lin_int [b0] [p, d, q] [ha, r])).elim

/-- After the digit `m` the next digit is 0, so the letters are `0, ..., m-1` and `m 0`. -/
theorem zero_follows {m : Int} (hm : 1 ≤ m) {q p : Nat} (hp : p < q) {d e : Nat} {ds a b}
    (h : Run m q p (e :: d :: ds) a b) (hd : (d : Int) = m) : e = 0 := by
  generalize hds : e :: d :: ds = es at h
  cases h with
  | start => cases hds
  | @year ds' a1 b1 e' h1 hi1 =>
    obtain ⟨e1, e2⟩ := List.cons.inj hds
    subst e1; subst e2
    generalize hds : d :: ds = es at h1
    cases h1 with
    | start => cases hds
    | @year ds' a0 b0 d' h0 hi0 =>
      obtain ⟨e1, e2⟩ := List.cons.inj hds
      subst e1; subst e2
      refine digit_unique hm hi1 (e := 0) ⟨?_, ?_⟩
      · have := nonneg_shift hi0.1
        have e : a0 + m * b0 - ((0 : Nat) : Int) * q = a0 + m * b0 := by
          show a0 + m * b0 - 0 * (q : Int) = _; rw [Int.zero_mul, Int.sub_zero]
        rw [e]; exact this
      · have := pos_shift.mpr (pos_shift.mpr (run_inside hm hp h0).2)
        have e1 : (q : Int) - a0 + m * -b0 = q - (a0 + m * b0 - ((0 : Nat) : Int) * q) := by
          show (q : Int) - a0 + m * -b0 = q - (a0 + m * b0 - 0 * (q : Int)); ring_int [a0, b0, m, (q : Int)]
        have e2 : -b0 + m * ((q : Int) - a0 + m * -b0) = -(b0 - d * q + m * (a0 + m * b0)) := by
          rw [hd]; ring_int [a0, b0, m, (q : Int)]
        rw [e1] at this
        rw [e1] at e2
        rw [e2] at this; exact this

/-! ### Every fraction comes home -/

theorem collision (f : Nat → Nat) : ∀ N, (∀ i j, i < N → j < N → f i = f j → i = j) ∨ ∃ i j, i < j ∧ f i = f j
  | 0 => .inl fun _ _ h => absurd h (Nat.not_lt_zero _)
  | N + 1 => by
    have look : ∀ k, (∀ i, i < k → f i ≠ f N) ∨ ∃ i, i < k ∧ f i = f N := by
      intro k
      induction k with
      | zero => exact .inl fun _ h => absurd h (Nat.not_lt_zero _)
      | succ k ih => cases ih with
        | inr h => obtain ⟨i, hi, e⟩ := h; exact .inr ⟨i, Nat.lt_succ_of_lt hi, e⟩
        | inl h => by_cases e : f k = f N
                   · exact .inr ⟨k, Nat.lt_succ_self k, e⟩
                   · refine .inl fun i hi => ?_
                     cases Nat.lt_or_ge i k with
                     | inl g => exact h i g
                     | inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) g]; exact e
    cases collision f N with
    | inr h => exact .inr h
    | inl h => cases look N with
      | inr g => obtain ⟨i, hi, e⟩ := g; exact .inr ⟨i, N, hi, e⟩
      | inl g =>
        refine .inl fun i j hi hj e => ?_
        cases Nat.lt_or_ge i N with
        | inl hi' => cases Nat.lt_or_ge j N with
          | inl hj' => exact h i j hi' hj' e
          | inr hj' => rw [Nat.le_antisymm (Nat.le_of_lt_succ hj) hj'] at e; exact absurd e (g i hi')
        | inr hi' =>
          have ei := Nat.le_antisymm (Nat.le_of_lt_succ hi) hi'
          cases Nat.lt_or_ge j N with
          | inl hj' => rw [ei] at e; exact absurd e.symm (g j hj')
          | inr hj' => rw [ei, Nat.le_antisymm (Nat.le_of_lt_succ hj) hj']

/-- Two powers of `β` that agree modulo `q` can be moved back to the start. -/
theorem slide {m : Int} {q : Nat} : ∀ i d : Nat, (q : Int) ∣ (powB m (i + d)).1 - (powB m i).1 →
    (q : Int) ∣ (powB m (i + d)).2 - (powB m i).2 → (q : Int) ∣ (powB m d).2 ∧ (q : Int) ∣ (powB m d).1 - 1
  | 0, d, h1, h2 => by
    rw [Nat.zero_add] at h1 h2
    refine ⟨?_, h1⟩
    have e : (powB m d).2 - (powB m 0).2 = (powB m d).2 := Int.sub_zero _
    rw [e] at h2; exact h2
  | i + 1, d, ⟨x, h1⟩, ⟨y, h2⟩ => by
    rw [Nat.add_right_comm] at h1 h2
    have h1 : (powB m (i + d)).2 - (powB m i).2 = q * x := h1
    have h2 : ((powB m (i + d)).1 + m * (powB m (i + d)).2) - ((powB m i).1 + m * (powB m i).2) = q * y := h2
    refine slide i d ⟨y - m * x, ?_⟩ ⟨x, h1⟩
    have e : (powB m (i + d)).1 - (powB m i).1 = (((powB m (i + d)).1 + m * (powB m (i + d)).2)
        - ((powB m i).1 + m * (powB m i).2)) - m * ((powB m (i + d)).2 - (powB m i).2) := by
      ring_int [m, (powB m (i + d)).1, (powB m (i + d)).2, (powB m i).1, (powB m i).2]
    rw [e, h1, h2]; ring_int [m, (q : Int), x, y]

theorem same_rest {q : Nat} {x y : Int} (h : (x % q).toNat = (y % q).toNat) (hq : 0 < q) : (q : Int) ∣ x - y := by
  have q0 : (q : Int) ≠ 0 := Int.ne_of_gt (Int.ofNat_lt.mpr hq)
  have e : x % q = y % q := by
    rw [← Int.toNat_of_nonneg (Int.emod_nonneg x q0), ← Int.toNat_of_nonneg (Int.emod_nonneg y q0), h]
  refine ⟨x / q - y / q, ?_⟩
  have h1 := Int.mul_ediv_add_emod x q
  have h2 := Int.mul_ediv_add_emod y q
  rw [e] at h1
  lin_int [x, y, x / q, y / q, y % q] [q] [h1, h2]

theorem two_digits {q A B C D : Nat} (hB : B < q) (hD : D < q) (h : q * A + B = q * C + D) : A = C ∧ B = D := by
  have key : ∀ {A B C D : Nat}, D < q → q * A + B = q * C + D → ¬ C < A := by
    intro A B C D hD h g
    have p : q * C + q ≤ q * A := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left q g
    exact absurd (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hD (q * C)) p) (Nat.le_add_right _ B))
      (by rw [h]; exact Nat.lt_irrefl _)
  have e : A = C := Nat.le_antisymm (Nat.not_lt.mp (key hD h)) (Nat.not_lt.mp (key hB h.symm))
  subst e
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- Some age brings every multiple of `1/q` home, and it is at most `q^2`. -/
theorem home_age (m : Int) {q : Nat} (hq : 0 < q) :
    ∃ n, 1 ≤ n ∧ (q : Int) ∣ (powB m n).2 ∧ (q : Int) ∣ (powB m n).1 - 1 := by
  let r (x : Int) : Nat := (x % q).toNat
  have r_lt (x : Int) : r x < q := by
    have q1 : (0 : Int) < q := Int.ofNat_lt.mpr hq
    have h0 := Int.emod_nonneg x (Int.ne_of_gt q1)
    have := Int.emod_lt_of_pos x q1
    rw [← Int.toNat_of_nonneg h0] at this
    exact Int.ofNat_lt.mp this
  let f (i : Nat) : Nat := q * r (powB m i).1 + r (powB m i).2
  cases collision f (q * q + 1) with
  | inl h =>
    have := Copying.pigeon (q * q) (q * q + 1) f (fun i _ => by
      have h1 := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (r_lt (powB m i).1))
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (r_lt (powB m i).2) _) h1) h
    exact absurd this (Nat.not_succ_le_self _)
  | inr h =>
    obtain ⟨i, j, hij, e⟩ := h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hij)
    have ⟨e1, e2⟩ := two_digits (r_lt _) (r_lt _) e
    rw [hd] at e1 e2
    refine ⟨d, ?_, slide i d (same_rest e1.symm hq) (same_rest e2.symm hq)⟩
    cases d with
    | zero => rw [hd] at hij; exact absurd hij (Nat.lt_irrefl i)
    | succ d => exact Nat.succ_le_succ (Nat.zero_le d)

/-- **Every fraction of the day comes home.** -/
theorem every_fraction_returns {m : Int} (hm : 1 ≤ m) {q p : Nat} (hp : p < q) :
    ∃ ds, 1 ≤ ds.length ∧ Run m q p ds p 0 := by
  obtain ⟨n, hn, w⟩ := home_age m (Nat.lt_of_le_of_lt (Nat.zero_le p) hp)
  obtain ⟨ds, a, b, hl, h⟩ := run_exists hm hp n
  rw [← hl] at w hn
  obtain ⟨ea, eb⟩ := home_of_divides hm hp h hn w
  subst ea; subst eb
  exact ⟨ds, hn, h⟩

/-- **The golden clock.** With the Fibonacci numbers `F n = U 1 n`: the time `p/q` in lowest terms is
back after `n` years exactly when `F n` and `F (n-1)` leave the remainders 0 and 1 that they had at the
start. The first such `n` is the Pisano period of `q`. -/
theorem golden_period {q p : Nat} (hp : p < q) (hc : Nat.gcd p q = 1) {ds a b} (h : Run 1 q p ds a b)
    (hn : 1 ≤ ds.length) : (a = p ∧ b = 0) ↔ (q : Int) ∣ U 1 ds.length ∧ (q : Int) ∣ U 1 (ds.length - 1) - 1 := by
  rw [period_law (by decide) hp hc h hn, ← return_grid 1 _ hn]
  exact dvd_int_gcd

/-- 19:30 is `13/16`. It is home after 24 years and at no earlier age. -/
theorem half_past_seven : (∀ {ds a b}, Run 1 16 13 ds a b → ds.length = 24 → a = 13 ∧ b = 0) ∧
    ∀ {ds a b}, Run 1 16 13 ds a b → 1 ≤ ds.length → ds.length < 24 → ¬ (a = 13 ∧ b = 0) := by
  constructor
  · intro ds a b h hl
    refine (period_law (by decide) (by decide) (by decide) h (by rw [hl]; decide)).mpr ?_
    rw [hl]; decide +kernel
  · intro ds a b h h1 h2 w
    have w := (period_law (by decide) (by decide) (by decide) h h1).mp w
    have all : ∀ n, n < 24 → 1 ≤ n → ¬ 16 ∣ closed 1 n := by decide +kernel
    exact all _ h2 h1 w

end Eim1.Period
