prelude
import Init.Data.Nat.Basic

/-!
The indices in the three sources differ. We compare their multipliers at a
common reciprocal exponent as well as the towers at a common index. No proof
evaluates an iterated exponential with a large argument.
-/

set_option autoImplicit false
namespace AlpogeOaiTowerBridge

/-! Integer arithmetic. We give the elementary power identities explicitly so
that every declaration below has an empty axiom list. -/

theorem times_assoc (x y z : Nat) : (x * y) * z = x * (y * z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ, ih, Nat.mul_succ y, Nat.mul_add]

theorem pow_sum (x a b : Nat) : x ^ (a + b) = x ^ a * x ^ b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih => rw [Nat.add_succ, Nat.pow_succ, ih, times_assoc, Nat.pow_succ x b]

theorem pow_product (x a b : Nat) : x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ, pow_sum, ih, Nat.pow_succ]

theorem power_strict {x a b : Nat} (hx : 1 < x) (h : a < b) : x ^ a < x ^ b := by
  have hp : 0 < x := Nat.lt_trans (by decide : 0 < 1) hx
  have hs := Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (n := a) hp)
  rw [Nat.mul_one] at hs
  exact Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right hp (Nat.succ_le_of_lt h))

theorem base_strict {a b n : Nat} (hab : a < b) (hn : 0 < n) : a ^ n < b ^ n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n =>
    have hb := Nat.lt_of_le_of_lt (Nat.zero_le _) hab
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.pow_le_pow_left (Nat.le_of_lt hab) n))
      (Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos hb))

theorem two_le_three_pow (m : Nat) : 2 ^ m ≤ 3 ^ m :=
  Nat.pow_le_pow_left (by decide) m

theorem mixed_strict {m n : Nat} (h : m < n) : 2 ^ m < 3 ^ n :=
  Nat.lt_of_lt_of_le (power_strict (by decide) h) (two_le_three_pow n)

theorem below_power (x : Nat) : x < 2 ^ x := by
  induction x with
  | zero => exact Nat.succ_pos 0
  | succ x ih =>
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right ih 1)
      (power_strict (by decide : 1 < 2) (Nat.lt_succ_self x))

def tower (b : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => b ^ tower b k x

theorem tower_strict {b x y : Nat} (hb : 1 < b) (k : Nat) (h : x < y) :
    tower b k x < tower b k y := by
  induction k with
  | zero => exact h
  | succ _ ih => exact power_strict hb ih

theorem tower_mono {b x y : Nat} (hb : 0 < b) (k : Nat) (h : x ≤ y) :
    tower b k x ≤ tower b k y := by
  induction k with
  | zero => exact h
  | succ _ ih => exact Nat.pow_le_pow_right hb ih

theorem height_strict (k x : Nat) : tower 2 k x < tower 2 (k + 1) x :=
  below_power (tower 2 k x)

theorem above_top (k x : Nat) : x ≤ tower 2 k x := by
  induction k with
  | zero => exact Nat.le_refl x
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (height_strict k x))

/-- The top argument is the integer ceiling in the four-storey cutoff. -/
def cutoff (m : Nat) : Nat :=
  3 ^ (2 ^ ((2 ^ ((2 ^ m) ^ 50)) ^ 3))

theorem cutoff_normal (m : Nat) :
    cutoff m = 3 ^ (2 ^ (2 ^ (2 ^ (m * 50) * 3))) := by
  unfold cutoff
  rw [← pow_product, ← pow_product]

theorem cutoff_lower (m : Nat) : tower 2 4 (m * 50) < cutoff m := by
  rw [cutoff_normal]
  have h := Nat.mul_lt_mul_of_pos_left (by decide : 1 < 3) (Nat.two_pow_pos (m * 50))
  rw [Nat.mul_one] at h
  exact mixed_strict (power_strict (by decide) (power_strict (by decide) h))

/-- Replacing the outer 3 by 4 costs one doubling. Pushing it inward
costs at most two extra bits at the top. -/
theorem cutoff_upper (m : Nat) : cutoff m ≤ tower 2 4 (m * 50 + 2) := by
  rw [cutoff_normal]
  let x := 2 ^ (m * 50)
  let y := 2 ^ (x * 3)
  have hx : 1 ≤ x := Nat.two_pow_pos _
  have hy : 1 ≤ y := Nat.two_pow_pos _
  have h₁ : x * 3 + 1 ≤ 2 ^ (m * 50 + 2) := by
    rw [pow_sum]
    exact Nat.add_le_add_left hx (x * 3)
  have h₂ : y + 1 ≤ 2 ^ (2 ^ (m * 50 + 2)) := by
    have step : y + 1 ≤ 2 ^ (x * 3 + 1) := by
      rw [Nat.pow_add_one, Nat.mul_succ, Nat.mul_one]
      exact Nat.add_le_add_left hy y
    exact Nat.le_trans step (Nat.pow_le_pow_right Nat.zero_lt_two h₁)
  have h₃ : 2 ^ y * 2 ≤ 2 ^ (2 ^ (2 ^ (m * 50 + 2))) :=
    Nat.pow_le_pow_right Nat.zero_lt_two h₂
  have h₄ : 3 ^ (2 ^ y) ≤ 2 ^ (2 ^ y * 2) := by
    rw [Nat.mul_comm, pow_product]
    exact Nat.pow_le_pow_left (by decide) _
  exact Nat.le_trans h₄ (Nat.pow_le_pow_right Nat.zero_lt_two h₃)

theorem add_times (x y n : Nat) : (x + y) * n = x * n + y * n := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm n x, Nat.mul_comm n y]

theorem absorb_offset {n : Nat} (hn : 1 ≤ n) (a b : Nat) :
    a * n + b ≤ (a + b) * n := by
  rw [add_times]
  have h := Nat.mul_le_mul_left b hn
  rw [Nat.mul_one] at h
  exact Nat.add_le_add_left h _

theorem absorb_shift {n : Nat} (hn : 1 ≤ n) (a b : Nat) :
    a * (n + b) ≤ (a + a * b) * n := by
  rw [Nat.mul_add]
  exact absorb_offset hn a _

theorem compare_tops {x m y : Nat} (h : x ≤ m * 50) (g : m * 50 + 2 ≤ y) :
    tower 2 3 x < cutoff m ∧ cutoff m < tower 2 6 y := by
  have lo := Nat.lt_of_le_of_lt (tower_mono Nat.zero_lt_two 3 h) (height_strict 3 _)
  have hi := Nat.le_trans (cutoff_upper m) (tower_mono Nat.zero_lt_two 4 g)
  exact ⟨Nat.lt_trans lo (cutoff_lower m),
    Nat.lt_of_le_of_lt hi (Nat.lt_trans (height_strict 4 y) (height_strict 5 y))⟩

theorem compare_linear_tops {n : Nat} (hn : 1 ≤ n) :
    12 * n + 90 ≤ 64000 * n * 50 := by
  rw [Nat.mul_comm _ 50, ← times_assoc]
  exact Nat.le_trans (absorb_offset hn 12 90) (Nat.mul_le_mul_right n (by decide))

theorem normalised_dominance {n : Nat} (hn : 1 ≤ n) :
    tower 2 3 (12 * n + 90) < cutoff (64000 * n) ∧
    cutoff (64000 * n) < tower 2 6 (10 ^ 15 * n) := by
  refine compare_tops (compare_linear_tops hn) ?_
  rw [Nat.mul_comm _ 50, ← times_assoc]
  exact Nat.le_trans (absorb_offset hn _ 2) (Nat.mul_le_mul_right n (by decide))

/-- With exponent increment 1/n the three top inputs are indexed by
n−1, n+2 and n+1 respectively. The last comparison concerns the numerical
constant only. The maximum in the paper is handled separately below. -/
theorem source_dominance {n : Nat} (hn : 1 ≤ n) :
    tower 2 3 (12 * (n - 1) + 90) < cutoff (64000 * (n + 2)) ∧
    cutoff (64000 * (n + 2)) < tower 2 6 (10 ^ 15 * (n + 1)) := by
  refine compare_tops ?_ ?_
  next =>
    have top := Nat.add_le_add_right (Nat.mul_le_mul_left 12 (Nat.sub_le n 1)) 90
    exact Nat.le_trans (Nat.le_trans top (compare_linear_tops hn))
      (Nat.mul_le_mul_right 50 (Nat.mul_le_mul_left 64000 (Nat.le_add_right _ _)))
  next =>
    rw [Nat.mul_comm _ 50, ← times_assoc]
    have h := Nat.add_le_add_right (absorb_shift hn (50 * 64000) 2) 2
    exact Nat.le_trans (Nat.le_trans h (absorb_offset hn _ 2))
      (Nat.mul_le_mul (by decide) (Nat.le_succ n))

/-- An exact lower bound on two binary logarithms by exponent clearing. -/
def doubleLogAtLeast (v x : Nat) : Prop := 2 ^ (2 ^ x) ≤ v

theorem double_log_floor (k a : Nat) :
    doubleLogAtLeast (tower 2 (k + 2) a) (tower 2 k a) := Nat.le_refl _

theorem log_lower {p x : Nat} (hx : p < x) (k : Nat) :
    doubleLogAtLeast (tower 2 (k + 3) x) (2 ^ p + 1) := by
  have h : 2 ^ p < tower 2 (k + 1) x :=
    power_strict Nat.one_lt_two (Nat.lt_of_lt_of_le hx (above_top k x))
  exact tower_mono Nat.zero_lt_two 2 (Nat.succ_le_of_lt h)

theorem word_limit {x : Nat} (hx : 64 < x) (k : Nat) :
    doubleLogAtLeast (tower 2 (k + 3) x) (2 ^ 64 + 1) := log_lower hx k

theorem cutoff_word_limit {m : Nat} (hm : 2 ≤ m) :
    doubleLogAtLeast (cutoff m) (2 ^ 64 + 1) := by
  have h := Nat.lt_of_lt_of_le (by decide : 64 < 2 * 50) (Nat.mul_le_mul_right 50 hm)
  exact Nat.le_trans (word_limit h 1) (Nat.le_of_lt (cutoff_lower _))

/-! Passing from a multiplier to a maximum. The saving is halved first.
The following implications take the cleared multiplier inequality as input. -/

theorem cancel_power {x y n : Nat} (hn : 0 < n) (h : x ^ n ≤ y ^ n) : x ≤ y := by
  exact Nat.le_of_not_lt (fun hy => Nat.not_le_of_gt (base_strict hy hn) h)

theorem swap_power (x a b : Nat) : (x ^ a) ^ b = (x ^ b) ^ a := by
  rw [← pow_product, Nat.mul_comm, pow_product]

theorem small_radical {K r c d : Nat} (hd : 0 < d)
    (h : c ^ d ≤ K ^ d * r ^ (d + 1)) (hr : r ≤ K ^ d) : c ≤ K ^ (d + 2) := by
  apply cancel_power hd
  have e := Nat.mul_le_mul_left (K ^ d) (Nat.pow_le_pow_left hr (d + 1))
  rw [Nat.mul_comm (K ^ d) ((K ^ d) ^ (d + 1)), ← Nat.pow_add_one, swap_power] at e
  exact Nat.le_trans h e

theorem square_exponent (x n : Nat) : x ^ (2 * n) = (x ^ n) ^ 2 := by
  rw [Nat.mul_comm, pow_product]

theorem large_radical {K r c n : Nat}
    (h : c ^ (2 * n) ≤ K ^ (2 * n) * r ^ (2 * n + 1)) (hr : K ^ (2 * n) ≤ r) :
    c ^ n ≤ r ^ (n + 1) := by
  have step := Nat.le_trans h (Nat.mul_le_mul_right _ hr)
  rw [Nat.mul_comm r, ← Nat.pow_add_one, ← Nat.mul_add_one 2 n, square_exponent,
    square_exponent] at step
  exact cancel_power Nat.zero_lt_two step

theorem half_increment {K r c n : Nat} (hn : 1 ≤ n)
    (h : c ^ (2 * n) ≤ K ^ (2 * n) * r ^ (2 * n + 1)) :
    c ≤ K ^ (2 * n + 2) ∨ c ^ n ≤ r ^ (n + 1) := by
  cases Nat.le_total r (K ^ (2 * n)) with
  | inl hr => exact Or.inl (small_radical (Nat.mul_pos Nat.zero_lt_two hn) h hr)
  | inr hr => exact Or.inr (large_radical h hr)

theorem doubled_power (v : Nat) : 2 ^ v + 2 ^ v ≤ 2 ^ (2 ^ v) := by
  have step := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_le_of_lt (below_power v))
  rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_one] at step
  exact step

theorem absorb_power {e K x : Nat} (hK : K ≤ tower 2 4 x) (he : e ≤ x) :
    K ^ e ≤ tower 2 5 x := by
  let z := tower 2 3 x
  have hz : e ≤ z := Nat.le_trans he (above_top 3 x)
  have hsq : z * z ≤ 2 ^ z := by
    have h := Nat.pow_le_pow_right Nat.zero_lt_two (doubled_power (tower 2 1 x))
    rw [pow_sum] at h
    exact h
  have hmul := Nat.le_trans (Nat.mul_le_mul_left z hz) hsq
  have hp := Nat.pow_le_pow_right Nat.zero_lt_two hmul
  rw [pow_product] at hp
  exact Nat.le_trans (Nat.pow_le_pow_left hK e) hp

theorem half_cutoff {n : Nat} (hn : 1 ≤ n) :
    cutoff (64000 * (2 * n + 2)) ^ (2 * n + 2) < tower 2 6 (10 ^ 15 * (n + 1)) := by
  have h : 2 * n + 2 ≤ 10 ^ 15 * (n + 1) :=
    Nat.le_trans (absorb_offset hn 2 2) (Nat.mul_le_mul (by decide) (Nat.le_succ n))
  have g : 64000 * (2 * n + 2) * 50 + 2 ≤ 10 ^ 15 * (n + 1) := by
    rw [Nat.mul_comm _ 50, ← times_assoc]
    have offset := Nat.mul_le_mul_left (50 * 64000) (absorb_offset hn 2 2)
    rw [← times_assoc] at offset
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_right offset 2) (absorb_offset hn _ 2))
      (Nat.mul_le_mul (by decide) (Nat.le_succ n))
  have bound := Nat.le_trans (cutoff_upper _) (tower_mono Nat.zero_lt_two 4 g)
  exact Nat.lt_of_le_of_lt (absorb_power bound h) (height_strict 5 _)

theorem paper_maximum {r c n : Nat} (hn : 1 ≤ n)
    (h : c ^ (2 * n) ≤ cutoff (64000 * (2 * n + 2)) ^ (2 * n) * r ^ (2 * n + 1)) :
    c ≤ tower 2 6 (10 ^ 15 * (n + 1)) ∨ c ^ n ≤ r ^ (n + 1) := by
  cases half_increment hn h with
  | inl hc => exact Or.inl (Nat.le_trans hc (Nat.le_of_lt (half_cutoff hn)))
  | inr hr => exact Or.inr hr

/-! The cell used by the symbolic comparator has width one after two
binary logarithms. Distinct cells take precedence over the outer base. -/

theorem cell_bounds {b : Nat} (x : Nat) (hb : 2 ≤ b) (hb' : b ≤ 3) :
    2 ^ (2 ^ x) ≤ b ^ (2 ^ x) ∧ b ^ (2 ^ x) < 2 ^ (2 ^ (x + 1)) := by
  have h := base_strict (Nat.lt_of_le_of_lt hb' (by decide : 3 < 2 ^ 2)) (Nat.two_pow_pos x)
  rw [← pow_product, Nat.mul_comm 2 (2 ^ x), ← Nat.pow_add_one] at h
  exact ⟨Nat.pow_le_pow_left hb _, h⟩

theorem cell_strict {a b x y : Nat} (ha : 2 ≤ a) (ha' : a ≤ 3)
    (hb : 2 ≤ b) (hb' : b ≤ 3) (h : x < y) : a ^ (2 ^ x) < b ^ (2 ^ y) :=
  Nat.lt_of_lt_of_le (cell_bounds x ha ha').2
    (Nat.le_trans (tower_mono Nat.zero_lt_two 2 (Nat.succ_le_of_lt h))
      (cell_bounds y hb hb').1)

/-! Strength is implication on a common domain. Antisymmetry is stated up
to pointwise equivalence. The strict witnesses for numerical envelopes live
in the space of all values, with no primality constraints. -/

def entails {α : Type} (P Q : α → Prop) : Prop := ∀ a, P a → Q a

def stronger {α : Type} (P Q : α → Prop) : Prop :=
  entails P Q ∧ Exists (fun a => Q a ∧ ¬ P a)

theorem entails_refl {α : Type} (P : α → Prop) : entails P P := fun _ h => h

theorem entails_trans {α : Type} {P Q R : α → Prop} (pq : entails P Q) (qr : entails Q R) :
    entails P R := fun a h => qr a (pq a h)

theorem entails_antisymm {α : Type} {P Q : α → Prop} (pq : entails P Q)
    (qp : entails Q P) : ∀ a, P a ↔ Q a := fun a => ⟨pq a, qp a⟩

theorem stronger_trans {α : Type} {P Q R : α → Prop} (pq : stronger P Q)
    (qr : stronger Q R) : stronger P R := by
  cases pq.2 with
  | intro a h =>
    exact ⟨entails_trans pq.1 qr.1, a, qr.1 a h.1, h.2⟩

theorem stronger_asymm {α : Type} {P Q : α → Prop} (pq : stronger P Q) :
    ¬ entails Q P := by
  intro qp
  cases pq.2 with
  | intro a h => exact h.2 (qp a h.1)

def envelope (K v : Nat) : Prop := v ≤ K

theorem inverse_strength {k m : Nat} : stronger (envelope k) (envelope m) ↔ k < m := by
  constructor
  next =>
    intro h
    exact Nat.lt_of_not_ge (fun hm => stronger_asymm h (fun _ he => Nat.le_trans he hm))
  next =>
    intro h
    exact ⟨fun _ he => Nat.le_trans he (Nat.le_of_lt h), m, Nat.le_refl m, Nat.not_le_of_gt h⟩

theorem source_strength {n : Nat} (hn : 1 ≤ n) :
    stronger (envelope (tower 2 3 (12 * (n - 1) + 90)))
      (envelope (cutoff (64000 * (n + 2)))) ∧
    stronger (envelope (cutoff (64000 * (n + 2))))
      (envelope (tower 2 6 (10 ^ 15 * (n + 1)))) :=
  ⟨inverse_strength.mpr (source_dominance hn).1, inverse_strength.mpr (source_dominance hn).2⟩

theorem multiplier_transfer {n c r : Nat} (hn : 1 ≤ n)
    (h : c ^ n ≤ tower 2 3 (12 * (n - 1) + 90) ^ n * r ^ (n + 1)) :
    c ^ n ≤ cutoff (64000 * (n + 2)) ^ n * r ^ (n + 1) :=
  Nat.le_trans h (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.le_of_lt (source_dominance hn).1) n))

theorem three_to_paper {n c r : Nat} (hn : 1 ≤ n)
    (h : c ^ (2 * n) ≤ tower 2 3 (12 * (2 * n - 1) + 90) ^ (2 * n) * r ^ (2 * n + 1)) :
    c ≤ tower 2 6 (10 ^ 15 * (n + 1)) ∨ c ^ n ≤ r ^ (n + 1) :=
  paper_maximum hn (multiplier_transfer (Nat.mul_pos Nat.zero_lt_two hn) h)

/-- Three independent requirements on a fixed function. This abstracts
the domains and zero condition, without constructing any L-function. -/
structure Requirements where
  analyticInRegion : Prop
  analyticElsewhere : Prop
  nonzeroInRegion : Prop

def entire (w : Requirements) : Prop := w.analyticInRegion ∧ w.analyticElsewhere
def poleFree (w : Requirements) : Prop := w.analyticInRegion
def regular (w : Requirements) : Prop := poleFree w ∧ w.nonzeroInRegion

theorem artin_pole_projection : stronger entire poleFree :=
  ⟨fun _ h => h.1, ⟨True, False, True⟩, True.intro, fun h => h.2⟩

theorem regular_pole_projection : stronger regular poleFree :=
  ⟨fun _ h => h.1, ⟨True, True, False⟩, True.intro, fun h => h.2⟩

theorem regular_nonzero_projection : stronger regular Requirements.nonzeroInRegion :=
  ⟨fun _ h => h.2, ⟨False, False, True⟩, True.intro, fun h => h.1⟩

theorem independent_requirements : ¬ entails entire regular ∧ ¬ entails regular entire :=
  ⟨fun h => (h ⟨True, True, False⟩ ⟨True.intro, True.intro⟩).2,
   fun h => (h ⟨True, False, True⟩ ⟨True.intro, True.intro⟩).2⟩

/-! Radical quality and the integral model of the Frey curve. -/

theorem reyssat :
    2 + 3 ^ 10 * 109 = 23 ^ 5 ∧ 2 * 3 * 109 * 23 = 15042 ∧
    15042 ^ 16 < (23 ^ 5) ^ 10 := ⟨rfl, rfl, by decide⟩

theorem selected_quality :
    (2 * 3 * 5 * 7 * 11 * 23) ^ 3 < (2 ^ 21 * 23) ^ 2 ∧
    (2 * 3 * 5 * 7) ^ 3 < (5 ^ 4 * 7) ^ 2 ∧
    (2 * 3 * 5 * 11 * 13 * 19 * 31) ^ 3 < (3 ^ 13 * 11 ^ 2 * 31) ^ 2 :=
  ⟨by decide, by decide, by decide⟩

theorem square (x : Nat) : x ^ 2 = x * x := by
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

theorem product_power (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.pow_succ a, Nat.pow_succ b, times_assoc, ← times_assoc (b ^ n) a,
      Nat.mul_comm (b ^ n) a, times_assoc a, times_assoc]

/-- Sixteen times the squared product of the pairwise root separations
for x(x−a)(x+b). The separations are a, b and a+b. -/
def frey (a b : Nat) : Nat := 16 * (a * b * (a + b)) ^ 2

theorem frey_discriminant (a b : Nat) :
    frey a b = 16 * a ^ 2 * b ^ 2 * (a + b) ^ 2 := by
  unfold frey
  rw [product_power, product_power, ← times_assoc, ← times_assoc]

theorem sum_squares_ordered {a b : Nat} (hab : a ≤ b) : a * b + a * b ≤ a * a + b * b := by
  cases Nat.le.dest hab with
  | intro d hd =>
    have h : a * b ≤ a * a + b * d := by
      have split := Nat.mul_add a a d
      rw [hd] at split
      rw [split]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right d hab) _
    have split := Nat.mul_add b a d
    rw [hd, Nat.mul_comm b a] at split
    rw [split, Nat.add_left_comm]
    exact Nat.add_le_add_left h _

theorem product_bound (a b : Nat) : 4 * (a * b) ≤ (a + b) ^ 2 := by
  have h : a * b + a * b ≤ a * a + b * b := by
    cases Nat.le_total a b with
    | inl hab => exact sum_squares_ordered hab
    | inr hba =>
      rw [Nat.mul_comm a b, Nat.add_comm (a * a)]
      exact sum_squares_ordered hba
  rw [square, add_times, Nat.mul_add a, Nat.mul_add b, Nat.mul_comm b a,
    ← Nat.add_assoc, Nat.add_right_comm _ _ (b * b), Nat.add_right_comm _ _ (b * b),
    Nat.add_assoc (a * a + b * b)]
  rw [Nat.mul_comm 4, Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, Nat.mul_one,
    Nat.add_assoc (a * b + a * b)]
  exact Nat.add_le_add_right h _

theorem frey_transfer (a b : Nat) : frey a b ≤ (a + b) ^ 6 := by
  have h := Nat.pow_le_pow_left (Nat.mul_le_mul_right (a + b) (product_bound a b)) 2
  rw [times_assoc, product_power 4, ← Nat.pow_add_one, ← pow_product] at h
  exact h

/-- A local conductor table supplies the hypotheses on D and N. -/
theorem szpiro_transfer {a b D N n K r : Nat}
    (hD : D ≤ frey a b) (hr : r ≤ 2 * N)
    (h : (a + b) ^ n ≤ K ^ n * r ^ (n + 1)) :
    D ^ n ≤ K ^ (n * 6) * (2 * N) ^ ((n + 1) * 6) := by
  have hd := Nat.pow_le_pow_left (Nat.le_trans hD (frey_transfer a b)) n
  rw [swap_power] at hd
  have hab := Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr (n + 1)))
  rw [pow_product K, pow_product (2 * N), ← product_power]
  exact Nat.le_trans hd (Nat.pow_le_pow_left hab 6)

/-! Crossings of the stated lower bounds after clearing exponents.
The approximation estimates themselves are inputs to this calculation. -/

theorem first_strict {p m f C : Nat} (lo : p ^ m * f ≤ C)
    (hi : C < (p + 1) ^ m * f) (q : Nat) : C < q ^ m * f ↔ p < q := by
  constructor
  next =>
    intro h
    apply Nat.lt_of_not_ge
    intro hqp
    exact Nat.not_le_of_gt h (Nat.le_trans (Nat.mul_le_mul_right f
      (Nat.pow_le_pow_left hqp m)) lo)
  next =>
    intro hpq
    exact Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_right f (Nat.pow_le_pow_left hpq m))

theorem easton_baker (q : Nat) :
    500 ^ 25 < q ^ 4 * 11 ^ 25 ↔ 22901200280 < q :=
  first_strict (by decide) (by decide) q

set_option exponentiation.threshold 800 in
theorem voutier_unit (q : Nat) : 2 ^ 800 < q ^ 27 ↔ 830629361 < q := by
  have h := first_strict (p := 830629361) (m := 27) (C := 2 ^ 800) (f := 1)
    (by decide) (by decide) q
  rw [Nat.mul_one] at h
  exact h

set_option exponentiation.threshold 400 in
theorem voutier_exclusion :
    2224550 ^ 227 < 4000 ^ 400 ∧ 4000 ^ 400 ≤ 2224551 ^ 227 :=
  ⟨by decide, by decide⟩

theorem baker_exclusion {q : Nat} (h : q ^ 9 < (10 ^ 9) ^ 200) : q < 10 ^ 200 := by
  rw [swap_power] at h
  exact Nat.lt_of_not_ge (fun g => Nat.not_le_of_gt h (Nat.pow_le_pow_left g 9))

theorem decimal_gap {d p x : Nat} (hd : 4 * d < 2 ^ p) (hp : p ≤ 2 ^ x) :
    10 ^ d < tower 2 3 x := by
  have lo := Nat.pow_le_pow_left (by decide : 10 ≤ 2 ^ 4) d
  rw [← pow_product] at lo
  exact Nat.lt_of_le_of_lt lo
    (power_strict Nat.one_lt_two (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right Nat.zero_lt_two hp)))

theorem decimal_gap_mul {q x a b p : Nat} (hq : q ≤ 10 ^ a)
    (hd : 4 * (a + b) < 2 ^ p) (hp : p ≤ 2 ^ x) :
    q * 10 ^ b < tower 2 3 x := by
  have h := Nat.mul_le_mul_right (10 ^ b) hq
  rw [← pow_sum] at h
  exact Nat.lt_of_le_of_lt h (decimal_gap hd hp)

theorem polynomial_separation {q d x : Nat} (hq : q ≤ 10 ^ 200) (hd : d ≤ 10 ^ 30)
    (hx : 90 ≤ x) : q * 10 ^ d < tower 2 3 x :=
  decimal_gap_mul hq
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hd 200))
      (by decide : 4 * (200 + 10 ^ 30) < 2 ^ 128))
    (Nat.le_trans (by decide : 128 ≤ 2 ^ 90) (Nat.pow_le_pow_right Nat.zero_lt_two hx))

theorem baker_separation {q : Nat} (hq : q ^ 9 < (10 ^ 9) ^ 200) :
    q < tower 2 3 102 := by
  have h := polynomial_separation (Nat.le_of_lt (baker_exclusion hq))
    (Nat.zero_le _) (by decide : 90 ≤ 102)
  rw [Nat.pow_zero, Nat.mul_one] at h
  exact h

/-- At increment 1/6 the Bennett comparison reduces to 8 K^(6/7) > q^(3/140).
Raising both sides to 140 gives the exact tie denominator. -/
theorem bennett_comparison (K q : Nat) :
    q ^ 3 < 8 ^ 140 * K ^ 120 ↔ q < 2 ^ 140 * K ^ 40 := by
  have h : (2 ^ 140 * K ^ 40) ^ 3 = 8 ^ 140 * K ^ 120 := by
    rw [product_power, swap_power 2, ← pow_product K]
  rw [← h]
  exact ⟨fun g => Nat.lt_of_not_ge (fun ge => Nat.not_le_of_gt g (Nat.pow_le_pow_left ge 3)),
    fun g => base_strict g (by decide)⟩

/-- The direct approximation bounds have inverse constant at most 10^58
and lose at most one extra power of q against the cubic abc bound.
This clears the 6/7 power of the multiplier in the remaining comparison. -/
theorem direct_gap {q c d x K : Nat} (hd : d ≤ 10 ^ 30) (hq : q ≤ 10 ^ d)
    (hc : c ≤ 10 ^ 58) (hx : 90 ≤ x) (hK : tower 2 3 x ≤ K) :
    (10 ^ d * c * q) ^ 7 < K ^ 6 := by
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_left (10 ^ d) hc) hq
  rw [← pow_sum, ← pow_sum] at bound
  have u := Nat.pow_le_pow_left bound 7
  rw [← pow_product] at u
  have e := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right 7
    (Nat.add_le_add (Nat.add_le_add_right hd 58) hd))
  have w := decimal_gap (Nat.lt_of_le_of_lt e
    (by decide : 4 * ((10 ^ 30 + 58 + 10 ^ 30) * 7) < 2 ^ 128))
    (Nat.le_trans (by decide : 128 ≤ 2 ^ 90) (Nat.pow_le_pow_right Nat.zero_lt_two hx))
  have hp : 0 < K := Nat.lt_of_lt_of_le (Nat.two_pow_pos (tower 2 2 x)) hK
  have hk := Nat.pow_le_pow_right hp (by decide : 1 ≤ 6)
  rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hk
  exact Nat.lt_of_le_of_lt u (Nat.lt_of_lt_of_le w (Nat.le_trans hK hk))

theorem wrap_inversion :
    2 ^ 63 < 2 ^ 64 ∧ 2 ^ 64 % 2 ^ 64 = 0 ∧ 2 ^ 64 % 2 ^ 64 < 2 ^ 63 % 2 ^ 64 :=
  ⟨by decide, rfl, by decide⟩

/-! Audit each theorem, including arithmetic helpers. -/

#print axioms times_assoc
#print axioms pow_sum
#print axioms pow_product
#print axioms power_strict
#print axioms base_strict
#print axioms two_le_three_pow
#print axioms mixed_strict
#print axioms below_power
#print axioms tower_strict
#print axioms tower_mono
#print axioms height_strict
#print axioms above_top
#print axioms cutoff_normal
#print axioms cutoff_lower
#print axioms cutoff_upper
#print axioms add_times
#print axioms absorb_offset
#print axioms absorb_shift
#print axioms compare_tops
#print axioms compare_linear_tops
#print axioms normalised_dominance
#print axioms source_dominance
#print axioms double_log_floor
#print axioms log_lower
#print axioms word_limit
#print axioms cutoff_word_limit
#print axioms cancel_power
#print axioms swap_power
#print axioms small_radical
#print axioms square_exponent
#print axioms large_radical
#print axioms half_increment
#print axioms doubled_power
#print axioms absorb_power
#print axioms half_cutoff
#print axioms paper_maximum
#print axioms cell_bounds
#print axioms cell_strict
#print axioms entails_refl
#print axioms entails_trans
#print axioms entails_antisymm
#print axioms stronger_trans
#print axioms stronger_asymm
#print axioms inverse_strength
#print axioms source_strength
#print axioms multiplier_transfer
#print axioms three_to_paper
#print axioms artin_pole_projection
#print axioms regular_pole_projection
#print axioms regular_nonzero_projection
#print axioms independent_requirements
#print axioms reyssat
#print axioms selected_quality
#print axioms square
#print axioms product_power
#print axioms frey_discriminant
#print axioms sum_squares_ordered
#print axioms product_bound
#print axioms frey_transfer
#print axioms szpiro_transfer
#print axioms first_strict
#print axioms easton_baker
#print axioms voutier_unit
#print axioms voutier_exclusion
#print axioms baker_exclusion
#print axioms decimal_gap
#print axioms decimal_gap_mul
#print axioms polynomial_separation
#print axioms baker_separation
#print axioms bennett_comparison
#print axioms direct_gap
#print axioms wrap_inversion

end AlpogeOaiTowerBridge
