import Init

/-!
# Rigidity Semirings, Gauge-Level Bifurcation, and the Universal Binomial Gauge Law

Core algebraic foundation unifying Archimedean ordered-domain rigidity and
ultrametric valuation rigidity under a single target structure `RigiditySemiring`
and ring gauge `RingGauge`.

Main results:
1. Exact bifurcation & trichotomy of `RigiditySemiring`:
   - `idempotent_iff_add_eq_max`
   - `strict_two_iff_strict_double`
   - `idempotent_not_addCancellative`
   - `semiring_trichotomy` (all three regimes inhabited: `TropTarget`, `ArchTarget`,
     and the leading-term Laurent semiring `LeadingTermSemiring` refuting binary exhaustiveness)
   - `finite_rigidity_semiring_boolean`: every finite `RigiditySemiring` is Boolean (`{0, 1}`).
2. Gauge-level bifurcation (`RingGauge R Γ`):
   - `idempotent_target_forces_nonArch` & `idempotent_target_strong_triangle`
   - `strong_triangle_sharp_dominance` (holds even inside non-idempotent targets)
   - `universal_binomial_gauge_law` over arbitrary commutative rings and targets,
     specialising to both `ultrametric_binomial_collapse` and `archimedean_binomial_growth`
   - `same_target_gauge_orthogonality`: exact Archimedean and 2-adic gauges on `Q`
     landing in the same `ArchTarget Q`
   - `polarization_impossible_in_positive_semiring`: no additive inverse for `1` in `Γ`.
-/

namespace UnivCurvRigidity

/-! ## Section 1: Commutative rings, ordered domains, and exact rationals `Q` -/

structure CommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRing

variable {R : Type u} (C : CommRing R)

def sub (a b : R) : R := C.add a (C.neg b)

theorem add_zero (a : R) : C.add a C.zero = a := by
  rw [C.add_comm, C.zero_add]

theorem add_right_neg (a : R) : C.add a (C.neg a) = C.zero := by
  rw [C.add_comm, C.add_left_neg]

theorem mul_one (a : R) : C.mul a C.one = a := by
  rw [C.mul_comm, C.one_mul]

theorem right_distrib (a b c : R) : C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) := by
  rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : C.add c a = C.add c b) : a = b := by
  have h1 := congrArg (C.add (C.neg c)) h
  rw [← C.add_assoc, ← C.add_assoc, C.add_left_neg, C.zero_add, C.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : C.add a c = C.add b c) : a = b := by
  rw [C.add_comm a c, C.add_comm b c] at h
  exact C.add_left_cancel h

theorem mul_zero (a : R) : C.mul a C.zero = C.zero := by
  have h : C.add (C.mul a C.zero) (C.mul a C.zero) = C.add (C.mul a C.zero) C.zero := by
    rw [← C.left_distrib, C.zero_add, C.add_zero]
  exact C.add_left_cancel h

theorem zero_mul (a : R) : C.mul C.zero a = C.zero := by
  rw [C.mul_comm, C.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : C.add a b = C.zero) : b = C.neg a := by
  have h1 : C.add a b = C.add a (C.neg a) := by rw [h, C.add_right_neg]
  exact C.add_left_cancel h1

theorem neg_zero : C.neg C.zero = C.zero :=
  (C.neg_eq_of_add_eq_zero (C.zero_add C.zero)).symm

theorem neg_neg (a : R) : C.neg (C.neg a) = a :=
  (C.neg_eq_of_add_eq_zero (C.add_left_neg a)).symm

theorem neg_add (a b : R) : C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  symm
  apply C.neg_eq_of_add_eq_zero
  calc C.add (C.add a b) (C.add (C.neg a) (C.neg b))
      = C.add (C.add a (C.neg a)) (C.add b (C.neg b)) := by
        rw [C.add_assoc, ← C.add_assoc b (C.neg a), C.add_comm b (C.neg a),
            C.add_assoc (C.neg a) b, ← C.add_assoc]
    _ = C.zero := by rw [C.add_right_neg, C.add_right_neg, C.zero_add]

theorem mul_neg (a b : R) : C.mul a (C.neg b) = C.neg (C.mul a b) := by
  apply C.neg_eq_of_add_eq_zero
  rw [← C.left_distrib, C.add_right_neg, C.mul_zero]

theorem neg_mul (a b : R) : C.mul (C.neg a) b = C.neg (C.mul a b) := by
  rw [C.mul_comm, C.mul_neg, C.mul_comm]

theorem neg_mul_neg (a b : R) : C.mul (C.neg a) (C.neg b) = C.mul a b := by
  rw [C.neg_mul, C.mul_neg, C.neg_neg]

theorem sub_self (a : R) : C.sub a a = C.zero := C.add_right_neg a

theorem sub_zero (a : R) : C.sub a C.zero = a := by
  unfold sub; rw [C.neg_zero, C.add_zero]

theorem zero_sub (a : R) : C.sub C.zero a = C.neg a := by
  unfold sub; rw [C.zero_add]

theorem sub_eq_zero_iff (a b : R) : C.sub a b = C.zero ↔ a = b := by
  constructor
  · intro h
    have h1 : C.add (C.sub a b) b = C.add C.zero b := congrArg (fun x => C.add x b) h
    unfold sub at h1
    rw [C.add_assoc, C.add_left_neg, C.add_zero, C.zero_add] at h1
    exact h1
  · intro h; rw [h]; exact C.sub_self b

def natCast (C : CommRing R) : Nat → R
  | 0 => C.zero
  | n + 1 => C.add (natCast C n) C.one

theorem natCast_zero : C.natCast 0 = C.zero := rfl

theorem natCast_one : C.natCast 1 = C.one := by
  simp [natCast, C.zero_add]

theorem natCast_add (m n : Nat) : C.natCast (m + n) = C.add (C.natCast m) (C.natCast n) := by
  induction n with
  | zero => simp [natCast, C.add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [natCast]
    rw [ih, C.add_assoc]

theorem natCast_mul (m n : Nat) : C.natCast (m * n) = C.mul (C.natCast m) (C.natCast n) := by
  induction n with
  | zero => simp [natCast, C.mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, C.natCast_add, ih]
    simp only [natCast]
    rw [C.left_distrib, C.mul_one]

def pow (C : CommRing R) (x : R) : Nat → R
  | 0 => C.one
  | n + 1 => C.mul (pow C x n) x

theorem pow_zero (x : R) : C.pow x 0 = C.one := rfl

theorem pow_one (x : R) : C.pow x 1 = x := by
  simp [pow, C.one_mul]

theorem pow_succ (x : R) (n : Nat) : C.pow x (n + 1) = C.mul (C.pow x n) x := rfl

theorem pow_add (x : R) (m n : Nat) : C.pow x (m + n) = C.mul (C.pow x m) (C.pow x n) := by
  induction n with
  | zero => simp [pow, C.mul_one]
  | succ n ih =>
    rw [Nat.add_succ, pow_succ, ih, pow_succ, C.mul_assoc]

def finSum (C : CommRing R) : (n : Nat) → (Nat → R) → R
  | 0, _ => C.zero
  | n + 1, f => C.add (finSum C n f) (f n)

theorem finSum_zero (f : Nat → R) : C.finSum 0 f = C.zero := rfl

theorem finSum_succ (n : Nat) (f : Nat → R) :
    C.finSum (n + 1) f = C.add (C.finSum n f) (f n) := rfl

theorem finSum_congr {n : Nat} {f g : Nat → R} (h : ∀ k, k < n → f k = g k) :
    C.finSum n f = C.finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem finSum_add (n : Nat) (f g : Nat → R) :
    C.finSum n (fun k => C.add (f k) (g k)) = C.add (C.finSum n f) (C.finSum n g) := by
  induction n with
  | zero => simp [finSum, C.zero_add]
  | succ n ih =>
    simp only [finSum]
    rw [ih]
    calc C.add (C.add (C.finSum n f) (C.finSum n g)) (C.add (f n) (g n))
        = C.add (C.finSum n f) (C.add (C.finSum n g) (C.add (f n) (g n))) := C.add_assoc _ _ _
      _ = C.add (C.finSum n f) (C.add (f n) (C.add (C.finSum n g) (g n))) := by
          rw [← C.add_assoc (C.finSum n g) (f n), C.add_comm (C.finSum n g) (f n), C.add_assoc]
      _ = C.add (C.add (C.finSum n f) (f n)) (C.add (C.finSum n g) (g n)) := (C.add_assoc _ _ _).symm

theorem finSum_mul_right (n : Nat) (f : Nat → R) (c : R) :
    C.mul (C.finSum n f) c = C.finSum n (fun k => C.mul (f k) c) := by
  induction n with
  | zero => simp [finSum, C.zero_mul]
  | succ n ih =>
    simp only [finSum]
    rw [C.right_distrib, ih]

theorem finSum_succ_shift (n : Nat) (f : Nat → R) :
    C.finSum (n + 1) f = C.add (f 0) (C.finSum n (fun k => f (k + 1))) := by
  induction n with
  | zero => simp [finSum, C.zero_add, C.add_zero]
  | succ n ih =>
    rw [C.finSum_succ (n + 1) f, ih, C.finSum_succ n (fun k => f (k + 1)), C.add_assoc]

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_gt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih, binom_gt (Nat.lt_succ_self n)]

theorem ring_binomial_theorem (x y : R) (n : Nat) :
    C.pow (C.add x y) n =
      C.finSum (n + 1) (fun k => C.mul (C.natCast (binom n k)) (C.mul (C.pow x k) (C.pow y (n - k)))) := by
  induction n with
  | zero =>
    simp [pow, finSum, binom, C.zero_add, C.natCast_one, C.one_mul]
  | succ n ih =>
    rw [pow_succ, ih, C.left_distrib]
    rw [C.finSum_mul_right, C.finSum_mul_right]
    have hX : C.finSum (n + 1) (fun k =>
        C.mul (C.mul (C.natCast (binom n k)) (C.mul (C.pow x k) (C.pow y (n - k)))) x)
      = C.add
          (C.finSum n (fun k =>
            C.mul (C.natCast (binom n k)) (C.mul (C.pow x (k + 1)) (C.pow y (n - k)))))
          (C.mul (C.natCast (binom (n + 1) (n + 1))) (C.mul (C.pow x (n + 1)) (C.pow y 0))) := by
      rw [finSum_succ]
      congr 1
      · apply finSum_congr
        intro k _
        rw [C.mul_assoc, C.mul_assoc, C.mul_comm (C.pow y (n - k)) x, ← C.mul_assoc (C.pow x k) x]
        rfl
      · rw [binom_self n, binom_self (n + 1), Nat.sub_self, pow_zero, C.mul_one, C.mul_one, C.mul_assoc]
        rfl
    have hY : C.finSum (n + 1) (fun k =>
        C.mul (C.mul (C.natCast (binom n k)) (C.mul (C.pow x k) (C.pow y (n - k)))) y)
      = C.add
          (C.mul (C.natCast (binom (n + 1) 0)) (C.mul (C.pow x 0) (C.pow y (n + 1))))
          (C.finSum n (fun k =>
            C.mul (C.natCast (binom n (k + 1))) (C.mul (C.pow x (k + 1)) (C.pow y (n - k))))) := by
      rw [finSum_succ_shift]
      congr 1
      · simp only [binom, Nat.sub_zero, pow_zero, C.one_mul, C.mul_assoc]
        rfl
      · apply finSum_congr
        intro k hk
        have hsub : n - (k + 1) + 1 = n - k := by omega
        rw [C.mul_assoc, C.mul_assoc]
        have hp : C.mul (C.pow y (n - (k + 1))) y = C.pow y (n - k) := by
          rw [← pow_succ, hsub]
        rw [hp]
    rw [hX, hY]
    have hMid :
        C.add
          (C.finSum n (fun k =>
            C.mul (C.natCast (binom n k)) (C.mul (C.pow x (k + 1)) (C.pow y (n - k)))))
          (C.finSum n (fun k =>
            C.mul (C.natCast (binom n (k + 1))) (C.mul (C.pow x (k + 1)) (C.pow y (n - k)))))
      = C.finSum n (fun k =>
          C.mul (C.natCast (binom (n + 1) (k + 1))) (C.mul (C.pow x (k + 1)) (C.pow y (n - k)))) := by
      rw [← C.finSum_add]
      apply finSum_congr
      intro k _
      simp only [binom]
      rw [C.natCast_add, C.right_distrib]
    have hTarget :
        C.finSum (n + 2) (fun k =>
          C.mul (C.natCast (binom (n + 1) k)) (C.mul (C.pow x k) (C.pow y (n + 1 - k))))
      = C.add
          (C.add
            (C.mul (C.natCast (binom (n + 1) 0)) (C.mul (C.pow x 0) (C.pow y (n + 1))))
            (C.finSum n (fun k =>
              C.mul (C.natCast (binom (n + 1) (k + 1))) (C.mul (C.pow x (k + 1)) (C.pow y (n - k))))))
          (C.mul (C.natCast (binom (n + 1) (n + 1))) (C.mul (C.pow x (n + 1)) (C.pow y 0))) := by
      rw [finSum_succ, finSum_succ_shift]
      simp only [Nat.sub_self, Nat.sub_zero]
      congr 1
      congr 1
      apply finSum_congr
      intro k _
      have hs : n + 1 - (k + 1) = n - k := by omega
      rw [hs]
    rw [hTarget, ← hMid]
    -- Reassociate `(A + D) + (C0 + B) = (C0 + (A + B)) + D`
    let A := C.finSum n (fun k => C.mul (C.natCast (binom n k)) (C.mul (C.pow x (k + 1)) (C.pow y (n - k))))
    let B := C.finSum n (fun k => C.mul (C.natCast (binom n (k + 1))) (C.mul (C.pow x (k + 1)) (C.pow y (n - k))))
    let C0 := C.mul (C.natCast (binom (n + 1) 0)) (C.mul (C.pow x 0) (C.pow y (n + 1)))
    let D := C.mul (C.natCast (binom (n + 1) (n + 1))) (C.mul (C.pow x (n + 1)) (C.pow y 0))
    change C.add (C.add A D) (C.add C0 B) = C.add (C.add C0 (C.add A B)) D
    calc C.add (C.add A D) (C.add C0 B)
        = C.add A (C.add D (C.add C0 B)) := C.add_assoc A D (C.add C0 B)
      _ = C.add A (C.add (C.add C0 B) D) := by rw [C.add_comm D (C.add C0 B)]
      _ = C.add (C.add A (C.add C0 B)) D := (C.add_assoc A (C.add C0 B) D).symm
      _ = C.add (C.add (C.add A C0) B) D := by rw [← C.add_assoc A C0 B]
      _ = C.add (C.add (C.add C0 A) B) D := by rw [C.add_comm A C0]
      _ = C.add (C.add C0 (C.add A B)) D := by rw [C.add_assoc C0 A B]

end CommRing

structure OrderedDomain (R : Type u) extends CommRing R where
  le : R → R → Prop
  decLe : ∀ a b, Decidable (le a b)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  zero_lt_one : le zero one ∧ zero ≠ one
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  mul_pos : ∀ {a b}, (le zero a ∧ zero ≠ a) → (le zero b ∧ zero ≠ b) →
      (le zero (mul a b) ∧ zero ≠ mul a b)

namespace OrderedDomain

variable {R : Type u} (O : OrderedDomain R)

def lt (a b : R) : Prop := O.le a b ∧ a ≠ b

theorem lt_irrefl (a : R) : ¬ O.lt a a := fun h => h.2 rfl

theorem lt_of_le_of_lt {a b c : R} (hab : O.le a b) (hbc : O.lt b c) : O.lt a c :=
  ⟨O.le_trans hab hbc.1, fun h => hbc.2 (O.le_antisymm hbc.1 (h ▸ hab))⟩

theorem lt_of_lt_of_le {a b c : R} (hab : O.lt a b) (hbc : O.le b c) : O.lt a c :=
  ⟨O.le_trans hab.1 hbc, fun h => hab.2 (O.le_antisymm hab.1 (h ▸ hbc))⟩

theorem lt_trans {a b c : R} (hab : O.lt a b) (hbc : O.lt b c) : O.lt a c :=
  O.lt_of_lt_of_le hab hbc.1

theorem add_le_add_right {a b : R} (c : R) (h : O.le a b) : O.le (O.add a c) (O.add b c) := by
  rw [O.add_comm a c, O.add_comm b c]
  exact O.add_le_add_left c h

theorem add_le_add {a b c d : R} (h1 : O.le a b) (h2 : O.le c d) :
    O.le (O.add a c) (O.add b d) :=
  O.le_trans (O.add_le_add_right c h1) (O.add_le_add_left b h2)

theorem add_lt_add_left {a b : R} (c : R) (h : O.lt a b) : O.lt (O.add c a) (O.add c b) :=
  ⟨O.add_le_add_left c h.1, fun heq => h.2 (O.toCommRing.add_left_cancel heq)⟩

theorem add_nonneg {a b : R} (ha : O.le O.zero a) (hb : O.le O.zero b) :
    O.le O.zero (O.add a b) := by
  have h := O.add_le_add ha hb
  rw [O.zero_add] at h
  exact h

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : O.lt O.zero a) (hb : O.le O.zero b) :
    O.lt O.zero (O.add a b) := by
  have h1 : O.lt (O.add O.zero O.zero) (O.add O.zero a) := O.add_lt_add_left O.zero ha
  rw [O.zero_add, O.zero_add] at h1
  have h2 : O.le (O.add a O.zero) (O.add a b) := O.add_le_add_left a hb
  rw [O.toCommRing.add_zero] at h2
  exact O.lt_of_lt_of_le ha h2

theorem neg_le_neg {a b : R} (h : O.le a b) : O.le (O.neg b) (O.neg a) := by
  have h1 := O.add_le_add_left (O.neg a) h
  rw [O.add_left_neg] at h1
  have h2 := O.add_le_add_right (O.neg b) h1
  rw [O.zero_add, O.add_assoc, O.toCommRing.add_right_neg, O.toCommRing.add_zero] at h2
  exact h2

theorem neg_nonneg_of_nonpos {a : R} (h : O.le a O.zero) : O.le O.zero (O.neg a) := by
  have h1 := O.neg_le_neg h
  rw [O.toCommRing.neg_zero] at h1
  exact h1

theorem neg_pos_of_neg {a : R} (h : O.lt a O.zero) : O.lt O.zero (O.neg a) :=
  ⟨O.neg_nonneg_of_nonpos h.1, fun heq => h.2 (by
    have := congrArg O.neg heq
    rw [O.toCommRing.neg_zero, O.toCommRing.neg_neg] at this
    exact this.symm)⟩

theorem sub_nonneg_iff (a b : R) : O.le O.zero (O.toCommRing.sub a b) ↔ O.le b a := by
  constructor
  · intro h
    have h1 := O.add_le_add_right b h
    unfold CommRing.sub at h1
    rw [O.zero_add, O.add_assoc, O.add_left_neg, O.toCommRing.add_zero] at h1
    exact h1
  · intro h
    have h1 := O.add_le_add_right (O.neg b) h
    rw [O.toCommRing.add_right_neg] at h1
    exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : O.le O.zero c) (hab : O.le a b) :
    O.le (O.mul c a) (O.mul c b) := by
  have hsub : O.le O.zero (O.toCommRing.sub b a) := (O.sub_nonneg_iff b a).2 hab
  have hm := O.mul_nonneg hc hsub
  have heq : O.mul c (O.toCommRing.sub b a) = O.toCommRing.sub (O.mul c b) (O.mul c a) := by
    unfold CommRing.sub
    rw [O.left_distrib, O.toCommRing.mul_neg]
  rw [heq] at hm
  exact (O.sub_nonneg_iff (O.mul c b) (O.mul c a)).1 hm

theorem sq_nonneg (a : R) : O.le O.zero (O.mul a a) := by
  cases O.le_total O.zero a with
  | inl h => exact O.mul_nonneg h h
  | inr h =>
    have hn := O.neg_nonneg_of_nonpos h
    have hsq := O.mul_nonneg hn hn
    rw [O.toCommRing.neg_mul_neg] at hsq
    exact hsq

theorem sq_pos {a : R} (ha : a ≠ O.zero) : O.lt O.zero (O.mul a a) := by
  cases O.le_total O.zero a with
  | inl h => exact O.mul_pos ⟨h, ha.symm⟩ ⟨h, ha.symm⟩
  | inr h =>
    have hn := O.neg_pos_of_neg ⟨h, ha⟩
    have hsq := O.mul_pos hn hn
    rw [O.toCommRing.neg_mul_neg] at hsq
    exact hsq

theorem eq_zero_of_mul_eq_zero {a b : R} (h : O.mul a b = O.zero) : a = O.zero ∨ b = O.zero := by
  cases O.decLe O.zero a with
  | isTrue ha0 =>
    cases O.decLe a O.zero with
    | isTrue ha0' => exact Or.inl (O.le_antisymm ha0' ha0)
    | isFalse ha_ne =>
      have hap : O.lt O.zero a := ⟨ha0, fun e => ha_ne (e ▸ O.le_refl O.zero)⟩
      cases O.decLe O.zero b with
      | isTrue hb0 =>
        cases O.decLe b O.zero with
        | isTrue hb0' => exact Or.inr (O.le_antisymm hb0' hb0)
        | isFalse hb_ne =>
          have hbp : O.lt O.zero b := ⟨hb0, fun e => hb_ne (e ▸ O.le_refl O.zero)⟩
          exact False.elim ((O.mul_pos hap hbp).2 h.symm)
      | isFalse hb_not =>
        have hbn : O.lt b O.zero := by
          cases O.le_total b O.zero with
          | inl hle => exact ⟨hle, fun e => hb_not (e ▸ O.le_refl O.zero)⟩
          | inr hge => exact False.elim (hb_not hge)
        have hm := O.mul_pos hap (O.neg_pos_of_neg hbn)
        rw [O.toCommRing.mul_neg, h, O.toCommRing.neg_zero] at hm
        exact False.elim (hm.2 rfl)
  | isFalse ha_not =>
    have han : O.lt a O.zero := by
      cases O.le_total a O.zero with
      | inl hle => exact ⟨hle, fun e => ha_not (e ▸ O.le_refl O.zero)⟩
      | inr hge => exact False.elim (ha_not hge)
    have hap := O.neg_pos_of_neg han
    cases O.decLe O.zero b with
    | isTrue hb0 =>
      cases O.decLe b O.zero with
      | isTrue hb0' => exact Or.inr (O.le_antisymm hb0' hb0)
      | isFalse hb_ne =>
        have hbp : O.lt O.zero b := ⟨hb0, fun e => hb_ne (e ▸ O.le_refl O.zero)⟩
        have hm := O.mul_pos hap hbp
        rw [O.toCommRing.neg_mul, h, O.toCommRing.neg_zero] at hm
        exact False.elim (hm.2 rfl)
    | isFalse hb_not =>
      have hbn : O.lt b O.zero := by
        cases O.le_total b O.zero with
        | inl hle => exact ⟨hle, fun e => hb_not (e ▸ O.le_refl O.zero)⟩
        | inr hge => exact False.elim (hb_not hge)
      have hm := O.mul_pos hap (O.neg_pos_of_neg hbn)
      rw [O.toCommRing.neg_mul_neg, h] at hm
      exact False.elim (hm.2 rfl)

theorem mul_left_cancel {a b c : R} (hc : c ≠ O.zero) (h : O.mul c a = O.mul c b) : a = b := by
  have hs : O.mul c (O.toCommRing.sub a b) = O.zero := by
    unfold CommRing.sub
    rw [O.left_distrib, O.toCommRing.mul_neg, h, O.toCommRing.add_right_neg]
  cases O.eq_zero_of_mul_eq_zero hs with
  | inl h1 => exact False.elim (hc h1)
  | inr h2 => exact (O.toCommRing.sub_eq_zero_iff a b).1 h2

theorem nonneg_of_mul_pos_nonneg {c x : R} (hc : O.lt O.zero c) (h : O.le O.zero (O.mul c x)) :
    O.le O.zero x := by
  cases O.le_total O.zero x with
  | inl hx => exact hx
  | inr hx =>
    cases O.decLe O.zero x with
    | isTrue hx0 => exact hx0
    | isFalse hnot =>
      have hxn : O.lt x O.zero := ⟨hx, fun e => hnot (e ▸ O.le_refl O.zero)⟩
      have hpos := O.mul_pos hc (O.neg_pos_of_neg hxn)
      rw [O.toCommRing.mul_neg] at hpos
      have hle0 : O.le (O.mul c x) O.zero := by
        have := O.neg_le_neg hpos.1
        rw [O.toCommRing.neg_neg, O.toCommRing.neg_zero] at this
        exact this
      have heq : O.mul c x = O.zero := O.le_antisymm hle0 h
      exact False.elim (hpos.2 (by rw [heq, O.toCommRing.neg_zero]))

theorem le_of_mul_pos_le {c a b : R} (hc : O.lt O.zero c) (h : O.le (O.mul c a) (O.mul c b)) :
    O.le a b := by
  have hsub : O.le O.zero (O.mul c (O.toCommRing.sub b a)) := by
    unfold CommRing.sub
    rw [O.left_distrib, O.toCommRing.mul_neg]
    exact (O.sub_nonneg_iff (O.mul c b) (O.mul c a)).2 h
  exact (O.sub_nonneg_iff b a).1 (O.nonneg_of_mul_pos_nonneg hc hsub)

theorem eq_zero_of_add_nonneg {a b : R} (ha : O.le O.zero a) (hb : O.le O.zero b)
    (h : O.add a b = O.zero) : a = O.zero ∧ b = O.zero := by
  have ha0 : O.le a O.zero := by
    have h1 := O.add_le_add_left a hb
    rw [O.toCommRing.add_zero, h] at h1
    exact h1
  have ea : a = O.zero := O.le_antisymm ha0 ha
  rw [ea, O.zero_add] at h
  exact ⟨ea, h⟩

theorem two_pos : O.lt O.zero (O.add O.one O.one) :=
  O.add_pos_of_pos_of_nonneg O.zero_lt_one O.zero_lt_one.1

def abs (O : OrderedDomain R) (x : R) : R :=
  match O.decLe O.zero x with
  | isTrue _ => x
  | isFalse _ => O.neg x

theorem abs_nonneg (x : R) : O.le O.zero (O.abs x) := by
  unfold abs
  cases h : O.decLe O.zero x with
  | isTrue hle => exact hle
  | isFalse hnot =>
    cases O.le_total x O.zero with
    | inl hx => exact O.neg_nonneg_of_nonpos hx
    | inr hx => exact False.elim (hnot hx)

theorem abs_of_nonneg {x : R} (h : O.le O.zero x) : O.abs x = x := by
  unfold abs
  cases O.decLe O.zero x with
  | isTrue _ => rfl
  | isFalse hnot => exact False.elim (hnot h)

theorem abs_of_nonpos {x : R} (h : O.le x O.zero) : O.abs x = O.neg x := by
  unfold abs
  cases hdec : O.decLe O.zero x with
  | isTrue hge =>
    dsimp only
    have e := O.le_antisymm h hge
    rw [e, O.toCommRing.neg_zero]
  | isFalse _ => rfl

theorem abs_neg (x : R) : O.abs (O.neg x) = O.abs x := by
  cases O.le_total O.zero x with
  | inl hx =>
    have hnx : O.le (O.neg x) O.zero := by
      have := O.neg_le_neg hx; rw [O.toCommRing.neg_zero] at this; exact this
    rw [O.abs_of_nonneg hx, O.abs_of_nonpos hnx, O.toCommRing.neg_neg]
  | inr hx =>
    have hnx : O.le O.zero (O.neg x) := O.neg_nonneg_of_nonpos hx
    rw [O.abs_of_nonpos hx, O.abs_of_nonneg hnx]

theorem abs_zero : O.abs O.zero = O.zero := O.abs_of_nonneg (O.le_refl O.zero)

theorem abs_one : O.abs O.one = O.one := O.abs_of_nonneg O.zero_lt_one.1

theorem abs_mul (x y : R) : O.abs (O.mul x y) = O.mul (O.abs x) (O.abs y) := by
  cases O.le_total O.zero x with
  | inl hx =>
    cases O.le_total O.zero y with
    | inl hy =>
      rw [O.abs_of_nonneg hx, O.abs_of_nonneg hy, O.abs_of_nonneg (O.mul_nonneg hx hy)]
    | inr hy =>
      have hyn := O.neg_nonneg_of_nonpos hy
      have hxy : O.le (O.mul x y) O.zero := by
        have h1 : O.le O.zero (O.neg (O.mul x y)) := by
          rw [← O.toCommRing.mul_neg]; exact O.mul_nonneg hx hyn
        have h2 := O.neg_le_neg h1
        rw [O.toCommRing.neg_neg, O.toCommRing.neg_zero] at h2
        exact h2
      rw [O.abs_of_nonneg hx, O.abs_of_nonpos hy, O.abs_of_nonpos hxy, O.toCommRing.mul_neg]
  | inr hx =>
    have hxn := O.neg_nonneg_of_nonpos hx
    cases O.le_total O.zero y with
    | inl hy =>
      have hxy : O.le (O.mul x y) O.zero := by
        have h1 : O.le O.zero (O.neg (O.mul x y)) := by
          rw [← O.toCommRing.neg_mul]; exact O.mul_nonneg hxn hy
        have h2 := O.neg_le_neg h1
        rw [O.toCommRing.neg_neg, O.toCommRing.neg_zero] at h2
        exact h2
      rw [O.abs_of_nonpos hx, O.abs_of_nonneg hy, O.abs_of_nonpos hxy, O.toCommRing.neg_mul]
    | inr hy =>
      have hyn := O.neg_nonneg_of_nonpos hy
      have hxy : O.le O.zero (O.mul x y) := by
        rw [← O.toCommRing.neg_mul_neg]; exact O.mul_nonneg hxn hyn
      rw [O.abs_of_nonpos hx, O.abs_of_nonpos hy, O.abs_of_nonneg hxy, O.toCommRing.neg_mul_neg]

theorem le_abs (x : R) : O.le x (O.abs x) := by
  cases O.le_total O.zero x with
  | inl hx => rw [O.abs_of_nonneg hx]; exact O.le_refl x
  | inr hx => rw [O.abs_of_nonpos hx]; exact O.le_trans hx (O.neg_nonneg_of_nonpos hx)

theorem neg_le_abs (x : R) : O.le (O.neg x) (O.abs x) := by
  rw [← O.abs_neg x]
  exact O.le_abs (O.neg x)

theorem abs_add_le (x y : R) : O.le (O.abs (O.add x y)) (O.add (O.abs x) (O.abs y)) := by
  cases O.le_total O.zero (O.add x y) with
  | inl h =>
    rw [O.abs_of_nonneg h]
    exact O.add_le_add (O.le_abs x) (O.le_abs y)
  | inr h =>
    rw [O.abs_of_nonpos h, O.toCommRing.neg_add]
    exact O.add_le_add (O.neg_le_abs x) (O.neg_le_abs y)

end OrderedDomain

def intOrderedDomain : OrderedDomain Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le := (· ≤ ·)
  decLe := inferInstance
  le_refl := Int.le_refl
  le_trans := fun h1 h2 => Int.le_trans h1 h2
  le_antisymm := fun h1 h2 => Int.le_antisymm h1 h2
  le_total := Int.le_total
  zero_lt_one := ⟨by omega, by omega⟩
  add_le_add_left := fun c h => Int.add_le_add_left h c
  mul_nonneg := fun h1 h2 => Int.mul_nonneg h1 h2
  mul_pos := fun {a b} h1 h2 =>
    ⟨Int.mul_nonneg h1.1 h2.1, fun h => by
      have ha : 0 < a := by omega
      have hb : 0 < b := by omega
      have hm : 0 < a * b := Int.mul_pos ha hb
      omega⟩

/-! ### Exact rationals `Q` via `Quotient` over `Int × {d : Int // 0 < d}` -/

structure QRaw where
  num : Int
  den : Int
  den_pos : 0 < den

def qRel (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

private theorem qRel_refl (a : QRaw) : qRel a a := rfl
private theorem qRel_symm {a b : QRaw} (h : qRel a b) : qRel b a := h.symm
private theorem qRel_trans {a b c : QRaw} (h1 : qRel a b) (h2 : qRel b c) : qRel a c := by
  unfold qRel at *
  have hb : b.den ≠ 0 := by have := b.den_pos; omega
  have h : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h

instance qSetoid : Setoid QRaw where
  r := qRel
  iseqv := ⟨qRel_refl, qRel_symm, qRel_trans⟩

abbrev Q : Type := Quotient qSetoid

namespace Q

def mk (n d : Int) (hd : 0 < d) : Q := Quotient.mk qSetoid ⟨n, d, hd⟩

def ofInt (n : Int) : Q := mk n 1 (by omega)

theorem sound {a b : QRaw} (h : a.num * b.den = b.num * a.den) :
    Quotient.mk qSetoid a = Quotient.mk qSetoid b := Quotient.sound h

theorem mk_eq_iff (a b : QRaw) :
    Quotient.mk qSetoid a = Quotient.mk qSetoid b ↔ a.num * b.den = b.num * a.den :=
  ⟨Quotient.exact, sound⟩

def add : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.den + b.num * a.den) (a.den * b.den) (Int.mul_pos a.den_pos b.den_pos))
    (fun a1 b1 a2 b2 ha hb => sound (by
      dsimp only
      have h1 : a1.num * a2.den = a2.num * a1.den := ha
      have h2 : b1.num * b2.den = b2.num * b1.den := hb
      calc (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by
            rw [Int.add_mul]
            congr 1
            · rw [Int.mul_assoc a1.num, Int.mul_assoc a1.num, Int.mul_comm b1.den (a2.den * b2.den),
                  Int.mul_assoc a2.den b2.den b1.den, Int.mul_comm b2.den b1.den]
            · rw [Int.mul_assoc b1.num, Int.mul_assoc b1.num, Int.mul_comm a1.den (a2.den * b2.den),
                  Int.mul_assoc a2.den b2.den a1.den, Int.mul_comm a2.den (b2.den * a1.den),
                  Int.mul_assoc b2.den a1.den a2.den]
        _ = (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by
            rw [h1, h2]
        _ = (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) := by
            rw [Int.add_mul]
            congr 1
            · rw [Int.mul_assoc a2.num, Int.mul_assoc a2.num, Int.mul_comm b2.den (a1.den * b1.den),
                  Int.mul_assoc a1.den b1.den b2.den]
            · rw [Int.mul_assoc b2.num, Int.mul_assoc b2.num, Int.mul_comm a2.den (a1.den * b1.den),
                  Int.mul_assoc a1.den b1.den a2.den, Int.mul_comm b1.den (a1.den * a2.den),
                  Int.mul_assoc a1.den a2.den b1.den, Int.mul_comm a2.den b1.den]))

def neg : Q → Q :=
  Quotient.lift (fun a => mk (-a.num) a.den a.den_pos) (fun a b h => sound (by
    dsimp only
    rw [Int.neg_mul, Int.neg_mul, h]))

def mul : Q → Q → Q :=
  Quotient.lift₂
    (fun a b => mk (a.num * b.num) (a.den * b.den) (Int.mul_pos a.den_pos b.den_pos))
    (fun a1 b1 a2 b2 ha hb => sound (by
      dsimp only
      have h1 : a1.num * a2.den = a2.num * a1.den := ha
      have h2 : b1.num * b2.den = b2.num * b1.den := hb
      calc (a1.num * b1.num) * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.num * b2.den) := by
            rw [Int.mul_assoc a1.num, Int.mul_assoc a1.num, Int.mul_comm b1.num (a2.den * b2.den),
                Int.mul_assoc a2.den b2.den b1.num, Int.mul_comm b2.den b1.num]
        _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [h1, h2]
        _ = (a2.num * b2.num) * (a1.den * b1.den) := by
            rw [Int.mul_assoc a2.num, Int.mul_assoc a2.num, Int.mul_comm a1.den (b2.num * b1.den),
                Int.mul_assoc b2.num b1.den a1.den, Int.mul_comm b1.den a1.den]))

def le : Q → Q → Prop :=
  Quotient.lift₂ (fun a b => a.num * b.den ≤ b.num * a.den)
    (fun a1 b1 a2 b2 ha hb => propext (by
      have h1 : a1.num * a2.den = a2.num * a1.den := ha
      have h2 : b1.num * b2.den = b2.num * b1.den := hb
      have hd1 : 0 < a1.den * b1.den := Int.mul_pos a1.den_pos b1.den_pos
      have hd2 : 0 < a2.den * b2.den := Int.mul_pos a2.den_pos b2.den_pos
      constructor <;> intro h
      · have hm := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ a2.den * b2.den)
        have hL : (a2.num * b2.den) * (a1.den * b1.den) ≤ (b2.num * a2.den) * (a1.den * b1.den) := by
          have eqL : (a2.num * b2.den) * (a1.den * b1.den) = (a1.num * b1.den) * (a2.den * b2.den) := by
            calc (a2.num * b2.den) * (a1.den * b1.den)
                = (a2.num * a1.den) * (b1.den * b2.den) := by
                  rw [Int.mul_assoc a2.num, Int.mul_assoc a2.num, Int.mul_comm b2.den (a1.den * b1.den),
                      Int.mul_assoc a1.den b1.den b2.den]
              _ = (a1.num * a2.den) * (b1.den * b2.den) := by rw [← h1]
              _ = (a1.num * b1.den) * (a2.den * b2.den) := by
                  rw [Int.mul_assoc a1.num, Int.mul_assoc a1.num, Int.mul_comm a2.den (b1.den * b2.den),
                      Int.mul_assoc b1.den b2.den a2.den, Int.mul_comm b2.den a2.den]
          have eqR : (b2.num * a2.den) * (a1.den * b1.den) = (b1.num * a1.den) * (a2.den * b2.den) := by
            calc (b2.num * a2.den) * (a1.den * b1.den)
                = (b2.num * b1.den) * (a1.den * a2.den) := by
                  rw [Int.mul_assoc b2.num, Int.mul_assoc b2.num, Int.mul_comm a2.den (a1.den * b1.den),
                      Int.mul_assoc a1.den b1.den a2.den, Int.mul_comm a1.den (b1.den * a2.den),
                      Int.mul_assoc b1.den a2.den a1.den, Int.mul_comm a2.den a1.den]
              _ = (b1.num * b2.den) * (a1.den * a2.den) := by rw [← h2]
              _ = (b1.num * a1.den) * (a2.den * b2.den) := by
                  rw [Int.mul_assoc b1.num, Int.mul_assoc b1.num, Int.mul_comm b2.den (a1.den * a2.den),
                      Int.mul_assoc a1.den a2.den b2.den]
          rw [eqL, eqR]; exact hm
        exact Int.le_of_mul_le_mul_right hL hd1
      · have hm := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ a1.den * b1.den)
        have hL : (a1.num * b1.den) * (a2.den * b2.den) ≤ (b1.num * a1.den) * (a2.den * b2.den) := by
          have eqL : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
            calc (a1.num * b1.den) * (a2.den * b2.den)
                = (a1.num * a2.den) * (b1.den * b2.den) := by
                  rw [Int.mul_assoc a1.num, Int.mul_assoc a1.num, Int.mul_comm b1.den (a2.den * b2.den),
                      Int.mul_assoc a2.den b2.den b1.den, Int.mul_comm b2.den b1.den]
              _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [h1]
              _ = (a2.num * b2.den) * (a1.den * b1.den) := by
                  rw [Int.mul_assoc a2.num, Int.mul_assoc a2.num, Int.mul_comm a1.den (b1.den * b2.den),
                      Int.mul_assoc b1.den b2.den a1.den, Int.mul_comm b1.den (b2.den * a1.den),
                      Int.mul_assoc b2.den a1.den b1.den]
          have eqR : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
            calc (b1.num * a1.den) * (a2.den * b2.den)
                = (b1.num * b2.den) * (a1.den * a2.den) := by
                  rw [Int.mul_assoc b1.num, Int.mul_assoc b1.num, Int.mul_comm a1.den (a2.den * b2.den),
                      Int.mul_assoc a2.den b2.den a1.den, Int.mul_comm a2.den (b2.den * a1.den),
                      Int.mul_assoc b2.den a1.den a2.den]
              _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [h2]
              _ = (b2.num * a2.den) * (a1.den * b1.den) := by
                  rw [Int.mul_assoc b2.num, Int.mul_assoc b2.num, Int.mul_comm b1.den (a1.den * a2.den),
                      Int.mul_assoc a1.den a2.den b1.den, Int.mul_comm a1.den (a2.den * b1.den),
                      Int.mul_assoc a2.den b1.den a1.den, Int.mul_comm b1.den a1.den]
          rw [eqL, eqR]; exact hm
        exact Int.le_of_mul_le_mul_right hL hd2))

def leBool : Q → Q → Bool :=
  Quotient.lift₂ (fun a b => decide (a.num * b.den ≤ b.num * a.den))
    (fun a1 b1 a2 b2 ha hb => by
      have hq : le (Quotient.mk qSetoid a1) (Quotient.mk qSetoid b1) =
                le (Quotient.mk qSetoid a2) (Quotient.mk qSetoid b2) := by
        rw [sound ha, sound hb]
      have hiff : (a1.num * b1.den ≤ b1.num * a1.den) ↔ (a2.num * b2.den ≤ b2.num * a2.den) :=
        eq_iff_iff.1 hq
      by_cases h : a1.num * b1.den ≤ b1.num * a1.den
      · simp [h, hiff.1 h]
      · simp [h, mt hiff.2 h])

theorem leBool_eq_true_iff (x y : Q) : leBool x y = true ↔ le x y := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b => exact decide_eq_true_iff

instance decLe : ∀ x y : Q, Decidable (le x y) := fun x y =>
  if h : leBool x y = true then isTrue ((leBool_eq_true_iff x y).1 h)
  else isFalse (fun hle => h ((leBool_eq_true_iff x y).2 hle))

theorem add_assoc (x y z : Q) : add (add x y) z = add x (add y z) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        apply sound
        dsimp only
        simp only [Int.add_mul]
        have t1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
                  a.num * (b.den * c.den) * (a.den * b.den * c.den) := by
          rw [Int.mul_assoc a.num b.den c.den, Int.mul_assoc a.den b.den c.den]
        have t2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
                  b.num * c.den * a.den * (a.den * b.den * c.den) := by
          rw [Int.mul_assoc b.num a.den c.den, Int.mul_comm a.den c.den, ← Int.mul_assoc b.num c.den a.den,
              Int.mul_assoc a.den b.den c.den]
        have t3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
                  c.num * b.den * a.den * (a.den * b.den * c.den) := by
          ac_rfl
        rw [t1, t2, t3, Int.add_assoc]

theorem add_comm (x y : Q) : add x y = add y x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply sound; dsimp only
      rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]

theorem zero_add (x : Q) : add (ofInt 0) x = x := by
  induction x using Quotient.ind with
  | _ a =>
    apply sound; dsimp only [ofInt]
    simp [Int.zero_mul, Int.zero_add, Int.one_mul, Int.mul_one]

theorem add_left_neg (x : Q) : add (neg x) x = ofInt 0 := by
  induction x using Quotient.ind with
  | _ a =>
    apply sound; dsimp only [ofInt]
    rw [Int.neg_mul, Int.mul_one, Int.add_left_neg, Int.zero_mul]

theorem mul_assoc (x y z : Q) : mul (mul x y) z = mul x (mul y z) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        apply sound; dsimp only
        rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc a.den b.den c.den]

theorem mul_comm (x y : Q) : mul x y = mul y x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply sound; dsimp only
      rw [Int.mul_comm a.num b.num, Int.mul_comm a.den b.den]

theorem one_mul (x : Q) : mul (ofInt 1) x = x := by
  induction x using Quotient.ind with
  | _ a =>
    apply sound; dsimp only [ofInt]
    simp [Int.one_mul]

theorem left_distrib (x y z : Q) : mul x (add y z) = add (mul x y) (mul x z) := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c =>
        apply sound; dsimp only
        simp only [Int.mul_add, Int.add_mul]
        have s1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
            (a.num * b.num) * (a.den * c.den) * (a.den * (b.den * c.den)) := by
          ac_rfl
        have s2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
            (a.num * c.num) * (a.den * b.den) * (a.den * (b.den * c.den)) := by
          ac_rfl
        rw [s1, s2]

def orderedDomain : OrderedDomain Q where
  zero := ofInt 0
  one := ofInt 1
  add := add
  neg := neg
  mul := mul
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := add_left_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib
  le := le
  decLe := decLe
  le_refl := fun x => by
    induction x using Quotient.ind with
    | _ a => exact Int.le_refl _
  le_trans := fun {x y z} h1 h2 => by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        induction z using Quotient.ind with
        | _ c =>
          change a.num * b.den ≤ b.num * a.den at h1
          change b.num * c.den ≤ c.num * b.den at h2
          change a.num * c.den ≤ c.num * a.den
          have hc0 : 0 ≤ c.den := by have := c.den_pos; omega
          have ha0 : 0 ≤ a.den := by have := a.den_pos; omega
          have hm1 := Int.mul_le_mul_of_nonneg_right h1 hc0
          have hm2 := Int.mul_le_mul_of_nonneg_right h2 ha0
          have hmid : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
            rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
          rw [hmid] at hm1
          have hcomb := Int.le_trans hm1 hm2
          have hL : (a.num * b.den) * c.den = (a.num * c.den) * b.den := by
            rw [Int.mul_assoc, Int.mul_comm b.den c.den, ← Int.mul_assoc]
          have hR : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
            rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
          rw [hL, hR] at hcomb
          exact Int.le_of_mul_le_mul_right hcomb b.den_pos
  le_antisymm := fun {x y} h1 h2 => by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        change a.num * b.den ≤ b.num * a.den at h1
        change b.num * a.den ≤ a.num * b.den at h2
        exact sound (Int.le_antisymm h1 h2)
  le_total := fun x y => by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b => exact Int.le_total _ _
  zero_lt_one := ⟨by change (0 : Int) * 1 ≤ 1 * 1; omega, fun h => by
    have heq : (0 : Int) * 1 = 1 * 1 := Quotient.exact h
    omega⟩
  add_le_add_left := fun {x y} z h => by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        induction z using Quotient.ind with
        | _ c =>
          change a.num * b.den ≤ b.num * a.den at h
          change (c.num * a.den + a.num * c.den) * (c.den * b.den) ≤
                 (c.num * b.den + b.num * c.den) * (c.den * a.den)
          simp only [Int.add_mul]
          have h1 : c.num * a.den * (c.den * b.den) = c.num * b.den * (c.den * a.den) := by
            rw [Int.mul_assoc c.num, Int.mul_assoc c.num, Int.mul_comm a.den (c.den * b.den),
                Int.mul_assoc c.den b.den a.den, Int.mul_comm b.den a.den, ← Int.mul_assoc c.den,
                Int.mul_comm (c.den * a.den) b.den]
          have h2 : a.num * c.den * (c.den * b.den) ≤ b.num * c.den * (c.den * a.den) := by
            have hc0 : 0 ≤ c.den := by have := c.den_pos; omega
            have hm := Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg hc0 hc0)
            have eqL : a.num * b.den * (c.den * c.den) = a.num * c.den * (c.den * b.den) := by
              rw [Int.mul_assoc a.num, Int.mul_assoc a.num, Int.mul_comm b.den (c.den * c.den),
                  Int.mul_assoc c.den c.den b.den]
            have eqR : b.num * a.den * (c.den * c.den) = b.num * c.den * (c.den * a.den) := by
              rw [Int.mul_assoc b.num, Int.mul_assoc b.num, Int.mul_comm a.den (c.den * c.den),
                  Int.mul_assoc c.den c.den a.den]
            rw [← eqL, ← eqR]; exact hm
          rw [h1]
          exact Int.add_le_add_left h2 _
  mul_nonneg := fun {x y} h1 h2 => by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        change (0 : Int) * a.den ≤ a.num * 1 at h1
        change (0 : Int) * b.den ≤ b.num * 1 at h2
        change (0 : Int) * (a.den * b.den) ≤ (a.num * b.num) * 1
        have ha : 0 ≤ a.num := by omega
        have hb : 0 ≤ b.num := by omega
        have hm := Int.mul_nonneg ha hb
        omega
  mul_pos := fun {x y} h1 h2 => by
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        have h1le : (0 : Int) * a.den ≤ a.num * 1 := h1.1
        have h2le : (0 : Int) * b.den ≤ b.num * 1 := h2.1
        have ha_ne : a.num ≠ 0 := fun h0 => h1.2 (sound (by dsimp [ofInt, mk]; rw [h0]; omega))
        have hb_ne : b.num ≠ 0 := fun h0 => h2.2 (sound (by dsimp [ofInt, mk]; rw [h0]; omega))
        have hpos : 0 < a.num * b.num := Int.mul_pos (by omega) (by omega)
        refine ⟨?_, ?_⟩
        · change (0 : Int) * (a.den * b.den) ≤ (a.num * b.num) * 1; omega
        · intro heq
          have h0 : (0 : Int) * (a.den * b.den) = (a.num * b.num) * 1 := Quotient.exact heq
          omega

end Q

/-! ## Section 2: `RigiditySemiring`, exact bifurcation, trichotomy, and finite-Boolean theorem -/

structure RigiditySemiring (Γ : Type u) where
  zero : Γ
  one : Γ
  add : Γ → Γ → Γ
  mul : Γ → Γ → Γ
  le : Γ → Γ → Prop
  decLe : ∀ a b, Decidable (le a b)
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  zero_le : ∀ a, le zero a
  zero_lt_one : le zero one ∧ zero ≠ one
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  mul_le_mul_left : ∀ {a b} c, le a b → le (mul c a) (mul c b)
  mul_cancel_left : ∀ {c a b}, (le zero c ∧ zero ≠ c) → mul c a = mul c b → a = b

namespace RigiditySemiring

variable {Γ : Type u} (S : RigiditySemiring Γ)

def lt (a b : Γ) : Prop := S.le a b ∧ a ≠ b

def smax (a b : Γ) : Γ := match S.decLe a b with | isTrue _ => b | isFalse _ => a

def Idempotent : Prop := S.add S.one S.one = S.one

def AddCancellative : Prop := ∀ a b c, S.add a c = S.add b c → a = b

theorem add_zero (a : Γ) : S.add a S.zero = a := by
  rw [S.add_comm, S.zero_add]

theorem mul_one (a : Γ) : S.mul a S.one = a := by
  rw [S.mul_comm, S.one_mul]

theorem mul_zero (a : Γ) : S.mul a S.zero = S.zero := by
  rw [S.mul_comm, S.zero_mul]

theorem right_distrib (a b c : Γ) : S.mul (S.add a b) c = S.add (S.mul a c) (S.mul b c) := by
  rw [S.mul_comm, S.left_distrib, S.mul_comm c a, S.mul_comm c b]

theorem le_add_right (a b : Γ) : S.le a (S.add a b) := by
  have h := S.add_le_add_left a (S.zero_le b)
  rw [S.add_zero] at h
  exact h

theorem le_add_left (a b : Γ) : S.le b (S.add a b) := by
  rw [S.add_comm]
  exact S.le_add_right b a

theorem add_le_add {a b c d : Γ} (h1 : S.le a b) (h2 : S.le c d) :
    S.le (S.add a c) (S.add b d) := by
  have hL : S.le (S.add a c) (S.add b c) := by
    rw [S.add_comm a c, S.add_comm b c]
    exact S.add_le_add_left c h1
  exact S.le_trans hL (S.add_le_add_left b h2)

theorem mul_le_mul {a b c d : Γ} (h1 : S.le a b) (h2 : S.le c d) :
    S.le (S.mul a c) (S.mul b d) := by
  have hL : S.le (S.mul a c) (S.mul b c) := by
    rw [S.mul_comm a c, S.mul_comm b c]
    exact S.mul_le_mul_left c h1
  exact S.le_trans hL (S.mul_le_mul_left b h2)

theorem le_smax_left (a b : Γ) : S.le a (S.smax a b) := by
  unfold smax
  cases h : S.decLe a b with
  | isTrue hle => exact hle
  | isFalse _ => exact S.le_refl a

theorem le_smax_right (a b : Γ) : S.le b (S.smax a b) := by
  unfold smax
  cases h : S.decLe a b with
  | isTrue _ => exact S.le_refl b
  | isFalse hnot =>
    cases S.le_total a b with
    | inl hle => exact False.elim (hnot hle)
    | inr hge => exact hge

theorem smax_le_iff (a b c : Γ) : S.le (S.smax a b) c ↔ S.le a c ∧ S.le b c := by
  constructor
  · intro h
    exact ⟨S.le_trans (S.le_smax_left a b) h, S.le_trans (S.le_smax_right a b) h⟩
  · intro ⟨ha, hb⟩
    unfold smax
    cases S.decLe a b with
    | isTrue _ => exact hb
    | isFalse _ => exact ha

theorem smax_eq_right {a b : Γ} (h : S.le a b) : S.smax a b = b := by
  apply S.le_antisymm
  · exact (S.smax_le_iff a b b).2 ⟨h, S.le_refl b⟩
  · exact S.le_smax_right a b

theorem smax_eq_left {a b : Γ} (h : S.le b a) : S.smax a b = a := by
  apply S.le_antisymm
  · exact (S.smax_le_iff a b a).2 ⟨S.le_refl a, h⟩
  · exact S.le_smax_left a b

theorem idempotent_iff_add_eq_max :
    S.Idempotent ↔ ∀ a b, S.add a b = S.smax a b := by
  constructor
  · intro hid a b
    have hself : ∀ x, S.add x x = x := fun x => by
      calc S.add x x = S.add (S.mul x S.one) (S.mul x S.one) := by rw [S.mul_one]
        _ = S.mul x (S.add S.one S.one) := (S.left_distrib x S.one S.one).symm
        _ = S.mul x S.one := by rw [hid]
        _ = x := S.mul_one x
    cases S.le_total a b with
    | inl hab =>
      rw [S.smax_eq_right hab]
      apply S.le_antisymm
      · have h1 := S.add_le_add hab (S.le_refl b)
        rw [hself b] at h1
        exact h1
      · exact S.le_add_left a b
    | inr hba =>
      rw [S.smax_eq_left hba]
      apply S.le_antisymm
      · have h1 := S.add_le_add (S.le_refl a) hba
        rw [hself a] at h1
        exact h1
      · exact S.le_add_right a b
  · intro h
    have h1 := h S.one S.one
    rw [S.smax_eq_left (S.le_refl S.one)] at h1
    exact h1

theorem strict_two_iff_strict_double :
    S.lt S.one (S.add S.one S.one) ↔ ∀ a, S.lt S.zero a → S.lt a (S.add a a) := by
  constructor
  · intro h2 a ha
    refine ⟨S.le_add_right a a, ?_⟩
    intro heq
    have hmul : S.mul a S.one = S.mul a (S.add S.one S.one) := by
      rw [S.left_distrib, S.mul_one]
      exact heq
    exact h2.2 (S.mul_cancel_left ha hmul)
  · intro h
    exact h S.one S.zero_lt_one

theorem idempotent_not_addCancellative : ¬ (S.Idempotent ∧ S.AddCancellative) := by
  intro ⟨hid, hcan⟩
  have h : S.add S.one S.one = S.add S.zero S.one := by
    rw [hid, S.zero_add]
  exact S.zero_lt_one.2 (hcan S.one S.zero S.one h).symm

theorem semiring_trichotomy :
    S.Idempotent ∨ (¬ S.Idempotent ∧ S.AddCancellative) ∨ (¬ S.Idempotent ∧ ¬ S.AddCancellative) := by
  by_cases hid : S.Idempotent
  · exact Or.inl hid
  · by_cases hcan : S.AddCancellative
    · exact Or.inr (Or.inl ⟨hid, hcan⟩)
    · exact Or.inr (Or.inr ⟨hid, hcan⟩)

theorem polarization_impossible_in_positive_semiring : ¬ ∃ u, S.add S.one u = S.zero := by
  intro ⟨u, hu⟩
  have h1 : S.le S.one S.zero := by
    have := S.le_add_right S.one u
    rw [hu] at this
    exact this
  exact S.zero_lt_one.2 (S.le_antisymm S.zero_lt_one.1 h1)

def spow (S : RigiditySemiring Γ) (a : Γ) : Nat → Γ
  | 0 => S.one
  | n + 1 => S.mul (spow S a n) a

theorem spow_pos {a : Γ} (ha : S.lt S.zero a) (n : Nat) : S.lt S.zero (S.spow a n) := by
  induction n with
  | zero => exact S.zero_lt_one
  | succ n ih =>
    refine ⟨S.zero_le _, ?_⟩
    intro h0
    have hm : S.mul (S.spow a n) a = S.mul (S.spow a n) S.zero := by
      rw [S.mul_zero]; exact h0.symm
    exact ha.2 (S.mul_cancel_left ih hm).symm

theorem spow_le_spow {a b : Γ} (h : S.le a b) (n : Nat) : S.le (S.spow a n) (S.spow b n) := by
  induction n with
  | zero => exact S.le_refl S.one
  | succ n ih => exact S.mul_le_mul ih h

def ssum (S : RigiditySemiring Γ) : (n : Nat) → (Nat → Γ) → Γ
  | 0, _ => S.zero
  | n + 1, f => S.add (ssum S n f) (f n)

theorem ssum_le_ssum {n : Nat} {f g : Nat → Γ} (h : ∀ k, k < n → S.le (f k) (g k)) :
    S.le (S.ssum n f) (S.ssum n g) := by
  induction n with
  | zero => exact S.le_refl S.zero
  | succ n ih =>
    exact S.add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem ssum_le_of_idempotent (hid : S.Idempotent) {n : Nat} {f : Nat → Γ} {m : Γ}
    (h : ∀ k, k < n → S.le (f k) m) : S.le (S.ssum n f) m := by
  induction n with
  | zero => exact S.zero_le m
  | succ n ih =>
    simp only [ssum]
    rw [(S.idempotent_iff_add_eq_max).1 hid]
    exact (S.smax_le_iff _ _ m).2
      ⟨ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)⟩

/-! ### Finite `RigiditySemiring` is Boolean (`{0, 1}`) -/

private def myDedup {α : Type u} [DecidableEq α] : List α → List α
  | [] => []
  | a :: t => if a ∈ t then myDedup t else a :: myDedup t

private theorem mem_myDedup {α : Type u} [DecidableEq α] :
    ∀ (l : List α) (x : α), x ∈ myDedup l ↔ x ∈ l := by
  intro l x
  induction l with
  | nil => simp [myDedup]
  | cons a t ih =>
    simp only [myDedup]
    split
    · rename_i hat
      rw [ih, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h; cases h with | inl e => exact e ▸ hat | inr hm => exact hm
    · rw [List.mem_cons, ih, List.mem_cons]

private theorem nodup_myDedup {α : Type u} [DecidableEq α] :
    ∀ l : List α, (myDedup l).Nodup := by
  intro l
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    simp only [myDedup]
    split
    · exact ih
    · rename_i hnot
      exact List.nodup_cons.2 ⟨fun hm => hnot ((mem_myDedup t a).1 hm), ih⟩

private theorem nodup_length_le_of_subset {α : Type u} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x, x ∈ l1 → x ∈ l2) → l1.length ≤ l2.length := by
  intro l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro l2 hnd hsub
    have ha_in : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hnd_t : t.Nodup := (List.nodup_cons.1 hnd).2
    have ha_not_t : a ∉ t := (List.nodup_cons.1 hnd).1
    let l2' := l2.erase a
    have hsub' : ∀ x, x ∈ t → x ∈ l2' := by
      intro x hx
      have hne : x ≠ a := fun e => ha_not_t (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem a hx))
    have hlen_t := ih hnd_t hsub'
    have hlen_erase : l2'.length = l2.length - 1 := List.length_erase_of_mem ha_in
    have hpos : 0 < l2.length := List.length_pos_of_mem ha_in
    simp only [List.length_cons]
    omega

private theorem mem_of_nodup_subset_eq_length {α : Type u} [DecidableEq α]
    {l1 l2 : List α} (hnd : l1.Nodup) (hsub : ∀ x, x ∈ l1 → x ∈ l2)
    (hlen : l1.length = l2.length) {y : α} (hy : y ∈ l2) : y ∈ l1 := by
  by_cases h : y ∈ l1
  · exact h
  · have hnd' : (y :: l1).Nodup := List.nodup_cons.2 ⟨h, hnd⟩
    have hsub' : ∀ x, x ∈ y :: l1 → x ∈ l2 := by
      intro x hx
      cases List.mem_cons.1 hx with
      | inl e => exact e ▸ hy
      | inr hm => exact hsub x hm
    have hle := nodup_length_le_of_subset hnd' hsub'
    simp only [List.length_cons] at hle
    omega

theorem finite_rigidity_semiring_boolean (L : List Γ) (hL : ∀ x : Γ, x ∈ L) :
    (∀ x : Γ, x = S.zero ∨ x = S.one) ∧ S.Idempotent := by
  classical
  let U := myDedup L
  have hU_nd : U.Nodup := nodup_myDedup L
  have hU_mem : ∀ x : Γ, x ∈ U := fun x => (mem_myDedup L x).2 (hL x)
  have hinv : ∀ c : Γ, S.lt S.zero c → ∃ x : Γ, S.mul c x = S.one := by
    intro c hc
    let f : Γ → Γ := fun x => S.mul c x
    have hf_inj : ∀ x y, f x = f y → x = y := fun x y h => S.mul_cancel_left hc h
    have hmap_nd : (U.map f).Nodup :=
      List.Pairwise.map f (fun a b hne heq => hne (hf_inj a b heq)) hU_nd
    have hmap_sub : ∀ y, y ∈ U.map f → y ∈ U := fun y _ => hU_mem y
    have hmap_len : (U.map f).length = U.length := List.length_map ..
    have h1_in : S.one ∈ U.map f :=
      mem_of_nodup_subset_eq_length hmap_nd hmap_sub hmap_len (hU_mem S.one)
    rcases List.mem_map.1 h1_in with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  have hno_unit_sub : ∀ a : Γ, S.lt S.zero a → S.le S.one a := by
    intro a ha
    cases S.le_total S.one a with
    | inl h => exact h
    | inr hle =>
      by_cases heq : a = S.one
      · exact heq ▸ S.le_refl S.one
      · have hlt : S.lt a S.one := ⟨hle, heq⟩
        have hstrict : ∀ m n : Nat, m < n → S.lt (S.spow a n) (S.spow a m) := by
          intro m n hmn
          have hstep : ∀ k : Nat, S.lt (S.spow a (k + 1)) (S.spow a k) := by
            intro k
            have hle_k : S.le (S.spow a (k + 1)) (S.spow a k) := by
              have := S.mul_le_mul_left (S.spow a k) hlt.1
              rw [S.mul_one] at this
              exact this
            refine ⟨hle_k, ?_⟩
            intro heqk
            have hcancel : S.mul (S.spow a k) a = S.mul (S.spow a k) S.one := by
              rw [S.mul_one]; exact heqk
            exact hlt.2 (S.mul_cancel_left (S.spow_pos ha k) hcancel)
          induction n with
          | zero => omega
          | succ n ih =>
            by_cases hmn' : m = n
            · subst hmn'; exact hstep m
            · have hm_lt : m < n := by omega
              have h1 := hstep n
              have h2 := ih hm_lt
              exact ⟨S.le_trans h1.1 h2.1, fun e => h2.2 (S.le_antisymm h2.1 (e ▸ h1.1))⟩
        have hinj : ∀ m n : Nat, S.spow a m = S.spow a n → m = n := by
          intro m n heqm
          by_cases hlt_mn : m < n
          · exact False.elim ((hstrict m n hlt_mn).2 heqm.symm)
          · by_cases hgt_mn : n < m
            · exact False.elim ((hstrict n m hgt_mn).2 heqm)
            · omega
        let idx := List.range (U.length + 1)
        have hidx_nd : idx.Nodup := List.nodup_range
        have hp_nd : (idx.map (S.spow a)).Nodup :=
          List.Pairwise.map (S.spow a) (fun m n hne heq => hne (hinj m n heq)) hidx_nd
        have hp_sub : ∀ y, y ∈ idx.map (S.spow a) → y ∈ U := fun y _ => hU_mem y
        have hle_len := nodup_length_le_of_subset hp_nd hp_sub
        simp only [idx, List.length_map, List.length_range] at hle_len
        omega
  have hbool : ∀ x : Γ, x = S.zero ∨ x = S.one := by
    intro x
    by_cases hx0 : x = S.zero
    · exact Or.inl hx0
    · right
      have hxpos : S.lt S.zero x := ⟨S.zero_le x, fun e => hx0 e.symm⟩
      have h1x : S.le S.one x := hno_unit_sub x hxpos
      rcases hinv x hxpos with ⟨y, hxy⟩
      have hypos : S.lt S.zero y := by
        refine ⟨S.zero_le y, fun e => ?_⟩
        rw [← e, S.mul_zero] at hxy
        exact S.zero_lt_one.2 hxy
      have h1y : S.le S.one y := hno_unit_sub y hypos
      have hx1 : S.le x S.one := by
        have := S.mul_le_mul_left x h1y
        rw [S.mul_one, hxy] at this
        exact this
      exact S.le_antisymm hx1 h1x
  refine ⟨hbool, ?_⟩
  cases hbool (S.add S.one S.one) with
  | inl h0 =>
    exact False.elim (S.polarization_impossible_in_positive_semiring ⟨S.one, h0⟩)
  | inr h1 => exact h1

end RigiditySemiring

/-! ## Section 3: The three canonical `RigiditySemiring` instances (inhabiting all 3 regimes) -/

/-! ### Regime I (Idempotent): `TropTarget` = `Option Int` (`none = -∞`, `some k` encodes `p^k`) -/

abbrev TropTarget := Option Int

namespace TropTarget

def tadd : TropTarget → TropTarget → TropTarget
  | none, y => y
  | x, none => x
  | some a, some b => some (max a b)

def tmul : TropTarget → TropTarget → TropTarget
  | none, _ => none
  | _, none => none
  | some a, some b => some (a + b)

def tle : TropTarget → TropTarget → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a ≤ b

def decTle : ∀ a b : TropTarget, Decidable (tle a b)
  | none, _ => isTrue trivial
  | some _, none => isFalse id
  | some a, some b => inferInstanceAs (Decidable (a ≤ b))

def rigiditySemiring : RigiditySemiring TropTarget where
  zero := none
  one := some 0
  add := tadd
  mul := tmul
  le := tle
  decLe := decTle
  add_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tadd]
  add_comm := fun a b => by
    cases a <;> cases b <;> simp [tadd]
    omega
  zero_add := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tmul]
    omega
  mul_comm := fun a b => by
    cases a <;> cases b <;> simp [tmul]
    omega
  one_mul := fun a => by
    cases a <;> simp [tmul]
  zero_mul := fun a => by cases a <;> rfl
  left_distrib := fun a b c => by
    cases a <;> cases b <;> cases c <;> simp [tadd, tmul]
  le_refl := fun a => by cases a <;> simp [tle]
  le_trans := fun {a b c} h1 h2 => by
    cases a <;> cases b <;> cases c <;> simp [tle] at h1 h2 ⊢
    omega
  le_antisymm := fun {a b} h1 h2 => by
    cases a <;> cases b <;> simp [tle] at h1 h2 ⊢
    omega
  le_total := fun a b => by
    cases a <;> cases b <;> simp [tle]
    exact Int.le_total _ _
  zero_le := fun _ => trivial
  zero_lt_one := ⟨trivial, by decide⟩
  add_le_add_left := fun {a b} c h => by
    cases a <;> cases b <;> cases c <;> simp [tadd, tle] at h ⊢ <;> omega
  mul_le_mul_left := fun {a b} c h => by
    cases a <;> cases b <;> cases c <;> simp [tmul, tle] at h ⊢
    omega
  mul_cancel_left := fun {c a b} hc h => by
    cases c with
    | none => exact False.elim (hc.2 rfl)
    | some _ =>
      cases a <;> cases b <;> simp [tmul] at h ⊢
      omega

theorem trop_is_idempotent : rigiditySemiring.Idempotent := rfl

end TropTarget

/-! ### Regime II (Non-idempotent, Additively Cancellative): `ArchTarget R` -/

def ArchTarget {R : Type u} (O : OrderedDomain R) : Type u := { x : R // O.le O.zero x }

namespace ArchTarget

variable {R : Type u} (O : OrderedDomain R)

def rigiditySemiring : RigiditySemiring (ArchTarget O) where
  zero := ⟨O.zero, O.le_refl O.zero⟩
  one := ⟨O.one, O.zero_lt_one.1⟩
  add := fun a b => ⟨O.add a.1 b.1, O.add_nonneg a.2 b.2⟩
  mul := fun a b => ⟨O.mul a.1 b.1, O.mul_nonneg a.2 b.2⟩
  le := fun a b => O.le a.1 b.1
  decLe := fun a b => O.decLe a.1 b.1
  add_assoc := fun a b c => Subtype.ext (O.add_assoc a.1 b.1 c.1)
  add_comm := fun a b => Subtype.ext (O.add_comm a.1 b.1)
  zero_add := fun a => Subtype.ext (O.zero_add a.1)
  mul_assoc := fun a b c => Subtype.ext (O.mul_assoc a.1 b.1 c.1)
  mul_comm := fun a b => Subtype.ext (O.mul_comm a.1 b.1)
  one_mul := fun a => Subtype.ext (O.one_mul a.1)
  zero_mul := fun a => Subtype.ext (O.toCommRing.zero_mul a.1)
  left_distrib := fun a b c => Subtype.ext (O.left_distrib a.1 b.1 c.1)
  le_refl := fun a => O.le_refl a.1
  le_trans := fun h1 h2 => O.le_trans h1 h2
  le_antisymm := fun h1 h2 => Subtype.ext (O.le_antisymm h1 h2)
  le_total := fun a b => O.le_total a.1 b.1
  zero_le := fun a => a.2
  zero_lt_one := ⟨O.zero_lt_one.1, fun h => O.zero_lt_one.2 (congrArg Subtype.val h)⟩
  add_le_add_left := fun c h => O.add_le_add_left c.1 h
  mul_le_mul_left := fun c h => O.mul_le_mul_of_nonneg_left c.2 h
  mul_cancel_left := fun {c a b} hc h => by
    have hc_ne : c.1 ≠ O.zero := fun e => hc.2 (Subtype.ext e.symm)
    exact Subtype.ext (O.mul_left_cancel hc_ne (congrArg Subtype.val h))

theorem arch_not_idempotent : ¬ (rigiditySemiring O).Idempotent := by
  intro hid
  have h1 : O.add O.one O.one = O.one := congrArg Subtype.val hid
  have h0 : O.add O.one O.one = O.add O.one O.zero := by rw [h1, O.toCommRing.add_zero]
  exact O.zero_lt_one.2 (O.toCommRing.add_left_cancel h0).symm

theorem arch_addCancellative : (rigiditySemiring O).AddCancellative := by
  intro a b c h
  exact Subtype.ext (O.toCommRing.add_right_cancel (congrArg Subtype.val h))

end ArchTarget

/-! ### Regime III (Non-idempotent, NOT Additively Cancellative): `LeadingTermSemiring` (`Γ₃`) -/

inductive LeadingTermSemiring where
  | zero : LeadingTermSemiring
  | term : (a : Nat) → (ha : 0 < a) → (k : Int) → LeadingTermSemiring

namespace LeadingTermSemiring

def ladd : LeadingTermSemiring → LeadingTermSemiring → LeadingTermSemiring
  | zero, y => y
  | x, zero => x
  | term a ha k, term b _ m => term (a + b) (Nat.add_pos_left ha b) (max k m)

def lmul : LeadingTermSemiring → LeadingTermSemiring → LeadingTermSemiring
  | zero, _ => zero
  | _, zero => zero
  | term a ha k, term b hb m => term (a * b) (Nat.mul_pos ha hb) (k + m)

def lle : LeadingTermSemiring → LeadingTermSemiring → Prop
  | zero, _ => True
  | term _ _ _, zero => False
  | term a _ k, term b _ m => a < b ∨ (a = b ∧ k ≤ m)

def decLle : ∀ x y : LeadingTermSemiring, Decidable (lle x y)
  | zero, _ => isTrue trivial
  | term _ _ _, zero => isFalse id
  | term a _ k, term b _ m => inferInstanceAs (Decidable (a < b ∨ (a = b ∧ k ≤ m)))

def rigiditySemiring : RigiditySemiring LeadingTermSemiring where
  zero := zero
  one := term 1 (by omega) 0
  add := ladd
  mul := lmul
  le := lle
  decLe := decLle
  add_assoc := fun x y z => by
    cases x <;> cases y <;> cases z <;> simp [ladd]
    omega
  add_comm := fun x y => by
    cases x <;> cases y <;> simp [ladd]
    exact ⟨Nat.add_comm .., by omega⟩
  zero_add := fun x => by cases x <;> rfl
  mul_assoc := fun x y z => by
    cases x <;> cases y <;> cases z <;> simp [lmul]
    exact ⟨Nat.mul_assoc .., by omega⟩
  mul_comm := fun x y => by
    cases x <;> cases y <;> simp [lmul]
    exact ⟨Nat.mul_comm .., by omega⟩
  one_mul := fun x => by
    cases x <;> simp [lmul]
  zero_mul := fun x => by cases x <;> rfl
  left_distrib := fun x y z => by
    cases x <;> cases y <;> cases z <;> simp [ladd, lmul]
    exact Nat.mul_add ..
  le_refl := fun x => by
    cases x <;> simp [lle]
  le_trans := fun {x y z} h1 h2 => by
    cases x <;> cases y <;> cases z <;> simp [lle] at h1 h2 ⊢
    omega
  le_antisymm := fun {x y} h1 h2 => by
    cases x <;> cases y <;> simp [lle] at h1 h2 ⊢
    omega
  le_total := fun x y => by
    cases x <;> cases y <;> simp [lle]
    omega
  zero_le := fun _ => trivial
  zero_lt_one := ⟨trivial, fun h => by cases h⟩
  add_le_add_left := fun {x y} z h => by
    cases x <;> cases y <;> cases z <;> simp [ladd, lle] at h ⊢ <;> omega
  mul_le_mul_left := fun {x y} z h => by
    cases x with
    | zero => cases z <;> simp [lmul, lle]
    | term a _ k =>
      cases y with
      | zero => exact False.elim h
      | term b _ m =>
        cases z with
        | zero => simp [lmul, lle]
        | term c hc n =>
          simp only [lmul, lle] at h ⊢
          rcases h with hlt | ⟨heq, hkm⟩
          · exact Or.inl (Nat.mul_lt_mul_of_pos_left hlt hc)
          · subst heq; exact Or.inr ⟨rfl, by omega⟩
  mul_cancel_left := fun {z x y} hz h => by
    cases z with
    | zero => exact False.elim (hz.2 rfl)
    | term c hc _ =>
      cases x <;> cases y <;> simp [lmul] at h ⊢
      rcases h with ⟨h1, _⟩
      exact ⟨Nat.eq_of_mul_eq_mul_left hc h1, by omega⟩

theorem gamma3_not_idempotent : ¬ rigiditySemiring.Idempotent := by
  intro h
  simp [RigiditySemiring.Idempotent, rigiditySemiring, ladd] at h

theorem gamma3_not_addCancellative : ¬ rigiditySemiring.AddCancellative := by
  intro hcan
  let a := term 1 (by omega) 0
  let b := term 1 (by omega) 3
  let c := term 1 (by omega) 5
  have heq : rigiditySemiring.add a c = rigiditySemiring.add b c := by
    simp [rigiditySemiring, ladd, a, b, c]
    omega
  have hab := hcan a b c heq
  simp [a, b] at hab

theorem semiring_trichotomy_all_three_inhabited :
    (TropTarget.rigiditySemiring.Idempotent) ∧
    (¬ (ArchTarget.rigiditySemiring intOrderedDomain).Idempotent ∧
      (ArchTarget.rigiditySemiring intOrderedDomain).AddCancellative) ∧
    (¬ LeadingTermSemiring.rigiditySemiring.Idempotent ∧
      ¬ LeadingTermSemiring.rigiditySemiring.AddCancellative) :=
  ⟨TropTarget.trop_is_idempotent,
   ⟨ArchTarget.arch_not_idempotent intOrderedDomain,
    ArchTarget.arch_addCancellative intOrderedDomain⟩,
   ⟨gamma3_not_idempotent, gamma3_not_addCancellative⟩⟩

end LeadingTermSemiring

/-! ## Section 4: Gauge-level bifurcation (`RingGauge`) and the Universal Binomial Gauge Law -/

structure RingGauge {R : Type u} {Γ : Type v} (C : CommRing R) (S : RigiditySemiring Γ) where
  eval : R → Γ
  map_zero : eval C.zero = S.zero
  map_one : eval C.one = S.one
  map_neg : ∀ x, eval (C.neg x) = eval x
  map_mul : ∀ x y, eval (C.mul x y) = S.mul (eval x) (eval y)
  map_add_le : ∀ x y, S.le (eval (C.add x y)) (S.add (eval x) (eval y))

namespace RingGauge

variable {R : Type u} {Γ : Type v} {C : CommRing R} {S : RigiditySemiring Γ}
variable (N : RingGauge C S)

def NonArchimedean : Prop := ∀ n : Nat, S.le (N.eval (C.natCast n)) S.one

def Archimedean : Prop := S.lt S.one (N.eval (C.natCast 2))

def StrongTriangle : Prop := ∀ x y : R, S.le (N.eval (C.add x y)) (S.smax (N.eval x) (N.eval y))

theorem map_pow (x : R) (n : Nat) : N.eval (C.pow x n) = S.spow (N.eval x) n := by
  induction n with
  | zero => exact N.map_one
  | succ n ih =>
    rw [CommRing.pow_succ, N.map_mul, ih]
    rfl

theorem map_finSum_le (n : Nat) (f : Nat → R) :
    S.le (N.eval (C.finSum n f)) (S.ssum n (fun k => N.eval (f k))) := by
  induction n with
  | zero =>
    rw [CommRing.finSum_zero, N.map_zero]
    exact S.le_refl S.zero
  | succ n ih =>
    rw [CommRing.finSum_succ]
    exact S.le_trans (N.map_add_le _ _) (S.add_le_add ih (S.le_refl _))

theorem idempotent_target_strong_triangle (hid : S.Idempotent) : N.StrongTriangle := by
  intro x y
  have h := N.map_add_le x y
  rw [(S.idempotent_iff_add_eq_max).1 hid] at h
  exact h

theorem idempotent_target_forces_nonArch (hid : S.Idempotent) : N.NonArchimedean := by
  intro n
  induction n with
  | zero =>
    rw [CommRing.natCast_zero, N.map_zero]
    exact S.zero_lt_one.1
  | succ n ih =>
    have hst := N.idempotent_target_strong_triangle hid (C.natCast n) C.one
    rw [N.map_one] at hst
    exact S.le_trans hst ((S.smax_le_iff _ _ S.one).2 ⟨ih, S.le_refl S.one⟩)

theorem strong_triangle_sharp_dominance (hst : N.StrongTriangle) {x y : R}
    (h : S.lt (N.eval y) (N.eval x)) : N.eval (C.add x y) = N.eval x := by
  apply S.le_antisymm
  · have h1 := hst x y
    rw [S.smax_eq_left h.1] at h1
    exact h1
  · have hx : x = C.add (C.add x y) (C.neg y) := by
      rw [C.add_assoc, C.add_right_neg, C.add_zero]
    have h2 := hst (C.add x y) (C.neg y)
    rw [← hx, N.map_neg] at h2
    cases S.le_total (N.eval y) (N.eval (C.add x y)) with
    | inl hle =>
      rw [S.smax_eq_left hle] at h2
      exact h2
    | inr hge =>
      rw [S.smax_eq_right hge] at h2
      exact False.elim (h.2 (S.le_antisymm h.1 h2))

theorem universal_binomial_gauge_law (x y : R) (n : Nat) :
    S.le (N.eval (C.pow (C.add x y) n))
      (S.ssum (n + 1) (fun k =>
        S.mul (N.eval (C.natCast (CommRing.binom n k)))
          (S.mul (S.spow (N.eval x) k) (S.spow (N.eval y) (n - k))))) := by
  rw [C.ring_binomial_theorem x y n]
  have h1 := N.map_finSum_le (n + 1)
    (fun k => C.mul (C.natCast (CommRing.binom n k)) (C.mul (C.pow x k) (C.pow y (n - k))))
  have heq : (fun k => N.eval (C.mul (C.natCast (CommRing.binom n k)) (C.mul (C.pow x k) (C.pow y (n - k))))) =
      (fun k => S.mul (N.eval (C.natCast (CommRing.binom n k)))
        (S.mul (S.spow (N.eval x) k) (S.spow (N.eval y) (n - k)))) := by
    funext k
    rw [N.map_mul, N.map_mul, N.map_pow, N.map_pow]
  rw [heq] at h1
  exact h1

theorem ultrametric_binomial_collapse_idempotent (hid : S.Idempotent) (x y : R) (n : Nat) :
    S.le (N.eval (C.pow (C.add x y) n)) (S.spow (S.smax (N.eval x) (N.eval y)) n) := by
  have h1 := N.universal_binomial_gauge_law x y n
  have hna := N.idempotent_target_forces_nonArch hid
  refine S.le_trans h1 (S.ssum_le_of_idempotent hid ?_)
  intro k hk
  let m := S.smax (N.eval x) (N.eval y)
  have hx : S.le (N.eval x) m := S.le_smax_left _ _
  have hy : S.le (N.eval y) m := S.le_smax_right _ _
  have hpow : S.le (S.mul (S.spow (N.eval x) k) (S.spow (N.eval y) (n - k))) (S.spow m n) := by
    have hsp := S.mul_le_mul (S.spow_le_spow hx k) (S.spow_le_spow hy (n - k))
    have hadd : ∀ a b, S.mul (S.spow m a) (S.spow m b) = S.spow m (a + b) := by
      intro a b
      induction b with
      | zero => exact S.mul_one _
      | succ b ih =>
        rw [Nat.add_succ]
        change S.mul (S.spow m a) (S.mul (S.spow m b) m) = S.mul (S.spow m (a + b)) m
        rw [← S.mul_assoc, ih]
    rw [hadd k (n - k), Nat.add_sub_of_le (Nat.le_of_lt_succ hk)] at hsp
    exact hsp
  have hc := hna (CommRing.binom n k)
  have hm := S.mul_le_mul hc hpow
  rw [S.one_mul] at hm
  exact hm

theorem strong_triangle_binomial_collapse (hst : N.StrongTriangle) (x y : R) (n : Nat) :
    S.le (N.eval (C.pow (C.add x y) n)) (S.spow (S.smax (N.eval x) (N.eval y)) n) := by
  rw [N.map_pow]
  exact S.spow_le_spow (hst x y) n

end RingGauge

/-! ## Section 5: Same-target gauge orthogonality witness (`|·|_∞` vs `|·|_2` into `ArchTarget Q`) -/

def absGauge {R : Type u} (O : OrderedDomain R) :
    RingGauge O.toCommRing (ArchTarget.rigiditySemiring O) where
  eval := fun x => ⟨O.abs x, O.abs_nonneg x⟩
  map_zero := Subtype.ext O.abs_zero
  map_one := Subtype.ext O.abs_one
  map_neg := fun x => Subtype.ext (O.abs_neg x)
  map_mul := fun x y => Subtype.ext (O.abs_mul x y)
  map_add_le := fun x y => O.abs_add_le x y

theorem absGauge_is_archimedean {R : Type u} (O : OrderedDomain R) :
    (absGauge O).Archimedean := by
  have h2 : O.toCommRing.natCast 2 = O.add O.one O.one := by
    simp [CommRing.natCast, O.zero_add]
  have hpos := O.two_pos
  have habs : O.abs (O.toCommRing.natCast 2) = O.add O.one O.one := by
    rw [h2]; exact O.abs_of_nonneg hpos.1
  refine ⟨?_, ?_⟩
  · change O.le O.one (O.abs (O.toCommRing.natCast 2))
    rw [habs]
    have h := O.add_le_add_left O.one O.zero_lt_one.1
    rw [O.toCommRing.add_zero] at h
    exact h
  · intro heq
    have hval : O.one = O.abs (O.toCommRing.natCast 2) := congrArg Subtype.val heq
    rw [habs] at hval
    have h0 : O.add O.one O.zero = O.add O.one O.one := by rw [O.toCommRing.add_zero]; exact hval
    exact O.zero_lt_one.2 (O.toCommRing.add_left_cancel h0)

theorem archimedean_binomial_growth (n : Nat) :
    ((absGauge intOrderedDomain).eval (intOrderedDomain.toCommRing.pow
      (intOrderedDomain.add intOrderedDomain.one intOrderedDomain.one) n)).1 = (2 ^ n : Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change intOrderedDomain.abs (intOrderedDomain.mul
      (intOrderedDomain.toCommRing.pow (intOrderedDomain.add intOrderedDomain.one intOrderedDomain.one) n)
      (intOrderedDomain.add intOrderedDomain.one intOrderedDomain.one)) = 2 ^ (n + 1)
    rw [intOrderedDomain.abs_mul]
    have ih' : intOrderedDomain.abs
      (intOrderedDomain.toCommRing.pow (intOrderedDomain.add intOrderedDomain.one intOrderedDomain.one) n) = 2 ^ n := ih
    rw [ih']
    have h2 : intOrderedDomain.abs (intOrderedDomain.add intOrderedDomain.one intOrderedDomain.one) = 2 := by decide
    rw [h2]
    exact (Int.pow_succ (2 : Int) n).symm

/-! ### Exact 2-adic valuation on `Nat` and `Q` into `ArchTarget Q` -/

def val2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then 1 + val2Aux fuel (n / 2) else 0

def val2 (n : Nat) : Nat := val2Aux n n

private theorem val2Aux_eq_of_ge {fuel1 fuel2 n : Nat} (h1 : n ≤ fuel1) (h2 : n ≤ fuel2)
    (hn : 0 < n) : val2Aux fuel1 n = val2Aux fuel2 n := by
  induction fuel1 generalizing fuel2 n with
  | zero => omega
  | succ f1 ih =>
    cases fuel2 with
    | zero => omega
    | succ f2 =>
      simp only [val2Aux]
      split
      · rename_i heven
        have hpos : 0 < n / 2 := by omega
        have hlt1 : n / 2 ≤ f1 := by omega
        have hlt2 : n / 2 ≤ f2 := by omega
        rw [ih hlt1 hlt2 hpos]
      · rfl

theorem val2_zero : val2 0 = 0 := rfl

theorem val2_odd {n : Nat} (h : n % 2 = 1) : val2 n = 0 := by
  cases n with
  | zero => omega
  | succ n => simp [val2, val2Aux, h]

theorem val2_two_mul {n : Nat} (hn : 0 < n) : val2 (2 * n) = val2 n + 1 := by
  unfold val2
  cases hm : 2 * n with
  | zero => omega
  | succ f =>
    simp only [val2Aux]
    have heven : (f + 1) % 2 = 0 := by omega
    have hdiv : (f + 1) / 2 = n := by omega
    simp only [heven, ↓reduceIte, hdiv]
    rw [val2Aux_eq_of_ge (by omega) (Nat.le_refl n) hn]
    omega

theorem val2_pow_mul_odd : ∀ n : Nat, 0 < n → ∃ m : Nat, m % 2 = 1 ∧ n = 2 ^ val2 n * m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases heven : n % 2 = 0
    · have hk_pos : 0 < n / 2 := by omega
      have hk_lt : n / 2 < n := by omega
      rcases ih (n / 2) hk_lt hk_pos with ⟨m, hm_odd, hm_eq⟩
      have h2k : 2 * (n / 2) = n := by omega
      have hv : val2 n = val2 (n / 2) + 1 := by
        have h := val2_two_mul hk_pos
        rw [h2k] at h
        exact h
      refine ⟨m, hm_odd, ?_⟩
      rw [hv, Nat.pow_succ, Nat.mul_comm (2 ^ val2 (n / 2)) 2, Nat.mul_assoc, ← hm_eq, h2k]
    · have hodd : n % 2 = 1 := by omega
      refine ⟨n, hodd, ?_⟩
      rw [val2_odd hodd, Nat.pow_zero, Nat.one_mul]

theorem val2_of_pow_mul_odd {k m : Nat} (hm : m % 2 = 1) : val2 (2 ^ k * m) = k := by
  induction k with
  | zero => simp [val2_odd hm]
  | succ k ih =>
    have hm_pos : 0 < m := by omega
    have hpow_pos : 0 < 2 ^ k * m := Nat.mul_pos (Nat.pow_pos (by omega)) hm_pos
    have heq : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [heq, val2_two_mul hpow_pos, ih]

theorem val2_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) : val2 (a * b) = val2 a + val2 b := by
  rcases val2_pow_mul_odd a ha with ⟨ma, hma, ha_eq⟩
  rcases val2_pow_mul_odd b hb with ⟨mb, hmb, hb_eq⟩
  have hodd : (ma * mb) % 2 = 1 := by
    rw [Nat.mul_mod, hma, hmb]
  have hprod : a * b = 2 ^ (val2 a + val2 b) * (ma * mb) := by
    conv => lhs; rw [ha_eq, hb_eq]
    rw [Nat.pow_add]
    calc 2 ^ val2 a * ma * (2 ^ val2 b * mb)
        = 2 ^ val2 a * (ma * (2 ^ val2 b * mb)) := Nat.mul_assoc ..
      _ = 2 ^ val2 a * (2 ^ val2 b * (ma * mb)) := by
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm ma (2 ^ val2 b), Nat.mul_assoc]
      _ = (2 ^ val2 a * 2 ^ val2 b) * (ma * mb) := (Nat.mul_assoc ..).symm
  rw [hprod, val2_of_pow_mul_odd hodd]

theorem pow2_dvd_iff_le_val2 {n k : Nat} (hn : 0 < n) : 2 ^ k ∣ n ↔ k ≤ val2 n := by
  rcases val2_pow_mul_odd n hn with ⟨m, hm, hEq⟩
  constructor
  · intro ⟨q, hq⟩
    by_cases hle : k ≤ val2 n
    · exact hle
    · have hgt : val2 n < k := by omega
      have hdiff : k = val2 n + (k - val2 n) := by omega
      rw [hdiff, Nat.pow_add, Nat.mul_assoc] at hq
      have h1 : 2 ^ val2 n * m = 2 ^ val2 n * (2 ^ (k - val2 n) * q) := hEq.symm.trans hq
      have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (a := 2) (n := val2 n) (by omega)) h1
      have h2d : 2 ∣ 2 ^ (k - val2 n) := by
        cases hsub : k - val2 n with
        | zero => omega
        | succ d => exact ⟨2 ^ d, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      rcases h2d with ⟨t, ht⟩
      rw [ht, Nat.mul_assoc] at h2
      omega
  · intro hle
    have hdiff : k + (val2 n - k) = val2 n := by omega
    refine ⟨2 ^ (val2 n - k) * m, ?_⟩
    rw [← Nat.mul_assoc, ← Nat.pow_add, hdiff]
    exact hEq

theorem val2_int_add_ge_min {a b : Int} (hab : a + b ≠ 0) :
    min (if a = 0 then val2 (a + b).natAbs else val2 a.natAbs)
        (if b = 0 then val2 (a + b).natAbs else val2 b.natAbs) ≤ val2 (a + b).natAbs := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · simp only [ha, hb, ↓reduceIte]
      let k := min (val2 a.natAbs) (val2 b.natAbs)
      have ha_pos : 0 < a.natAbs := Int.natAbs_pos.2 ha
      have hb_pos : 0 < b.natAbs := Int.natAbs_pos.2 hb
      have hab_pos : 0 < (a + b).natAbs := Int.natAbs_pos.2 hab
      have hda : (2 ^ k : Int) ∣ a := by
        have hd : 2 ^ k ∣ a.natAbs := (pow2_dvd_iff_le_val2 ha_pos).2 (Nat.min_le_left ..)
        rcases hd with ⟨q, hq⟩
        have hqi : (a.natAbs : Int) = (2 ^ k : Int) * (q : Int) := by
          have := congrArg Int.ofNat hq
          simpa [Int.natCast_mul] using this
        cases Int.natAbs_eq a with
        | inl h => exact ⟨(q : Int), by rw [h, hqi]⟩
        | inr h => exact ⟨-(q : Int), by rw [Int.mul_neg, ← hqi, ← h]⟩
      have hdb : (2 ^ k : Int) ∣ b := by
        have hd : 2 ^ k ∣ b.natAbs := (pow2_dvd_iff_le_val2 hb_pos).2 (Nat.min_le_right ..)
        rcases hd with ⟨q, hq⟩
        have hqi : (b.natAbs : Int) = (2 ^ k : Int) * (q : Int) := by
          have := congrArg Int.ofNat hq
          simpa [Int.natCast_mul] using this
        cases Int.natAbs_eq b with
        | inl h => exact ⟨(q : Int), by rw [h, hqi]⟩
        | inr h => exact ⟨-(q : Int), by rw [Int.mul_neg, ← hqi, ← h]⟩
      rcases hda with ⟨qa, hqa⟩
      rcases hdb with ⟨qb, hqb⟩
      have hdab : 2 ^ k ∣ (a + b).natAbs := by
        have hs : a + b = (2 ^ k : Int) * (qa + qb) := by rw [Int.mul_add, ← hqa, ← hqb]
        refine ⟨(qa + qb).natAbs, ?_⟩
        have hna := congrArg Int.natAbs hs
        rw [Int.natAbs_mul] at hna
        have h2p : ((2 ^ k : Int)).natAbs = 2 ^ k := by
          have : (2 ^ k : Int) = ((2 ^ k : Nat) : Int) := by simp
          rw [this, Int.natAbs_natCast]
        rw [h2p] at hna
        exact hna
      exact (pow2_dvd_iff_le_val2 hab_pos).1 hdab

def pow2Q (v : Int) : Q :=
  if 0 ≤ v then Q.mk 1 ((2 ^ v.toNat : Nat) : Int) (by
    have hp : 0 < 2 ^ v.toNat := Nat.pow_pos (by omega)
    omega)
  else Q.mk ((2 ^ (-v).toNat : Nat) : Int) 1 (by omega)

theorem pow2Q_nonneg (v : Int) : Q.le (Q.ofInt 0) (pow2Q v) := by
  unfold pow2Q
  split
  · change (0 : Int) * ((2 ^ v.toNat : Nat) : Int) ≤ 1 * 1; omega
  · change (0 : Int) * 1 ≤ ((2 ^ (-v).toNat : Nat) : Int) * 1
    have hp : 0 ≤ ((2 ^ (-v).toNat : Nat) : Int) := Int.natCast_nonneg _
    omega

theorem pow2Q_zero : pow2Q 0 = Q.ofInt 1 := by
  apply Q.sound
  dsimp [pow2Q, Q.ofInt, Q.mk]

theorem pow2Q_add (u v : Int) : Q.mul (pow2Q u) (pow2Q v) = pow2Q (u + v) := by
  unfold pow2Q
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;> by_cases huv : 0 ≤ u + v
  · simp only [hu, hv, huv, ↓reduceIte, Q.mk]
    apply Q.sound
    dsimp only
    have heq : (u + v).toNat = u.toNat + v.toNat := by omega
    rw [heq, Nat.pow_add]
    simp [Int.natCast_mul]
  · omega
  · simp only [hu, hv, huv, ↓reduceIte, Q.mk]
    apply Q.sound
    dsimp only
    have heq : u.toNat = (u + v).toNat + (-v).toNat := by omega
    rw [heq, Nat.pow_add]
    simp [Int.natCast_mul, Int.mul_comm]
  · simp only [hu, hv, huv, ↓reduceIte, Q.mk]
    apply Q.sound
    dsimp only
    have heq : (-v).toNat = (-(u + v)).toNat + u.toNat := by omega
    rw [heq, Nat.pow_add]
    simp [Int.natCast_mul, Int.mul_comm]
  · simp only [hu, hv, huv, ↓reduceIte, Q.mk]
    apply Q.sound
    dsimp only
    have heq : v.toNat = (u + v).toNat + (-u).toNat := by omega
    rw [heq, Nat.pow_add]
    simp [Int.natCast_mul, Int.mul_comm]
  · simp only [hu, hv, huv, ↓reduceIte, Q.mk]
    apply Q.sound
    dsimp only
    have heq : (-u).toNat = (-(u + v)).toNat + v.toNat := by omega
    rw [heq, Nat.pow_add]
    simp [Int.natCast_mul, Int.mul_comm]
  · omega
  · simp only [hu, hv, huv, ↓reduceIte, Q.mk]
    apply Q.sound
    dsimp only
    have heq : (-(u + v)).toNat = (-u).toNat + (-v).toNat := by omega
    rw [heq, Nat.pow_add]
    simp [Int.natCast_mul]

theorem pow2Q_antitone {u v : Int} (h : u ≤ v) : Q.le (pow2Q v) (pow2Q u) := by
  unfold pow2Q
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
  · simp only [hu, hv, ↓reduceIte, Q.mk]
    change (1 : Int) * ((2 ^ u.toNat : Nat) : Int) ≤ 1 * ((2 ^ v.toNat : Nat) : Int)
    have hle : u.toNat ≤ v.toNat := by omega
    have hp : 2 ^ u.toNat ≤ 2 ^ v.toNat := Nat.pow_le_pow_right (by omega) hle
    have hpi : ((2 ^ u.toNat : Nat) : Int) ≤ ((2 ^ v.toNat : Nat) : Int) := Int.ofNat_le.2 hp
    omega
  · omega
  · simp only [hu, hv, ↓reduceIte, Q.mk]
    change (1 : Int) * 1 ≤ ((2 ^ (-u).toNat : Nat) : Int) * ((2 ^ v.toNat : Nat) : Int)
    have h1 : 1 ≤ 2 ^ (-u).toNat := Nat.pow_pos (by omega)
    have h2 : 1 ≤ 2 ^ v.toNat := Nat.pow_pos (by omega)
    have hm : 1 ≤ 2 ^ (-u).toNat * 2 ^ v.toNat := Nat.mul_pos h1 h2
    have hcast : ((2 ^ (-u).toNat : Nat) : Int) * ((2 ^ v.toNat : Nat) : Int) =
        ((2 ^ (-u).toNat * 2 ^ v.toNat : Nat) : Int) := (Int.natCast_mul ..).symm
    rw [hcast]
    omega
  · simp only [hu, hv, ↓reduceIte, Q.mk]
    change ((2 ^ (-v).toNat : Nat) : Int) * 1 ≤ ((2 ^ (-u).toNat : Nat) : Int) * 1
    have hle : (-v).toNat ≤ (-u).toNat := by omega
    have hp : 2 ^ (-v).toNat ≤ 2 ^ (-u).toNat := Nat.pow_le_pow_right (by omega) hle
    have hpi : ((2 ^ (-v).toNat : Nat) : Int) ≤ ((2 ^ (-u).toNat : Nat) : Int) := Int.ofNat_le.2 hp
    omega

def padic2EvalQ : Q → Q :=
  Quotient.lift
    (fun a => if a.num = 0 then Q.ofInt 0
      else pow2Q ((val2 a.num.natAbs : Int) - (val2 a.den.natAbs : Int)))
    (fun a b h => by
      have had : 0 < a.den.natAbs := by have := a.den_pos; omega
      have hbd : 0 < b.den.natAbs := by have := b.den_pos; omega
      by_cases ha : a.num = 0
      · have hb : b.num = 0 := by
          have : b.num * a.den = 0 := by rw [← h, ha, Int.zero_mul]
          have hd : a.den ≠ 0 := by have := a.den_pos; omega
          cases Int.mul_eq_zero.1 this with
          | inl h0 => exact h0
          | inr h0 => exact False.elim (hd h0)
        simp [ha, hb]
      · have hb : b.num ≠ 0 := by
          intro hb0
          have : a.num * b.den = 0 := by rw [h, hb0, Int.zero_mul]
          have hd : b.den ≠ 0 := by have := b.den_pos; omega
          cases Int.mul_eq_zero.1 this with
          | inl h0 => exact ha h0
          | inr h0 => exact hd h0
        simp only [ha, hb, ↓reduceIte]
        have hna := congrArg Int.natAbs h
        rw [Int.natAbs_mul, Int.natAbs_mul] at hna
        have hvl := val2_mul (Int.natAbs_pos.2 ha) hbd
        have hvr := val2_mul (Int.natAbs_pos.2 hb) had
        rw [hna] at hvl
        have hdiff : (val2 a.num.natAbs : Int) - (val2 a.den.natAbs : Int) =
                     (val2 b.num.natAbs : Int) - (val2 b.den.natAbs : Int) := by omega
        rw [hdiff])

theorem padic2EvalQ_mk (a : QRaw) :
    padic2EvalQ (Quotient.mk qSetoid a) =
      if a.num = 0 then Q.ofInt 0
      else pow2Q ((val2 a.num.natAbs : Int) - (val2 a.den.natAbs : Int)) := rfl

theorem padic2EvalQ_nonneg (x : Q) : Q.le (Q.ofInt 0) (padic2EvalQ x) := by
  induction x using Quotient.ind with
  | _ a =>
    rw [padic2EvalQ_mk]
    split
    · exact Int.le_refl _
    · exact pow2Q_nonneg _

private theorem padic2EvalQ_add_le_smax (x y : Q) :
    Q.le (padic2EvalQ (Q.add x y))
      ((ArchTarget.rigiditySemiring Q.orderedDomain).smax
        ⟨padic2EvalQ x, padic2EvalQ_nonneg x⟩
        ⟨padic2EvalQ y, padic2EvalQ_nonneg y⟩).1 := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      change Q.le (padic2EvalQ (Quotient.mk qSetoid ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩)) _
      rw [padic2EvalQ_mk]
      dsimp only
      by_cases hab : a.num * b.den + b.num * a.den = 0
      · simp only [hab, ↓reduceIte]
        exact (ArchTarget.rigiditySemiring Q.orderedDomain).zero_le _
      · simp only [hab, ↓reduceIte]
        have hmin := val2_int_add_ge_min hab
        have had : 0 < a.den.natAbs := by have := a.den_pos; omega
        have hbd : 0 < b.den.natAbs := by have := b.den_pos; omega
        have hden : val2 (a.den * b.den).natAbs = val2 a.den.natAbs + val2 b.den.natAbs := by
          rw [Int.natAbs_mul]; exact val2_mul had hbd
        by_cases ha : a.num = 0
        · have hb : b.num ≠ 0 := fun e => hab (by rw [ha, e]; omega)
          have heq : a.num * b.den + b.num * a.den = b.num * a.den := by rw [ha]; omega
          rw [heq, Int.natAbs_mul, val2_mul (Int.natAbs_pos.2 hb) had, hden]
          have hsub : ((val2 b.num.natAbs + val2 a.den.natAbs : Nat) : Int) -
                      ((val2 a.den.natAbs + val2 b.den.natAbs : Nat) : Int) =
                      (val2 b.num.natAbs : Int) - (val2 b.den.natAbs : Int) := by omega
          rw [hsub]
          have eqb : pow2Q ((val2 b.num.natAbs : Int) - (val2 b.den.natAbs : Int)) =
                     padic2EvalQ (Quotient.mk qSetoid b) := by
            rw [padic2EvalQ_mk]; simp only [hb, ↓reduceIte]
          rw [eqb]
          exact (ArchTarget.rigiditySemiring Q.orderedDomain).le_smax_right
            ⟨padic2EvalQ (Quotient.mk qSetoid a), padic2EvalQ_nonneg _⟩
            ⟨padic2EvalQ (Quotient.mk qSetoid b), padic2EvalQ_nonneg _⟩
        · by_cases hb : b.num = 0
          · have heq : a.num * b.den + b.num * a.den = a.num * b.den := by rw [hb]; omega
            rw [heq, Int.natAbs_mul, val2_mul (Int.natAbs_pos.2 ha) hbd, hden]
            have hsub : ((val2 a.num.natAbs + val2 b.den.natAbs : Nat) : Int) -
                        ((val2 a.den.natAbs + val2 b.den.natAbs : Nat) : Int) =
                        (val2 a.num.natAbs : Int) - (val2 a.den.natAbs : Int) := by omega
            rw [hsub]
            have eqa : pow2Q ((val2 a.num.natAbs : Int) - (val2 a.den.natAbs : Int)) =
                       padic2EvalQ (Quotient.mk qSetoid a) := by
              rw [padic2EvalQ_mk]; simp only [ha, ↓reduceIte]
            rw [eqa]
            exact (ArchTarget.rigiditySemiring Q.orderedDomain).le_smax_left
              ⟨padic2EvalQ (Quotient.mk qSetoid a), padic2EvalQ_nonneg _⟩
              ⟨padic2EvalQ (Quotient.mk qSetoid b), padic2EvalQ_nonneg _⟩
          · have ha1 : a.num * b.den ≠ 0 := Int.mul_ne_zero ha (by have := b.den_pos; omega)
            have hb1 : b.num * a.den ≠ 0 := Int.mul_ne_zero hb (by have := a.den_pos; omega)
            simp only [ha1, hb1, ↓reduceIte] at hmin
            rw [Int.natAbs_mul, val2_mul (Int.natAbs_pos.2 ha) hbd,
                Int.natAbs_mul, val2_mul (Int.natAbs_pos.2 hb) had] at hmin
            rw [hden]
            cases Nat.le_total (val2 a.num.natAbs + val2 b.den.natAbs) (val2 b.num.natAbs + val2 a.den.natAbs) with
            | inl hle =>
              have hge : (val2 a.num.natAbs : Int) - (val2 a.den.natAbs : Int) ≤
                  (val2 (a.num * b.den + b.num * a.den).natAbs : Int) -
                  ((val2 a.den.natAbs + val2 b.den.natAbs : Nat) : Int) := by omega
              have hp := pow2Q_antitone hge
              have eqa : pow2Q ((val2 a.num.natAbs : Int) - (val2 a.den.natAbs : Int)) =
                         padic2EvalQ (Quotient.mk qSetoid a) := by
                rw [padic2EvalQ_mk]; simp only [ha, ↓reduceIte]
              rw [eqa] at hp
              exact Q.orderedDomain.le_trans hp
                ((ArchTarget.rigiditySemiring Q.orderedDomain).le_smax_left
                  ⟨padic2EvalQ (Quotient.mk qSetoid a), padic2EvalQ_nonneg _⟩
                  ⟨padic2EvalQ (Quotient.mk qSetoid b), padic2EvalQ_nonneg _⟩)
            | inr hge_ab =>
              have hge : (val2 b.num.natAbs : Int) - (val2 b.den.natAbs : Int) ≤
                  (val2 (a.num * b.den + b.num * a.den).natAbs : Int) -
                  ((val2 a.den.natAbs + val2 b.den.natAbs : Nat) : Int) := by omega
              have hp := pow2Q_antitone hge
              have eqb : pow2Q ((val2 b.num.natAbs : Int) - (val2 b.den.natAbs : Int)) =
                         padic2EvalQ (Quotient.mk qSetoid b) := by
                rw [padic2EvalQ_mk]; simp only [hb, ↓reduceIte]
              rw [eqb] at hp
              exact Q.orderedDomain.le_trans hp
                ((ArchTarget.rigiditySemiring Q.orderedDomain).le_smax_right
                  ⟨padic2EvalQ (Quotient.mk qSetoid a), padic2EvalQ_nonneg _⟩
                  ⟨padic2EvalQ (Quotient.mk qSetoid b), padic2EvalQ_nonneg _⟩)

def padic2GaugeQ : RingGauge Q.orderedDomain.toCommRing (ArchTarget.rigiditySemiring Q.orderedDomain) where
  eval := fun x => ⟨padic2EvalQ x, padic2EvalQ_nonneg x⟩
  map_zero := Subtype.ext (by
    change padic2EvalQ (Quotient.mk qSetoid ⟨0, 1, by omega⟩) = Q.ofInt 0
    rw [padic2EvalQ_mk]; rfl)
  map_one := Subtype.ext (by
    change padic2EvalQ (Quotient.mk qSetoid ⟨1, 1, by omega⟩) = Q.ofInt 1
    rw [padic2EvalQ_mk]
    have h1 : (1 : Int) ≠ 0 := by omega
    simp only [h1, ↓reduceIte]
    have hv : val2 (1 : Int).natAbs = 0 := by decide
    rw [hv, Int.sub_self, pow2Q_zero])
  map_neg := fun x => Subtype.ext (by
    change padic2EvalQ (Q.neg x) = padic2EvalQ x
    induction x using Quotient.ind with
    | _ a =>
      change padic2EvalQ (Quotient.mk qSetoid ⟨-a.num, a.den, a.den_pos⟩) = padic2EvalQ (Quotient.mk qSetoid a)
      rw [padic2EvalQ_mk, padic2EvalQ_mk]
      dsimp only
      by_cases ha : a.num = 0
      · rw [ha]; rfl
      · have hna : -a.num ≠ 0 := by omega
        simp only [ha, hna, ↓reduceIte, Int.natAbs_neg])
  map_mul := fun x y => Subtype.ext (by
    change padic2EvalQ (Q.mul x y) = Q.mul (padic2EvalQ x) (padic2EvalQ y)
    induction x using Quotient.ind with
    | _ a =>
      induction y using Quotient.ind with
      | _ b =>
        change padic2EvalQ (Quotient.mk qSetoid ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩) =
               Q.mul (padic2EvalQ (Quotient.mk qSetoid a)) (padic2EvalQ (Quotient.mk qSetoid b))
        rw [padic2EvalQ_mk, padic2EvalQ_mk, padic2EvalQ_mk]
        dsimp only
        by_cases ha : a.num = 0
        · rw [ha, Int.zero_mul]; simp only [↓reduceIte]
          exact (Q.orderedDomain.toCommRing.zero_mul _).symm
        · by_cases hb : b.num = 0
          · rw [hb, Int.mul_zero]; simp only [↓reduceIte]
            exact (Q.orderedDomain.toCommRing.mul_zero _).symm
          · have hab : a.num * b.num ≠ 0 := Int.mul_ne_zero ha hb
            simp only [ha, hb, hab, ↓reduceIte]
            rw [Int.natAbs_mul, Int.natAbs_mul,
                val2_mul (Int.natAbs_pos.2 ha) (Int.natAbs_pos.2 hb),
                val2_mul (by have := a.den_pos; omega) (by have := b.den_pos; omega),
                pow2Q_add]
            congr 1
            omega)
  map_add_le := fun x y => by
    have hst := padic2EvalQ_add_le_smax x y
    let S := ArchTarget.rigiditySemiring Q.orderedDomain
    let px : ArchTarget Q.orderedDomain := ⟨padic2EvalQ x, padic2EvalQ_nonneg x⟩
    let py : ArchTarget Q.orderedDomain := ⟨padic2EvalQ y, padic2EvalQ_nonneg y⟩
    have hmax_le_add : S.le (S.smax px py) (S.add px py) :=
      (S.smax_le_iff px py (S.add px py)).2 ⟨S.le_add_right px py, S.le_add_left px py⟩
    exact Q.orderedDomain.le_trans hst hmax_le_add

theorem padic2GaugeQ_strong_triangle : padic2GaugeQ.StrongTriangle := fun x y =>
  padic2EvalQ_add_le_smax x y

theorem padic2GaugeQ_nonArchimedean : padic2GaugeQ.NonArchimedean := by
  intro n
  induction n with
  | zero =>
    rw [CommRing.natCast_zero, padic2GaugeQ.map_zero]
    exact (ArchTarget.rigiditySemiring Q.orderedDomain).zero_lt_one.1
  | succ n ih =>
    have hst := padic2GaugeQ_strong_triangle (Q.orderedDomain.toCommRing.natCast n) Q.orderedDomain.one
    rw [padic2GaugeQ.map_one] at hst
    exact (ArchTarget.rigiditySemiring Q.orderedDomain).le_trans hst
      (((ArchTarget.rigiditySemiring Q.orderedDomain).smax_le_iff _ _ _).2
        ⟨ih, (ArchTarget.rigiditySemiring Q.orderedDomain).le_refl _⟩)

theorem same_target_gauge_orthogonality :
    (absGauge Q.orderedDomain).Archimedean ∧
    padic2GaugeQ.NonArchimedean ∧
    padic2GaugeQ.StrongTriangle :=
  ⟨absGauge_is_archimedean Q.orderedDomain,
   padic2GaugeQ_nonArchimedean,
   padic2GaugeQ_strong_triangle⟩

end UnivCurvRigidity
