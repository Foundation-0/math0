/-
  Formal Power Series `FPS R` over an arbitrary commutative ℚ-algebra `CommQAlg R`,
  plus Dual Numbers `Dual R = R[ε]/(ε²)` for exact algebraic differentiation ∂_r.

  Pure Lean 4 `Init` only — ZERO Mathlib, ZERO `Classical.choice`, ZERO `Quot.sound`,
  ZERO `funext`, ZERO `omega`, ZERO `grind`.
-/

import AllRFussCatalan.RatQ

namespace AllRFussCatalan

/-! ### Nat helpers (zero `omega`, zero `Quot.sound`) -/

private theorem nat_sub_eq_of_add {a b c : Nat} (h : a + b = c) : c - a = b := by
  rw [← h, Nat.add_sub_cancel_left]

private theorem nat_add_sub_cancel_right_lt {a b : Nat} (h : a ≤ b) : a + (b - a) = b :=
  Nat.add_sub_of_le h

private theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : a + c < b + c) : a < b :=
  Nat.lt_of_add_lt_add_right h

private theorem nat_le_of_lt_succ_sub {i n : Nat} (h : i < n + 1) : i ≤ n :=
  Nat.le_of_lt_succ h

private theorem nat_sub_succ_eq {n i : Nat} (h : i < n) : n - i = (n - (i + 1)) + 1 := by
  have h1 : i + 1 ≤ n := h
  have h2 : (i + 1) + (n - (i + 1)) = n := Nat.add_sub_of_le h1
  have h3 : i + ((n - (i + 1)) + 1) = n := by
    calc
      i + ((n - (i + 1)) + 1) = i + (1 + (n - (i + 1))) := by rw [Nat.add_comm (n - (i + 1)) 1]
      _ = (i + 1) + (n - (i + 1)) := (Nat.add_assoc i 1 _).symm
      _ = n := h2
  exact nat_sub_eq_of_add h3

private theorem nat_succ_sub_eq {n i : Nat} (h : i ≤ n) : (n + 1) - i = (n - i) + 1 := by
  have h1 : i + (n - i) = n := Nat.add_sub_of_le h
  have h2 : i + ((n - i) + 1) = n + 1 := by
    rw [← Nat.add_assoc, h1]
  exact nat_sub_eq_of_add h2

/-! ### Formal Power Series `FPS R` -/

/-- Formal power series `∑_{n ≥ 0} f n · u^n` with coefficients in `R`. -/
abbrev FPS (R : Type) := Nat → R

namespace FPS

variable {R : Type} [CommQAlg R]

/-- Pointwise equivalence of formal power series (avoids `funext` / `Quot.sound`). -/
def Eqv (f g : FPS R) : Prop := ∀ n : Nat, f n = g n

omit [CommQAlg R] in
theorem Eqv.refl (f : FPS R) : Eqv f f := fun _ => rfl
omit [CommQAlg R] in
theorem Eqv.symm {f g : FPS R} (h : Eqv f g) : Eqv g f := fun n => (h n).symm
omit [CommQAlg R] in
theorem Eqv.trans {f g h : FPS R} (h1 : Eqv f g) (h2 : Eqv g h) : Eqv f h :=
  fun n => (h1 n).trans (h2 n)

/-! #### Basic Operations -/

def zero : FPS R := fun _ => CommQAlg.zero

def const (c : R) : FPS R := fun n =>
  match n with
  | 0 => c
  | _ + 1 => CommQAlg.zero

def one : FPS R := const CommQAlg.one

def X : FPS R := fun n =>
  match n with
  | 1 => CommQAlg.one
  | _ => CommQAlg.zero

def add (f g : FPS R) : FPS R := fun n => CommQAlg.add (f n) (g n)
def neg (f : FPS R) : FPS R := fun n => CommQAlg.neg (f n)
def sub (f g : FPS R) : FPS R := add f (neg g)
def smulQ (q : RatQ) (f : FPS R) : FPS R := fun n => CommQAlg.smulQ q (f n)
def smulR (c : R) (f : FPS R) : FPS R := fun n => CommQAlg.mul c (f n)

/-- Cauchy product `(f * g)_n = ∑_{i=0}^{n} f_i g_{n-i}`. -/
def mul (f g : FPS R) : FPS R := fun n =>
  CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (g (n - i)))

/-- Multiplication by `u`: `(shift f)_0 = 0`, `(shift f)_{n+1} = f_n`. -/
def shift (f : FPS R) : FPS R := fun n =>
  match n with
  | 0 => CommQAlg.zero
  | k + 1 => f k

/-- Natural-number power `f^m` in `FPS R`. -/
def pow (f : FPS R) : Nat → FPS R
  | 0 => one
  | m + 1 => mul f (pow f m)

/-- Formal derivative `f'(u) = ∑_{n ≥ 0} (n + 1) f_{n+1} u^n`. -/
def deriv (f : FPS R) : FPS R := fun n =>
  CommQAlg.smulQ (RatQ.ofNat (n + 1)) (f (n + 1))

/-- Euler logarithmic-u derivative `u · f'(u) = ∑_{n ≥ 0} n f_n u^n`. -/
def euler (f : FPS R) : FPS R := fun n =>
  CommQAlg.smulQ (RatQ.ofNat n) (f n)

/-! #### Congruence Lemmas -/

theorem add_congr {f₁ f₂ g₁ g₂ : FPS R} (hf : Eqv f₁ f₂) (hg : Eqv g₁ g₂) :
    Eqv (add f₁ g₁) (add f₂ g₂) := fun n => by
  change CommQAlg.add (f₁ n) (g₁ n) = CommQAlg.add (f₂ n) (g₂ n)
  rw [hf n, hg n]

theorem neg_congr {f₁ f₂ : FPS R} (hf : Eqv f₁ f₂) : Eqv (neg f₁) (neg f₂) := fun n => by
  change CommQAlg.neg (f₁ n) = CommQAlg.neg (f₂ n)
  rw [hf n]

theorem sub_congr {f₁ f₂ g₁ g₂ : FPS R} (hf : Eqv f₁ f₂) (hg : Eqv g₁ g₂) :
    Eqv (sub f₁ g₁) (sub f₂ g₂) := add_congr hf (neg_congr hg)

theorem smulQ_congr (q : RatQ) {f₁ f₂ : FPS R} (hf : Eqv f₁ f₂) :
    Eqv (smulQ q f₁) (smulQ q f₂) := fun n => by
  change CommQAlg.smulQ q (f₁ n) = CommQAlg.smulQ q (f₂ n)
  rw [hf n]

theorem smulR_congr (c : R) {f₁ f₂ : FPS R} (hf : Eqv f₁ f₂) :
    Eqv (smulR c f₁) (smulR c f₂) := fun n => by
  change CommQAlg.mul c (f₁ n) = CommQAlg.mul c (f₂ n)
  rw [hf n]

theorem mul_congr {f₁ f₂ g₁ g₂ : FPS R} (hf : Eqv f₁ f₂) (hg : Eqv g₁ g₂) :
    Eqv (mul f₁ g₁) (mul f₂ g₂) := fun n => by
  apply CommQAlg.finSum_congr
  intro i _
  rw [hf i, hg (n - i)]

theorem pow_congr {f₁ f₂ : FPS R} (hf : Eqv f₁ f₂) (m : Nat) :
    Eqv (pow f₁ m) (pow f₂ m) := by
  induction m with
  | zero => exact Eqv.refl one
  | succ m ih => exact mul_congr hf ih

theorem deriv_congr {f₁ f₂ : FPS R} (hf : Eqv f₁ f₂) :
    Eqv (deriv f₁) (deriv f₂) := fun n => by
  change CommQAlg.smulQ (RatQ.ofNat (n + 1)) (f₁ (n + 1)) =
      CommQAlg.smulQ (RatQ.ofNat (n + 1)) (f₂ (n + 1))
  rw [hf (n + 1)]

theorem euler_congr {f₁ f₂ : FPS R} (hf : Eqv f₁ f₂) :
    Eqv (euler f₁) (euler f₂) := fun n => by
  change CommQAlg.smulQ (RatQ.ofNat n) (f₁ n) = CommQAlg.smulQ (RatQ.ofNat n) (f₂ n)
  rw [hf n]

theorem shift_congr {f₁ f₂ : FPS R} (hf : Eqv f₁ f₂) :
    Eqv (shift f₁) (shift f₂) := fun n => by
  cases n with
  | zero => rfl
  | succ k => exact hf k

/-! #### Ring Laws up to `Eqv` -/

theorem add_comm (f g : FPS R) : Eqv (add f g) (add g f) := fun _ => CommQAlg.add_comm _ _
theorem add_assoc (f g h : FPS R) : Eqv (add (add f g) h) (add f (add g h)) := fun _ => CommQAlg.add_assoc _ _ _
theorem zero_add (f : FPS R) : Eqv (add zero f) f := fun _ => CommQAlg.zero_add _
theorem add_zero (f : FPS R) : Eqv (add f zero) f := fun _ => CommQAlg.add_zero _
theorem add_neg (f : FPS R) : Eqv (add f (neg f)) zero := fun _ => CommQAlg.add_neg _
theorem neg_add (f : FPS R) : Eqv (add (neg f) f) zero := fun _ => CommQAlg.neg_add _

theorem sub_self (f : FPS R) : Eqv (sub f f) zero := add_neg f

theorem eqv_of_sub_eqv_zero {f g : FPS R} (h : Eqv (sub f g) zero) : Eqv f g := fun n => by
  have hn : CommQAlg.add (f n) (CommQAlg.neg (g n)) = CommQAlg.zero := h n
  calc
    f n = CommQAlg.add (f n) CommQAlg.zero := (CommQAlg.add_zero _).symm
    _ = CommQAlg.add (f n) (CommQAlg.add (CommQAlg.neg (g n)) (g n)) := by rw [CommQAlg.neg_add]
    _ = CommQAlg.add (CommQAlg.add (f n) (CommQAlg.neg (g n))) (g n) := (CommQAlg.add_assoc _ _ _).symm
    _ = CommQAlg.add CommQAlg.zero (g n) := by rw [hn]
    _ = g n := CommQAlg.zero_add _

/-- Reversal of a finite sum `∑_{i=0}^{n} h(i) = ∑_{i=0}^{n} h(n - i)`. -/
theorem finSum_rev (n : Nat) (h : Nat → R) :
    CommQAlg.finSum (n + 1) h = CommQAlg.finSum (n + 1) (fun i => h (n - i)) := by
  induction n generalizing h with
  | zero =>
    rw [CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]
    rw [CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]
  | succ k ih =>
    have hL : CommQAlg.finSum (k + 2) h =
        CommQAlg.add (h 0) (CommQAlg.finSum (k + 1) (fun i => h (i + 1))) := by
      have hsp := CommQAlg.finSum_split (R := R) 1 (k + 1) h
      have h1 : 1 + (k + 1) = k + 2 := by rw [Nat.add_comm]
      rw [h1] at hsp
      rw [hsp, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]
      apply congrArg (CommQAlg.add (h 0))
      apply CommQAlg.finSum_congr
      intro j _
      rw [Nat.add_comm]
    have hR : CommQAlg.finSum (k + 2) (fun i => h ((k + 1) - i)) =
        CommQAlg.add (CommQAlg.finSum (k + 1) (fun i => h ((k + 1) - i))) (h 0) := by
      rw [CommQAlg.finSum_succ, Nat.sub_self]
    rw [hL, hR, CommQAlg.add_comm (h 0)]
    apply congrArg (fun x => CommQAlg.add x (h 0))
    rw [ih (fun i => h (i + 1))]
    apply CommQAlg.finSum_congr
    intro i hi
    have hle : i ≤ k := Nat.le_of_lt_succ hi
    rw [nat_succ_sub_eq hle]

theorem mul_comm (f g : FPS R) : Eqv (mul f g) (mul g f) := fun n => by
  change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (g (n - i))) =
      CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (g i) (f (n - i)))
  rw [finSum_rev n (fun i => CommQAlg.mul (f i) (g (n - i)))]
  apply CommQAlg.finSum_congr
  intro i hi
  have hle : i ≤ n := Nat.le_of_lt_succ hi
  have hsub : n - (n - i) = i := Nat.sub_sub_self hle
  rw [hsub, CommQAlg.mul_comm]

theorem mul_zero_at (f g : FPS R) : mul f g 0 = CommQAlg.mul (f 0) (g 0) := by
  change CommQAlg.finSum 1 (fun i => CommQAlg.mul (f i) (g (0 - i))) = CommQAlg.mul (f 0) (g 0)
  rw [CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]

theorem one_mul (f : FPS R) : Eqv (mul one f) f := fun n => by
  change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (one i) (f (n - i))) = f n
  rw [CommQAlg.finSum_single (Nat.zero_lt_succ n)]
  · rw [Nat.sub_zero]; exact CommQAlg.one_mul (f n)
  · intro i _ hne
    cases i with
    | zero => exact False.elim (hne rfl)
    | succ k => exact CommQAlg.zero_mul _

theorem mul_one (f : FPS R) : Eqv (mul f one) f :=
  (mul_comm f one).trans (one_mul f)

theorem zero_mul (f : FPS R) : Eqv (mul zero f) zero := fun n => by
  change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul CommQAlg.zero (f (n - i))) = CommQAlg.zero
  rw [CommQAlg.finSum_congr (fun _ _ => CommQAlg.zero_mul _)]
  exact CommQAlg.finSum_zero_fn (n + 1)

theorem mul_zero (f : FPS R) : Eqv (mul f zero) zero :=
  (mul_comm f zero).trans (zero_mul f)

theorem const_mul (c : R) (f : FPS R) : Eqv (mul (const c) f) (smulR c f) := fun n => by
  change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (const c i) (f (n - i))) = CommQAlg.mul c (f n)
  rw [CommQAlg.finSum_single (Nat.zero_lt_succ n)]
  · rw [Nat.sub_zero]; rfl
  · intro i _ hne
    cases i with
    | zero => exact False.elim (hne rfl)
    | succ k => exact CommQAlg.zero_mul _

theorem left_distrib (f g h : FPS R) : Eqv (mul f (add g h)) (add (mul f g) (mul f h)) := fun n => by
  change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (CommQAlg.add (g (n - i)) (h (n - i)))) =
      CommQAlg.add (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (g (n - i))))
                   (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (h (n - i))))
  rw [← CommQAlg.finSum_add]
  apply CommQAlg.finSum_congr
  intro i _
  exact CommQAlg.left_distrib _ _ _

theorem right_distrib (f g h : FPS R) : Eqv (mul (add f g) h) (add (mul f h) (mul g h)) :=
  (mul_comm _ _).trans ((left_distrib h f g).trans (add_congr (mul_comm h f) (mul_comm h g)))

theorem smulQ_mul_left (q : RatQ) (f g : FPS R) : Eqv (mul (smulQ q f) g) (smulQ q (mul f g)) := fun n => by
  change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (CommQAlg.smulQ q (f i)) (g (n - i))) =
      CommQAlg.smulQ q (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (g (n - i))))
  rw [← CommQAlg.finSum_smulQ]
  apply CommQAlg.finSum_congr
  intro i _
  exact CommQAlg.smulQ_mul_left _ _ _

theorem smulQ_mul_right (q : RatQ) (f g : FPS R) : Eqv (mul f (smulQ q g)) (smulQ q (mul f g)) :=
  (mul_comm f _).trans ((smulQ_mul_left q g f).trans (smulQ_congr q (mul_comm g f)))

theorem smulR_mul_left (c : R) (f g : FPS R) : Eqv (mul (smulR c f) g) (smulR c (mul f g)) := fun n => by
  change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (CommQAlg.mul c (f i)) (g (n - i))) =
      CommQAlg.mul c (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (g (n - i))))
  rw [CommQAlg.mul_finSum]
  apply CommQAlg.finSum_congr
  intro i _
  exact CommQAlg.mul_assoc _ _ _

theorem neg_mul (f g : FPS R) : Eqv (mul (neg f) g) (neg (mul f g)) := fun n => by
  change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (CommQAlg.neg (f i)) (g (n - i))) =
      CommQAlg.neg (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (g (n - i))))
  rw [CommQAlg.neg_eq_smulQ, ← CommQAlg.finSum_smulQ]
  apply CommQAlg.finSum_congr
  intro i _
  rw [CommQAlg.neg_mul, CommQAlg.neg_eq_smulQ]

theorem mul_neg (f g : FPS R) : Eqv (mul f (neg g)) (neg (mul f g)) :=
  (mul_comm f _).trans ((neg_mul g f).trans (neg_congr (mul_comm g f)))

/-- Helper: double triangle sum reindexing `∑_{s=0}^{n} ∑_{i=0}^{s} F(i, s-i, n-s) = ∑_{i=0}^{n} ∑_{j=0}^{n-i} F(i, j, n-i-j)`. -/
private theorem finSum_tri_swap (n : Nat) (F : Nat → Nat → Nat → R) :
    CommQAlg.finSum (n + 1) (fun s => CommQAlg.finSum (s + 1) (fun i => F i (s - i) (n - s))) =
    CommQAlg.finSum (n + 1) (fun i => CommQAlg.finSum ((n - i) + 1) (fun j => F i j ((n - i) - j))) := by
  -- Both sides equal `∑_{i=0}^{n} ∑_{s=0}^{n} (if i ≤ s then F i (s-i) (n-s) else 0)`
  have hL : CommQAlg.finSum (n + 1) (fun s => CommQAlg.finSum (s + 1) (fun i => F i (s - i) (n - s))) =
      CommQAlg.finSum (n + 1) (fun s => CommQAlg.finSum (n + 1) (fun i =>
        if i ≤ s then F i (s - i) (n - s) else CommQAlg.zero)) := by
    apply CommQAlg.finSum_congr
    intro s hs
    have hslen : s ≤ n := Nat.le_of_lt_succ hs
    have hsplit : n + 1 = (s + 1) + (n - s) := by
      rw [Nat.add_comm s 1, Nat.add_assoc, Nat.add_sub_of_le hslen, Nat.add_comm]
    rw [hsplit, CommQAlg.finSum_split (s + 1) (n - s)]
    have h1 : CommQAlg.finSum (s + 1) (fun i => if i ≤ s then F i (s - i) (n - s) else CommQAlg.zero) =
        CommQAlg.finSum (s + 1) (fun i => F i (s - i) (n - s)) := by
      apply CommQAlg.finSum_congr
      intro i hi
      split
      · rfl
      · rename_i hnot; exact False.elim (hnot (Nat.le_of_lt_succ hi))
    have h2 : CommQAlg.finSum (n - s) (fun j =>
        if s + 1 + j ≤ s then F (s + 1 + j) (s - (s + 1 + j)) (n - s) else CommQAlg.zero) = CommQAlg.zero := by
      rw [CommQAlg.finSum_congr (fun j _ => by
        split
        · rename_i hle
          have hlt : s < s + 1 + j := Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (Nat.le_add_right (s + 1) j)
          exact False.elim (Nat.not_le_of_gt hlt hle)
        · rfl)]
      exact CommQAlg.finSum_zero_fn (n - s)
    rw [h1, h2, CommQAlg.add_zero]
  have hR : CommQAlg.finSum (n + 1) (fun i => CommQAlg.finSum ((n - i) + 1) (fun j => F i j ((n - i) - j))) =
      CommQAlg.finSum (n + 1) (fun i => CommQAlg.finSum (n + 1) (fun s =>
        if i ≤ s then F i (s - i) (n - s) else CommQAlg.zero)) := by
    apply CommQAlg.finSum_congr
    intro i hi
    have hilen : i ≤ n := Nat.le_of_lt_succ hi
    have hsplit : n + 1 = i + ((n - i) + 1) := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le hilen]
    rw [hsplit, CommQAlg.finSum_split i ((n - i) + 1)]
    have h1 : CommQAlg.finSum i (fun s => if i ≤ s then F i (s - i) (n - s) else CommQAlg.zero) = CommQAlg.zero := by
      rw [CommQAlg.finSum_congr (fun s hs => by
        split
        · rename_i hle; exact False.elim (Nat.not_le_of_gt hs hle)
        · rfl)]
      exact CommQAlg.finSum_zero_fn i
    have h2 : CommQAlg.finSum ((n - i) + 1) (fun j =>
        if i ≤ i + j then F i ((i + j) - i) (n - (i + j)) else CommQAlg.zero) =
        CommQAlg.finSum ((n - i) + 1) (fun j => F i j ((n - i) - j)) := by
      apply CommQAlg.finSum_congr
      intro j _
      split
      · rw [Nat.add_sub_cancel_left, Nat.sub_add_eq]
      · rename_i hnot; exact False.elim (hnot (Nat.le_add_right i j))
    rw [h1, CommQAlg.zero_add, h2]
  rw [hL, CommQAlg.finSum_swap, ← hR]

theorem mul_assoc (f g h : FPS R) : Eqv (mul (mul f g) h) (mul f (mul g h)) := fun n => by
  change CommQAlg.finSum (n + 1) (fun s =>
      CommQAlg.mul (CommQAlg.finSum (s + 1) (fun i => CommQAlg.mul (f i) (g (s - i)))) (h (n - s))) =
    CommQAlg.finSum (n + 1) (fun i =>
      CommQAlg.mul (f i) (CommQAlg.finSum ((n - i) + 1) (fun j => CommQAlg.mul (g j) (h ((n - i) - j)))))
  have h1 : CommQAlg.finSum (n + 1) (fun s =>
      CommQAlg.mul (CommQAlg.finSum (s + 1) (fun i => CommQAlg.mul (f i) (g (s - i)))) (h (n - s))) =
      CommQAlg.finSum (n + 1) (fun s =>
        CommQAlg.finSum (s + 1) (fun i => CommQAlg.mul (CommQAlg.mul (f i) (g (s - i))) (h (n - s)))) := by
    apply CommQAlg.finSum_congr
    intro s _
    exact CommQAlg.finSum_mul _ _ _
  have h2 : CommQAlg.finSum (n + 1) (fun i =>
      CommQAlg.mul (f i) (CommQAlg.finSum ((n - i) + 1) (fun j => CommQAlg.mul (g j) (h ((n - i) - j))))) =
      CommQAlg.finSum (n + 1) (fun i =>
        CommQAlg.finSum ((n - i) + 1) (fun j => CommQAlg.mul (CommQAlg.mul (f i) (g j)) (h ((n - i) - j)))) := by
    apply CommQAlg.finSum_congr
    intro i _
    rw [CommQAlg.mul_finSum]
    apply CommQAlg.finSum_congr
    intro j _
    exact (CommQAlg.mul_assoc _ _ _).symm
  rw [h1, h2]
  exact finSum_tri_swap n (fun a b c => CommQAlg.mul (CommQAlg.mul (f a) (g b)) (h c))

theorem mul_left_comm (f g h : FPS R) : Eqv (mul f (mul g h)) (mul g (mul f h)) :=
  ((mul_assoc f g h).symm.trans (mul_congr (mul_comm f g) (Eqv.refl h))).trans (mul_assoc g f h)

theorem mul_X_eq_shift (f : FPS R) : Eqv (mul X f) (shift f) := fun n => by
  cases n with
  | zero =>
    rw [mul_zero_at]
    exact CommQAlg.zero_mul _
  | succ k =>
    change CommQAlg.finSum (k + 2) (fun i => CommQAlg.mul (X i) (f ((k + 1) - i))) = f k
    rw [CommQAlg.finSum_single (Nat.succ_lt_succ (Nat.zero_lt_succ k))]
    · have hsub : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub]
      exact CommQAlg.one_mul (f k)
    · intro i _ hne
      cases i with
      | zero => exact CommQAlg.zero_mul _
      | succ m =>
        cases m with
        | zero => exact False.elim (hne rfl)
        | succ _ => exact CommQAlg.zero_mul _

theorem pow_zero (f : FPS R) : pow f 0 = one := rfl
theorem pow_succ (f : FPS R) (m : Nat) : pow f (m + 1) = mul f (pow f m) := rfl

theorem pow_one (f : FPS R) : Eqv (pow f 1) f := mul_one f

theorem pow_add (f : FPS R) (a b : Nat) : Eqv (pow f (a + b)) (mul (pow f a) (pow f b)) := by
  induction a with
  | zero =>
    rw [Nat.zero_add, pow_zero]
    exact (one_mul (pow f b)).symm
  | succ a ih =>
    rw [Nat.succ_add, pow_succ, pow_succ]
    exact (mul_congr (Eqv.refl f) ih).trans (mul_assoc f (pow f a) (pow f b)).symm

theorem pow_mul_distrib (f g : FPS R) (m : Nat) :
    Eqv (pow (mul f g) m) (mul (pow f m) (pow g m)) := by
  induction m with
  | zero => exact (one_mul one).symm
  | succ m ih =>
    rw [pow_succ, pow_succ, pow_succ]
    have h1 : Eqv (mul (mul f g) (pow (mul f g) m)) (mul (mul f g) (mul (pow f m) (pow g m))) :=
      mul_congr (Eqv.refl _) ih
    have h2 : Eqv (mul (mul f g) (mul (pow f m) (pow g m))) (mul f (mul g (mul (pow f m) (pow g m)))) :=
      mul_assoc f g _
    have h3 : Eqv (mul f (mul g (mul (pow f m) (pow g m)))) (mul f (mul (pow f m) (mul g (pow g m)))) :=
      mul_congr (Eqv.refl f) (mul_left_comm g (pow f m) (pow g m))
    have h4 : Eqv (mul f (mul (pow f m) (mul g (pow g m)))) (mul (mul f (pow f m)) (mul g (pow g m))) :=
      (mul_assoc f (pow f m) (mul g (pow g m))).symm
    exact ((h1.trans h2).trans h3).trans h4

theorem pow_zero_at (f : FPS R) (m : Nat) : pow f m 0 = CommQAlg.pow (f 0) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, mul_zero_at, ih, CommQAlg.pow_succ]

/-! #### Vanishing Order (Spectral Gap) -/

/-- `f` vanishes strictly below degree `k`: `f_n = 0` for all `n < k`. -/
def VanishesBelow (k : Nat) (f : FPS R) : Prop := ∀ n : Nat, n < k → f n = CommQAlg.zero

theorem vanishesBelow_zero (f : FPS R) : VanishesBelow 0 f := fun n hn =>
  False.elim (Nat.not_lt_zero n hn)

theorem vanishesBelow_congr {k : Nat} {f g : FPS R} (h : Eqv f g) (hf : VanishesBelow k f) :
    VanishesBelow k g := fun n hn => by
  rw [← h n]; exact hf n hn

theorem vanishesBelow_mono {a b : Nat} (hab : a ≤ b) {f : FPS R} (hf : VanishesBelow b f) :
    VanishesBelow a f := fun n hn => hf n (Nat.lt_of_lt_of_le hn hab)

theorem vanishesBelow_add {k : Nat} {f g : FPS R} (hf : VanishesBelow k f) (hg : VanishesBelow k g) :
    VanishesBelow k (add f g) := fun n hn => by
  change CommQAlg.add (f n) (g n) = CommQAlg.zero
  rw [hf n hn, hg n hn, CommQAlg.zero_add]

theorem vanishesBelow_smulQ {k : Nat} (q : RatQ) {f : FPS R} (hf : VanishesBelow k f) :
    VanishesBelow k (smulQ q f) := fun n hn => by
  change CommQAlg.smulQ q (f n) = CommQAlg.zero
  rw [hf n hn, CommQAlg.smulQ_zero]

theorem vanishesBelow_mul {a b : Nat} {f g : FPS R}
    (hf : VanishesBelow a f) (hg : VanishesBelow b g) :
    VanishesBelow (a + b) (mul f g) := fun n hn => by
  change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (g (n - i))) = CommQAlg.zero
  rw [CommQAlg.finSum_congr (fun i hi => by
    by_cases hia : i < a
    · rw [hf i hia, CommQAlg.zero_mul]
    · have hai : a ≤ i := Nat.le_of_not_lt hia
      have hin : i ≤ n := Nat.le_of_lt_succ hi
      have hsum : a + (n - i) < a + b :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right hai (n - i)) (by rw [Nat.add_sub_of_le hin]; exact hn)
      have hsub : n - i < b := Nat.lt_of_add_lt_add_left hsum
      rw [hg (n - i) hsub, CommQAlg.mul_zero])]
  exact CommQAlg.finSum_zero_fn (n + 1)

theorem vanishesBelow_pow {g : Nat} {E : FPS R} (hE : VanishesBelow g E) (j : Nat) :
    VanishesBelow (j * g) (pow E j) := by
  induction j with
  | zero =>
    rw [Nat.zero_mul]
    exact vanishesBelow_zero _
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm, pow_succ]
    exact vanishesBelow_mul hE ih

/-! #### Formal Derivative & Euler Operator -/

theorem deriv_const (c : R) : Eqv (deriv (const c)) zero := fun n => by
  change CommQAlg.smulQ (RatQ.ofNat (n + 1)) CommQAlg.zero = CommQAlg.zero
  exact CommQAlg.smulQ_zero _

theorem deriv_zero : Eqv (deriv (zero : FPS R)) zero := fun n => by
  change CommQAlg.smulQ (RatQ.ofNat (n + 1)) CommQAlg.zero = CommQAlg.zero
  exact CommQAlg.smulQ_zero _

theorem deriv_one : Eqv (deriv (one : FPS R)) zero := deriv_const CommQAlg.one

theorem deriv_X : Eqv (deriv (X : FPS R)) one := fun n => by
  cases n with
  | zero =>
    change CommQAlg.smulQ (RatQ.ofNat 1) CommQAlg.one = CommQAlg.one
    exact CommQAlg.one_smulQ _
  | succ k =>
    change CommQAlg.smulQ (RatQ.ofNat (k + 2)) CommQAlg.zero = CommQAlg.zero
    exact CommQAlg.smulQ_zero _

theorem deriv_add (f g : FPS R) : Eqv (deriv (add f g)) (add (deriv f) (deriv g)) := fun _ =>
  CommQAlg.smulQ_add _ _ _

theorem deriv_neg (f : FPS R) : Eqv (deriv (neg f)) (neg (deriv f)) := fun n => by
  change CommQAlg.smulQ (RatQ.ofNat (n + 1)) (CommQAlg.neg (f (n + 1))) =
      CommQAlg.neg (CommQAlg.smulQ (RatQ.ofNat (n + 1)) (f (n + 1)))
  rw [CommQAlg.neg_eq_smulQ, CommQAlg.neg_eq_smulQ, ← CommQAlg.mul_smulQ, ← CommQAlg.mul_smulQ, RatQ.mul_comm]

theorem deriv_sub (f g : FPS R) : Eqv (deriv (sub f g)) (sub (deriv f) (deriv g)) :=
  (deriv_add f (neg g)).trans (add_congr (Eqv.refl _) (deriv_neg g))

theorem deriv_smulQ (q : RatQ) (f : FPS R) : Eqv (deriv (smulQ q f)) (smulQ q (deriv f)) := fun n => by
  change CommQAlg.smulQ (RatQ.ofNat (n + 1)) (CommQAlg.smulQ q (f (n + 1))) =
      CommQAlg.smulQ q (CommQAlg.smulQ (RatQ.ofNat (n + 1)) (f (n + 1)))
  rw [← CommQAlg.mul_smulQ, ← CommQAlg.mul_smulQ, RatQ.mul_comm]

theorem deriv_smulR (c : R) (f : FPS R) : Eqv (deriv (smulR c f)) (smulR c (deriv f)) := fun n => by
  change CommQAlg.smulQ (RatQ.ofNat (n + 1)) (CommQAlg.mul c (f (n + 1))) =
      CommQAlg.mul c (CommQAlg.smulQ (RatQ.ofNat (n + 1)) (f (n + 1)))
  exact (CommQAlg.smulQ_mul_right _ _ _).symm

theorem euler_eq_shift_deriv (f : FPS R) : Eqv (euler f) (shift (deriv f)) := fun n => by
  cases n with
  | zero =>
    change CommQAlg.smulQ 0 (f 0) = CommQAlg.zero
    exact CommQAlg.zero_smulQ _
  | succ k => rfl

theorem euler_eq_mul_X_deriv (f : FPS R) : Eqv (euler f) (mul X (deriv f)) :=
  (euler_eq_shift_deriv f).trans (mul_X_eq_shift (deriv f)).symm

/-- Uniqueness from initial value and formal derivative (uses ℚ-invertibility of `n+1`). -/
theorem eqv_of_deriv_eqv {f g : FPS R} (h0 : f 0 = g 0) (hd : Eqv (deriv f) (deriv g)) :
    Eqv f g := fun n => by
  cases n with
  | zero => exact h0
  | succ k =>
    have hdk : CommQAlg.smulQ (RatQ.ofNat (k + 1)) (f (k + 1)) =
        CommQAlg.smulQ (RatQ.ofNat (k + 1)) (g (k + 1)) := hd k
    have hinv := congrArg (CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (k + 1)))) hdk
    rw [← CommQAlg.mul_smulQ, ← CommQAlg.mul_smulQ, RatQ.ofNat_inv_mul (k + 1) (Nat.succ_pos k),
        CommQAlg.one_smulQ, CommQAlg.one_smulQ] at hinv
    exact hinv

/-- Leibniz product rule for formal power series: `(f * g)' ≈ f' * g + f * g'`. -/
theorem deriv_mul (f g : FPS R) :
    Eqv (deriv (mul f g)) (add (mul (deriv f) g) (mul f (deriv g))) := fun n => by
  change CommQAlg.smulQ (RatQ.ofNat (n + 1))
      (CommQAlg.finSum (n + 2) (fun i => CommQAlg.mul (f i) (g ((n + 1) - i)))) =
    CommQAlg.add
      (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (CommQAlg.smulQ (RatQ.ofNat (i + 1)) (f (i + 1))) (g (n - i))))
      (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (CommQAlg.smulQ (RatQ.ofNat ((n - i) + 1)) (g ((n - i) + 1)))))
  -- Rewrite LHS as ∑_{i=0}^{n+1} (i + (n + 1 - i)) * f_i g_{n+1-i}
  rw [← CommQAlg.finSum_smulQ]
  have hsplit_sum : CommQAlg.finSum (n + 2) (fun i =>
      CommQAlg.smulQ (RatQ.ofNat (n + 1)) (CommQAlg.mul (f i) (g ((n + 1) - i)))) =
      CommQAlg.add
        (CommQAlg.finSum (n + 2) (fun i => CommQAlg.mul (CommQAlg.smulQ (RatQ.ofNat i) (f i)) (g ((n + 1) - i))))
        (CommQAlg.finSum (n + 2) (fun i => CommQAlg.mul (f i) (CommQAlg.smulQ (RatQ.ofNat ((n + 1) - i)) (g ((n + 1) - i))))) := by
    rw [← CommQAlg.finSum_add]
    apply CommQAlg.finSum_congr
    intro i hi
    have hle : i ≤ n + 1 := Nat.le_of_lt_succ hi
    have hadd : i + ((n + 1) - i) = n + 1 := Nat.add_sub_of_le hle
    have hq : RatQ.ofNat (n + 1) = RatQ.ofNat i + RatQ.ofNat ((n + 1) - i) := by
      calc
        RatQ.ofNat (n + 1) = RatQ.ofNat (i + ((n + 1) - i)) := by rw [hadd]
        _ = RatQ.ofNat i + RatQ.ofNat ((n + 1) - i) := RatQ.ofNat_add _ _
    rw [hq, CommQAlg.add_smulQ, CommQAlg.smulQ_mul_left, CommQAlg.smulQ_mul_right]
  rw [hsplit_sum]
  -- Drop the i = 0 term from the first sum and the i = n + 1 term from the second sum!
  have hfirst : CommQAlg.finSum (n + 2) (fun i => CommQAlg.mul (CommQAlg.smulQ (RatQ.ofNat i) (f i)) (g ((n + 1) - i))) =
      CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (CommQAlg.smulQ (RatQ.ofNat (i + 1)) (f (i + 1))) (g (n - i))) := by
    have hsp := CommQAlg.finSum_split (R := R) 1 (n + 1)
      (fun i => CommQAlg.mul (CommQAlg.smulQ (RatQ.ofNat i) (f i)) (g ((n + 1) - i)))
    have h1 : 1 + (n + 1) = n + 2 := Nat.add_comm 1 (n + 1)
    rw [h1] at hsp
    rw [hsp, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]
    have hz : CommQAlg.mul (CommQAlg.smulQ (RatQ.ofNat 0) (f 0)) (g ((n + 1) - 0)) = CommQAlg.zero := by
      change CommQAlg.mul (CommQAlg.smulQ 0 (f 0)) _ = CommQAlg.zero
      rw [CommQAlg.zero_smulQ, CommQAlg.zero_mul]
    rw [hz, CommQAlg.zero_add]
    apply CommQAlg.finSum_congr
    intro j _
    have hj : 1 + j = j + 1 := Nat.add_comm 1 j
    rw [hj, Nat.succ_sub_succ_eq_sub]
  have hsecond : CommQAlg.finSum (n + 2) (fun i => CommQAlg.mul (f i) (CommQAlg.smulQ (RatQ.ofNat ((n + 1) - i)) (g ((n + 1) - i)))) =
      CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (f i) (CommQAlg.smulQ (RatQ.ofNat ((n - i) + 1)) (g ((n - i) + 1)))) := by
    rw [CommQAlg.finSum_succ, Nat.sub_self]
    have hz : CommQAlg.mul (f (n + 1)) (CommQAlg.smulQ (RatQ.ofNat 0) (g 0)) = CommQAlg.zero := by
      change CommQAlg.mul _ (CommQAlg.smulQ 0 (g 0)) = CommQAlg.zero
      rw [CommQAlg.zero_smulQ, CommQAlg.mul_zero]
    rw [hz, CommQAlg.add_zero]
    apply CommQAlg.finSum_congr
    intro i hi
    rw [nat_succ_sub_eq (Nat.le_of_lt_succ hi)]
  rw [hfirst, hsecond]

/-- Power rule: `(f^(m+1))' ≈ (m + 1) · f^m · f'`. -/
theorem deriv_pow (f : FPS R) (m : Nat) :
    Eqv (deriv (pow f (m + 1))) (smulQ (RatQ.ofNat (m + 1)) (mul (pow f m) (deriv f))) := by
  induction m with
  | zero =>
    have h1 : Eqv (pow f 1) f := pow_one f
    have h2 : Eqv (deriv (pow f 1)) (deriv f) := deriv_congr h1
    refine h2.trans ?_
    intro n
    change deriv f n = CommQAlg.smulQ (RatQ.ofNat 1) (mul one (deriv f) n)
    rw [one_mul (deriv f) n]
    exact (CommQAlg.one_smulQ _).symm
  | succ k ih =>
    rw [pow_succ f (k + 1)]
    refine (deriv_mul f (pow f (k + 1))).trans ?_
    refine (add_congr (Eqv.refl _) (mul_congr (Eqv.refl f) ih)).trans ?_
    refine (add_congr (mul_comm (deriv f) (pow f (k + 1)))
      ((smulQ_mul_right (RatQ.ofNat (k + 1)) f (mul (pow f k) (deriv f))).trans
        (smulQ_congr (RatQ.ofNat (k + 1)) (mul_assoc f (pow f k) (deriv f)).symm))).trans ?_
    intro n
    change CommQAlg.add (mul (pow f (k + 1)) (deriv f) n)
        (CommQAlg.smulQ (RatQ.ofNat (k + 1)) (mul (pow f (k + 1)) (deriv f) n)) =
      CommQAlg.smulQ (RatQ.ofNat (k + 2)) (mul (pow f (k + 1)) (deriv f) n)
    have h1 : RatQ.ofNat (k + 2) = 1 + RatQ.ofNat (k + 1) := by
      have hk : k + 2 = 1 + (k + 1) := Nat.add_comm (k + 1) 1
      rw [hk, RatQ.ofNat_add]; rfl
    rw [h1, CommQAlg.add_smulQ, CommQAlg.one_smulQ]

theorem euler_mul (f g : FPS R) :
    Eqv (euler (mul f g)) (add (mul (euler f) g) (mul f (euler g))) := by
  refine (euler_eq_mul_X_deriv (mul f g)).trans ?_
  refine (mul_congr (Eqv.refl X) (deriv_mul f g)).trans ?_
  refine (left_distrib X (mul (deriv f) g) (mul f (deriv g))).trans ?_
  apply add_congr
  · exact ((mul_assoc X (deriv f) g).symm).trans (mul_congr (euler_eq_mul_X_deriv f).symm (Eqv.refl g))
  · exact (mul_left_comm X f (deriv g)).trans (mul_congr (Eqv.refl f) (euler_eq_mul_X_deriv g).symm)

/-! #### Multiplicative Inverse of Unit FPS (`f 0 = 1`) -/

private def invUnitPrefix (f : FPS R) : Nat → FPS R
  | 0 => fun _ => CommQAlg.one
  | k + 1 =>
    let prev := invUnitPrefix f k
    let next := CommQAlg.neg (CommQAlg.finSum (k + 1) (fun j => CommQAlg.mul (f ((k + 1) - j)) (prev j)))
    fun m => if m = k + 1 then next else prev m

/-- Structurally recursive inverse of `f` assuming `f 0 = 1`. -/
def invUnit (f : FPS R) (n : Nat) : R := invUnitPrefix f n n

theorem invUnit_zero (f : FPS R) : invUnit f 0 = CommQAlg.one := rfl

private theorem invUnitPrefix_eq_of_le (f : FPS R) {m n : Nat} (h : m ≤ n) :
    invUnitPrefix f n m = invUnit f m := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm; rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · have hle : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmk)
      change (if m = k + 1 then _ else invUnitPrefix f k m) = invUnit f m
      split
      · rename_i hc; exact False.elim (hmk hc)
      · exact ih hle

theorem invUnit_succ (f : FPS R) (k : Nat) :
    invUnit f (k + 1) =
      CommQAlg.neg (CommQAlg.finSum (k + 1) (fun j => CommQAlg.mul (f ((k + 1) - j)) (invUnit f j))) := by
  change (if k + 1 = k + 1 then
      CommQAlg.neg (CommQAlg.finSum (k + 1) (fun j => CommQAlg.mul (f ((k + 1) - j)) (invUnitPrefix f k j)))
    else invUnitPrefix f k (k + 1)) = _
  split
  · apply congrArg CommQAlg.neg
    apply CommQAlg.finSum_congr
    intro j hj
    rw [invUnitPrefix_eq_of_le f (Nat.le_of_lt_succ hj)]
  · rename_i hne; exact False.elim (hne rfl)

theorem mul_invUnit (f : FPS R) (hf : f 0 = CommQAlg.one) : Eqv (mul f (invUnit f)) one := fun n => by
  cases n with
  | zero =>
    rw [mul_zero_at, hf, invUnit_zero, CommQAlg.one_mul]
    rfl
  | succ k =>
    change CommQAlg.finSum (k + 2) (fun i => CommQAlg.mul (f i) (invUnit f ((k + 1) - i))) = CommQAlg.zero
    rw [finSum_rev (k + 1) (fun i => CommQAlg.mul (f i) (invUnit f ((k + 1) - i)))]
    have hcongr : CommQAlg.finSum (k + 2) (fun j => CommQAlg.mul (f ((k + 1) - j)) (invUnit f ((k + 1) - ((k + 1) - j)))) =
        CommQAlg.finSum (k + 2) (fun j => CommQAlg.mul (f ((k + 1) - j)) (invUnit f j)) := by
      apply CommQAlg.finSum_congr
      intro j hj
      rw [Nat.sub_sub_self (Nat.le_of_lt_succ hj)]
    rw [hcongr, CommQAlg.finSum_succ, Nat.sub_self, hf, CommQAlg.one_mul, invUnit_succ f k]
    exact CommQAlg.add_neg _

theorem invUnit_mul (f : FPS R) (hf : f 0 = CommQAlg.one) : Eqv (mul (invUnit f) f) one :=
  (mul_comm _ _).trans (mul_invUnit f hf)

/-- Cancel a unit factor `u` (`u 0 = 1`): if `u * f ≈ u * g` then `f ≈ g`. -/
theorem eqv_of_unit_mul_eqv {u f g : FPS R} (hu : u 0 = CommQAlg.one)
    (h : Eqv (mul u f) (mul u g)) : Eqv f g := by
  have h1 : Eqv (mul (invUnit u) (mul u f)) (mul (invUnit u) (mul u g)) :=
    mul_congr (Eqv.refl _) h
  have hL : Eqv (mul (invUnit u) (mul u f)) f :=
    ((mul_assoc _ _ _).symm.trans (mul_congr (invUnit_mul u hu) (Eqv.refl f))).trans (one_mul f)
  have hR : Eqv (mul (invUnit u) (mul u g)) g :=
    ((mul_assoc _ _ _).symm.trans (mul_congr (invUnit_mul u hu) (Eqv.refl g))).trans (one_mul g)
  exact (hL.symm.trans h1).trans hR

/-! #### Negative Binomial Series `(1 - u)^{-a}` -/

/-- Exact power series `(1 - u)^{-a} = ∑_{k ≥ 0} C(a + k - 1, k) u^k`. -/
def oneSubInvPow (a : RatQ) : FPS R := fun k =>
  CommQAlg.smulQ (negBinomCoeff a k) CommQAlg.one

theorem oneSubInvPow_zero_at (a : RatQ) : oneSubInvPow (R := R) a 0 = CommQAlg.one := by
  change CommQAlg.smulQ 1 CommQAlg.one = CommQAlg.one
  exact CommQAlg.one_smulQ _

theorem deriv_oneSubInvPow (a : RatQ) :
    Eqv (deriv (oneSubInvPow (R := R) a)) (smulQ a (oneSubInvPow (a + 1))) := fun k => by
  change CommQAlg.smulQ (RatQ.ofNat (k + 1)) (CommQAlg.smulQ (negBinomCoeff a (k + 1)) CommQAlg.one) =
      CommQAlg.smulQ a (CommQAlg.smulQ (negBinomCoeff (a + 1) k) CommQAlg.one)
  rw [← CommQAlg.mul_smulQ, ← CommQAlg.mul_smulQ, negBinomCoeff_deriv]

/-- Key linear ODE: `(1 - u) · (1 - u)^{-(a+1)} ≈ (1 - u)^{-a}` — wait, `(1 - u) * f_a' = a * f_a`. -/
theorem oneSub_mul_oneSubInvPow (a : RatQ) :
    Eqv (mul (sub one X) (oneSubInvPow (R := R) (a + 1))) (oneSubInvPow a) := by
  -- Proof by induction on n using Pascal / derivative recurrence!
  -- Actually even simpler: compare `deriv (oneSubInvPow a)` and `(1-u) * deriv (oneSubInvPow a)`?
  -- Direct coefficient calculation on `n`:
  -- `[u^0] = 1`, `[u^{k+1}] = negBinomCoeff (a+1) (k+1) - negBinomCoeff (a+1) k = negBinomCoeff a (k+1)`.
  intro n
  have hmul : mul (sub one X) (oneSubInvPow (R := R) (a + 1)) n =
      sub (oneSubInvPow (R := R) (a + 1)) (shift (oneSubInvPow (a + 1))) n := by
    have h1 : Eqv (mul (sub one X) (oneSubInvPow (R := R) (a + 1)))
        (add (mul one (oneSubInvPow (a + 1))) (mul (neg X) (oneSubInvPow (a + 1)))) :=
      right_distrib one (neg X) _
    have h2 : Eqv (add (mul one (oneSubInvPow (R := R) (a + 1))) (mul (neg X) (oneSubInvPow (a + 1))))
        (sub (oneSubInvPow (a + 1)) (shift (oneSubInvPow (a + 1)))) :=
      add_congr (one_mul _) ((neg_mul X _).trans (neg_congr (mul_X_eq_shift _)))
    exact (h1.trans h2) n
  rw [hmul]
  cases n with
  | zero =>
    change CommQAlg.add (oneSubInvPow (R := R) (a + 1) 0) (CommQAlg.neg CommQAlg.zero) =
        oneSubInvPow a 0
    have hneg0 : CommQAlg.neg (CommQAlg.zero : R) = CommQAlg.zero := by
      rw [CommQAlg.neg_eq_smulQ, CommQAlg.smulQ_zero]
    rw [oneSubInvPow_zero_at, oneSubInvPow_zero_at, hneg0, CommQAlg.add_zero]
  | succ k =>
    change CommQAlg.add (CommQAlg.smulQ (negBinomCoeff (a + 1) (k + 1)) CommQAlg.one)
        (CommQAlg.neg (CommQAlg.smulQ (negBinomCoeff (a + 1) k) CommQAlg.one)) =
      CommQAlg.smulQ (negBinomCoeff a (k + 1)) CommQAlg.one
    rw [← CommQAlg.smulQ_neg, ← CommQAlg.add_smulQ]
    -- Show `negBinomCoeff (a + 1) (k + 1) + (- negBinomCoeff (a + 1) k) = negBinomCoeff a (k + 1)`
    -- Multiply both sides by `(k + 1)!`? Better: multiply by `RatQ.ofNat (k + 1)` using `negBinomCoeff_deriv`!
    -- Wait: `(k+1) * negBinomCoeff a (k+1) = a * negBinomCoeff (a+1) k`,
    -- and `(k+1) * negBinomCoeff (a+1) (k+1) = (a+1+k) * negBinomCoeff (a+1) k`?
    -- Check `binomQ_succ_mul`: `(k+1) * C(a+1+k, k+1) = C(a+1+k, k) * (a+1) = ...`
    -- Let's prove `negBinomCoeff_pascal`: `negBinomCoeff (a + 1) (k + 1) - negBinomCoeff (a + 1) k = negBinomCoeff a (k + 1)`
    -- by induction on `k`! Wait: `C(x+1, k+1) - C(x, k) = C(x, k+1)`:
    -- Multiply by `(k+1)`: `(k+1) C(a+1+k, k+1) = (a+1) * negBinomCoeff (a+2) k`? No,
    -- `negBinomCoeff (a+1) (k+1) = C(a+k+1, k+1)` and `negBinomCoeff a (k+1) = C(a+k, k+1)` and `negBinomCoeff (a+1) k = C(a+k, k)`.
    -- And `fallingFact (x+1) (k+1) = (x+1) * fallingFact x k`!
    -- Let's prove `fallingFact (x+1) k = fallingFact x k + k * fallingFact x (k-1)`? Even simpler!
    -- `fallingFact (x+1) (k+1) = (x+1) * fallingFact x k` vs `fallingFact x (k+1) = fallingFact x k * (x - k)`.
    -- Subtract them! `fallingFact (x+1) (k+1) - fallingFact x (k+1) = fallingFact x k * ((x+1) - (x-k)) = (k+1) * fallingFact x k`!
    -- Divide by `(k+1)!`: `C(x+1, k+1) - C(x, k+1) = C(x, k)`!! ONE-LINE PROOF!!
    have hff_shift : ∀ (x : RatQ) (m : Nat),
        fallingFact (x + 1) (m + 1) = (x + 1) * fallingFact x m := by
      intro x m
      induction m with
      | zero =>
        change (1 : RatQ) * ((x + 1) - RatQ.ofNat 0) = (x + 1) * 1
        have h0 : RatQ.ofNat 0 = 0 := rfl
        rw [h0, RatQ.one_mul, RatQ.mul_one]
        change (x + 1) + (-0) = x + 1
        rw [RatQ.neg_zero, RatQ.add_zero]
      | succ j ih =>
        change fallingFact (x + 1) (j + 1) * ((x + 1) - RatQ.ofNat (j + 1)) =
            (x + 1) * (fallingFact x j * (x - RatQ.ofNat j))
        have hsub : (x + 1) - RatQ.ofNat (j + 1) = x - RatQ.ofNat j := by
          have hj : RatQ.ofNat (j + 1) = RatQ.ofNat j + 1 := RatQ.ofNat_add j 1
          change (x + 1) + (-RatQ.ofNat (j + 1)) = x + (-RatQ.ofNat j)
          rw [hj]
          have hneg : -(RatQ.ofNat j + 1) = (-RatQ.ofNat j) + (-1) := by
            have h1 : (RatQ.ofNat j + 1) + ((-RatQ.ofNat j) + (-1)) = 0 := by
              calc
                (RatQ.ofNat j + 1) + ((-RatQ.ofNat j) + (-1))
                    = RatQ.ofNat j + (1 + ((-RatQ.ofNat j) + (-1))) := RatQ.add_assoc _ _ _
                _ = RatQ.ofNat j + ((1 + (-RatQ.ofNat j)) + (-1)) := by rw [← RatQ.add_assoc 1]
                _ = RatQ.ofNat j + (((-RatQ.ofNat j) + 1) + (-1)) := by rw [RatQ.add_comm 1 (-RatQ.ofNat j)]
                _ = RatQ.ofNat j + ((-RatQ.ofNat j) + (1 + (-1))) := by rw [RatQ.add_assoc (-RatQ.ofNat j)]
                _ = (RatQ.ofNat j + (-RatQ.ofNat j)) + (1 + (-1)) := (RatQ.add_assoc _ _ _).symm
                _ = 0 + 0 := by rw [RatQ.add_neg_cancel, RatQ.add_neg_cancel]
                _ = 0 := RatQ.zero_add 0
            calc
              -(RatQ.ofNat j + 1) = -(RatQ.ofNat j + 1) + 0 := (RatQ.add_zero _).symm
              _ = -(RatQ.ofNat j + 1) + ((RatQ.ofNat j + 1) + ((-RatQ.ofNat j) + (-1))) := by rw [h1]
              _ = (-(RatQ.ofNat j + 1) + (RatQ.ofNat j + 1)) + ((-RatQ.ofNat j) + (-1)) := (RatQ.add_assoc _ _ _).symm
              _ = 0 + ((-RatQ.ofNat j) + (-1)) := by rw [RatQ.neg_add_cancel]
              _ = (-RatQ.ofNat j) + (-1) := RatQ.zero_add _
          rw [hneg]
          calc
            (x + 1) + ((-RatQ.ofNat j) + (-1))
                = x + (1 + ((-RatQ.ofNat j) + (-1))) := RatQ.add_assoc _ _ _
            _ = x + ((1 + (-RatQ.ofNat j)) + (-1)) := by rw [← RatQ.add_assoc 1]
            _ = x + (((-RatQ.ofNat j) + 1) + (-1)) := by rw [RatQ.add_comm 1 (-RatQ.ofNat j)]
            _ = x + ((-RatQ.ofNat j) + (1 + (-1))) := by rw [RatQ.add_assoc (-RatQ.ofNat j)]
            _ = (x + (-RatQ.ofNat j)) + (1 + (-1)) := (RatQ.add_assoc _ _ _).symm
            _ = (x + (-RatQ.ofNat j)) + 0 := by rw [RatQ.add_neg_cancel]
            _ = x + (-RatQ.ofNat j) := RatQ.add_zero _
        rw [ih, hsub, RatQ.mul_assoc]
    have hpascal : ∀ (x : RatQ) (m : Nat),
        binomQ (x + 1) (m + 1) = binomQ x (m + 1) + binomQ x m := by
      intro x m
      have hm_ne : RatQ.ofNat (m + 1) ≠ 0 := RatQ.ofNat_ne_zero (Nat.succ_pos m)
      have hmul_eq : RatQ.ofNat (m + 1) * binomQ (x + 1) (m + 1) =
          RatQ.ofNat (m + 1) * (binomQ x (m + 1) + binomQ x m) := by
        have hL : RatQ.ofNat (m + 1) * binomQ (x + 1) (m + 1) = (x + 1) * binomQ x m := by
          have hstep : RatQ.ofNat (m + 1) * binomQ (x + 1) (m + 1) =
              fallingFact (x + 1) (m + 1) * RatQ.inv (RatQ.ofNat (fact m)) := by
            change RatQ.ofNat (m + 1) * (fallingFact (x + 1) (m + 1) * RatQ.inv (RatQ.ofNat (fact (m + 1)))) =
                fallingFact (x + 1) (m + 1) * RatQ.inv (RatQ.ofNat (fact m))
            have hfact_inv : RatQ.ofNat (m + 1) * RatQ.inv (RatQ.ofNat (fact (m + 1))) =
                RatQ.inv (RatQ.ofNat (fact m)) := by
              have hfm : RatQ.ofNat (fact (m + 1)) = RatQ.ofNat (m + 1) * RatQ.ofNat (fact m) :=
                RatQ.ofNat_mul (m + 1) (fact m)
              have hprod : RatQ.ofNat (fact (m + 1)) * (RatQ.ofNat (m + 1) * RatQ.inv (RatQ.ofNat (fact (m + 1)))) =
                  RatQ.ofNat (fact (m + 1)) * RatQ.inv (RatQ.ofNat (fact m)) := by
                calc
                  RatQ.ofNat (fact (m + 1)) * (RatQ.ofNat (m + 1) * RatQ.inv (RatQ.ofNat (fact (m + 1))))
                      = RatQ.ofNat (m + 1) * (RatQ.ofNat (fact (m + 1)) * RatQ.inv (RatQ.ofNat (fact (m + 1)))) := by
                        simp only [RatQ.mul_left_comm]
                  _ = RatQ.ofNat (m + 1) * 1 := by
                        rw [RatQ.ofNat_mul_inv (fact (m + 1)) (fact_pos (m + 1))]
                  _ = RatQ.ofNat (m + 1) := RatQ.mul_one _
                  _ = RatQ.ofNat (m + 1) * (RatQ.ofNat (fact m) * RatQ.inv (RatQ.ofNat (fact m))) := by
                        rw [RatQ.ofNat_mul_inv (fact m) (fact_pos m), RatQ.mul_one]
                  _ = (RatQ.ofNat (m + 1) * RatQ.ofNat (fact m)) * RatQ.inv (RatQ.ofNat (fact m)) :=
                        (RatQ.mul_assoc _ _ _).symm
                  _ = RatQ.ofNat (fact (m + 1)) * RatQ.inv (RatQ.ofNat (fact m)) := by rw [← hfm]
              calc
                RatQ.ofNat (m + 1) * RatQ.inv (RatQ.ofNat (fact (m + 1)))
                    = (RatQ.inv (RatQ.ofNat (fact (m + 1))) * RatQ.ofNat (fact (m + 1))) *
                      (RatQ.ofNat (m + 1) * RatQ.inv (RatQ.ofNat (fact (m + 1)))) := by
                      rw [RatQ.ofNat_inv_mul (fact (m + 1)) (fact_pos (m + 1)), RatQ.one_mul]
                _ = RatQ.inv (RatQ.ofNat (fact (m + 1))) *
                      (RatQ.ofNat (fact (m + 1)) * (RatQ.ofNat (m + 1) * RatQ.inv (RatQ.ofNat (fact (m + 1))))) :=
                      RatQ.mul_assoc _ _ _
                _ = RatQ.inv (RatQ.ofNat (fact (m + 1))) *
                      (RatQ.ofNat (fact (m + 1)) * RatQ.inv (RatQ.ofNat (fact m))) := by
                      rw [hprod]
                _ = (RatQ.inv (RatQ.ofNat (fact (m + 1))) * RatQ.ofNat (fact (m + 1))) *
                      RatQ.inv (RatQ.ofNat (fact m)) := (RatQ.mul_assoc _ _ _).symm
                _ = RatQ.inv (RatQ.ofNat (fact m)) := by
                      rw [RatQ.ofNat_inv_mul (fact (m + 1)) (fact_pos (m + 1)), RatQ.one_mul]
            calc
              RatQ.ofNat (m + 1) * (fallingFact (x + 1) (m + 1) * RatQ.inv (RatQ.ofNat (fact (m + 1))))
                  = fallingFact (x + 1) (m + 1) * (RatQ.ofNat (m + 1) * RatQ.inv (RatQ.ofNat (fact (m + 1)))) := by
                    simp only [RatQ.mul_left_comm]
              _ = fallingFact (x + 1) (m + 1) * RatQ.inv (RatQ.ofNat (fact m)) := by rw [hfact_inv]
          rw [hstep, hff_shift x m, RatQ.mul_assoc]
          rfl
        have hR : RatQ.ofNat (m + 1) * (binomQ x (m + 1) + binomQ x m) = (x + 1) * binomQ x m := by
          rw [RatQ.left_distrib, binomQ_succ_mul x m, RatQ.mul_comm (RatQ.ofNat (m + 1)) (binomQ x m),
              ← RatQ.left_distrib]
          have hsum : (x - RatQ.ofNat m) + RatQ.ofNat (m + 1) = x + 1 := by
            have hm1 : RatQ.ofNat (m + 1) = RatQ.ofNat m + 1 := RatQ.ofNat_add m 1
            change (x + (-RatQ.ofNat m)) + RatQ.ofNat (m + 1) = x + 1
            rw [hm1]
            calc
              (x + (-RatQ.ofNat m)) + (RatQ.ofNat m + 1)
                  = x + (((-RatQ.ofNat m) + RatQ.ofNat m) + 1) := by
                    simp only [RatQ.add_assoc]
              _ = x + (0 + 1) := by rw [RatQ.neg_add_cancel]
              _ = x + 1 := by rw [RatQ.zero_add]
          rw [hsum, RatQ.mul_comm]
        rw [hL, hR]
      have hinv := congrArg (fun z => RatQ.inv (RatQ.ofNat (m + 1)) * z) hmul_eq
      rw [← RatQ.mul_assoc, ← RatQ.mul_assoc, RatQ.inv_mul_cancel _ hm_ne, RatQ.one_mul, RatQ.one_mul] at hinv
      exact hinv
    have hcoeff : negBinomCoeff (a + 1) (k + 1) + (-negBinomCoeff (a + 1) k) = negBinomCoeff a (k + 1) := by
      have hp := hpascal (a + RatQ.ofNat k) k
      have harg : (a + 1) + RatQ.ofNat k = (a + RatQ.ofNat k) + 1 := by
        rw [RatQ.add_assoc, RatQ.add_comm 1 (RatQ.ofNat k), ← RatQ.add_assoc]
      have h1 : negBinomCoeff (a + 1) (k + 1) = binomQ ((a + RatQ.ofNat k) + 1) (k + 1) := by
        change binomQ ((a + 1) + RatQ.ofNat k) (k + 1) = _
        rw [harg]
      have h2 : negBinomCoeff (a + 1) k = binomQ (a + RatQ.ofNat k) k := by
        cases k with
        | zero =>
          change (1 : RatQ) = 1 * RatQ.inv (RatQ.ofNat 1)
          decide
        | succ j =>
          change binomQ ((a + 1) + RatQ.ofNat j) (j + 1) = binomQ (a + RatQ.ofNat (j + 1)) (j + 1)
          have hj : (a + 1) + RatQ.ofNat j = a + RatQ.ofNat (j + 1) := by
            have hjo : RatQ.ofNat (j + 1) = 1 + RatQ.ofNat j := by
              rw [Nat.add_comm]; exact RatQ.ofNat_add 1 j
            rw [hjo, RatQ.add_assoc]
          rw [hj]
      rw [h1, h2, hp]
      change (binomQ (a + RatQ.ofNat k) (k + 1) + binomQ (a + RatQ.ofNat k) k) +
          (-binomQ (a + RatQ.ofNat k) k) = binomQ (a + RatQ.ofNat k) (k + 1)
      rw [RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero]
    rw [hcoeff]

/-- Exponent addition law: `(1 - u)^{-a} * (1 - u)^{-b} ≈ (1 - u)^{-(a + b)}`. -/
theorem oneSubInvPow_add (a b : RatQ) :
    Eqv (mul (oneSubInvPow (R := R) a) (oneSubInvPow b)) (oneSubInvPow (a + b)) := by
  -- Both sides satisfy `(1 - u) * f' = (a + b) * f` and `f 0 = 1`.
  have hode : ∀ (x : RatQ),
      Eqv (mul (sub one X) (deriv (oneSubInvPow (R := R) x))) (smulQ x (oneSubInvPow x)) := fun x =>
    (mul_congr (Eqv.refl _) (deriv_oneSubInvPow x)).trans
      ((smulQ_mul_right x _ _).trans (smulQ_congr x (oneSub_mul_oneSubInvPow x)))
  have hP : Eqv (mul (sub one X) (deriv (mul (oneSubInvPow (R := R) a) (oneSubInvPow b))))
      (smulQ (a + b) (mul (oneSubInvPow a) (oneSubInvPow b))) := by
    refine (mul_congr (Eqv.refl _) (deriv_mul _ _)).trans ?_
    refine (left_distrib _ _ _).trans ?_
    have hL : Eqv (mul (sub one X) (mul (deriv (oneSubInvPow (R := R) a)) (oneSubInvPow b)))
        (smulQ a (mul (oneSubInvPow a) (oneSubInvPow b))) :=
      (((mul_assoc _ _ _).symm.trans (mul_congr (hode a) (Eqv.refl _))).trans
        (smulQ_mul_left a _ _))
    have hR : Eqv (mul (sub one X) (mul (oneSubInvPow (R := R) a) (deriv (oneSubInvPow b))))
        (smulQ b (mul (oneSubInvPow a) (oneSubInvPow b))) :=
      ((mul_left_comm _ _ _).trans (mul_congr (Eqv.refl _) (hode b))).trans (smulQ_mul_right b _ _)
    refine (add_congr hL hR).trans ?_
    intro n
    exact (CommQAlg.add_smulQ a b _).symm
  -- Uniqueness of `(1 - u) * f' = c * f` with `f 0 = 1` by strong induction on `n`!
  have huniq : ∀ (c : RatQ) (f g : FPS R),
      f 0 = g 0 →
      Eqv (mul (sub one X) (deriv f)) (smulQ c f) →
      Eqv (mul (sub one X) (deriv g)) (smulQ c g) →
      Eqv f g := by
    intro c f g h0 hf hg n
    induction n with
    | zero => exact h0
    | succ k ih =>
      -- `[u^k] ((1 - u) * f') = f'_k - f'_{k-1}` (with `f'_{-1} = 0`)
      have hstep : ∀ (h : FPS R),
          mul (sub one X) (deriv h) k =
          CommQAlg.add (deriv h k) (CommQAlg.neg (shift (deriv h) k)) := fun h => by
        have h1 := ((right_distrib one (neg X) (deriv h)).trans
          (add_congr (one_mul _) ((neg_mul X _).trans (neg_congr (mul_X_eq_shift _))))) k
        exact h1
      have hfk := hf k
      have hgk := hg k
      rw [hstep f] at hfk
      rw [hstep g] at hgk
      -- `shift (deriv f) k = shift (deriv g) k` because it depends only on `f k = g k`!
      have hsh : shift (deriv f) k = shift (deriv g) k := by
        cases k with
        | zero => rfl
        | succ j =>
          change CommQAlg.smulQ (RatQ.ofNat (j + 1)) (f (j + 1)) =
              CommQAlg.smulQ (RatQ.ofNat (j + 1)) (g (j + 1))
          rw [ih]
      have hdk : deriv f k = deriv g k := by
        have hEq : CommQAlg.add (deriv f k) (CommQAlg.neg (shift (deriv f) k)) =
            CommQAlg.add (deriv g k) (CommQAlg.neg (shift (deriv f) k)) := by
          rw [hfk, hsh, hgk]
          change CommQAlg.smulQ c (f k) = CommQAlg.smulQ c (g k)
          rw [ih]
        have hEq2 : CommQAlg.add (CommQAlg.neg (shift (deriv f) k)) (deriv f k) =
            CommQAlg.add (CommQAlg.neg (shift (deriv f) k)) (deriv g k) := by
          rw [CommQAlg.add_comm, hEq, CommQAlg.add_comm]
        exact CommQAlg.add_left_cancel hEq2
      have hinv := congrArg (CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (k + 1)))) hdk
      change CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (k + 1))) (CommQAlg.smulQ (RatQ.ofNat (k + 1)) (f (k + 1))) =
          CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (k + 1))) (CommQAlg.smulQ (RatQ.ofNat (k + 1)) (g (k + 1))) at hinv
      rw [← CommQAlg.mul_smulQ, ← CommQAlg.mul_smulQ, RatQ.ofNat_inv_mul (k + 1) (Nat.succ_pos k),
          CommQAlg.one_smulQ, CommQAlg.one_smulQ] at hinv
      exact hinv
  apply huniq (a + b) _ _ _ hP (hode (a + b))
  rw [mul_zero_at, oneSubInvPow_zero_at, oneSubInvPow_zero_at, oneSubInvPow_zero_at, CommQAlg.one_mul]

theorem oneSubInvPow_zero : Eqv (oneSubInvPow (R := R) 0) one := by
  have h := oneSub_mul_oneSubInvPow (R := R) 0
  -- Wait: directly evaluate `negBinomCoeff 0 k`!
  intro n
  cases n with
  | zero => exact oneSubInvPow_zero_at 0
  | succ k =>
    change CommQAlg.smulQ (negBinomCoeff 0 (k + 1)) CommQAlg.one = CommQAlg.zero
    have hz : negBinomCoeff 0 (k + 1) = 0 := by
      have hd := negBinomCoeff_deriv 0 k
      rw [RatQ.zero_mul] at hd
      have hinv := congrArg (fun z => RatQ.inv (RatQ.ofNat (k + 1)) * z) hd
      rw [← RatQ.mul_assoc, RatQ.ofNat_inv_mul (k + 1) (Nat.succ_pos k), RatQ.one_mul, RatQ.mul_zero] at hinv
      exact hinv
    rw [hz, CommQAlg.zero_smulQ]

theorem oneSubInvPow_one : Eqv (oneSubInvPow (R := R) 1) (fun _ => CommQAlg.one) := by
  have h : Eqv (mul (sub one X) (oneSubInvPow (R := R) 1)) one := by
    have h0 : (1 : RatQ) = 0 + 1 := (RatQ.zero_add 1).symm
    rw [h0]
    exact (oneSub_mul_oneSubInvPow 0).trans oneSubInvPow_zero
  intro n
  induction n with
  | zero => exact oneSubInvPow_zero_at 1
  | succ k ih =>
    have h1 : mul (sub one X) (oneSubInvPow (R := R) 1) (k + 1) =
        sub (oneSubInvPow 1) (shift (oneSubInvPow 1)) (k + 1) :=
      ((right_distrib one (neg X) (oneSubInvPow (R := R) 1)).trans
        (add_congr (one_mul _) ((neg_mul X _).trans (neg_congr (mul_X_eq_shift _))))) (k + 1)
    have h2 : mul (sub one X) (oneSubInvPow (R := R) 1) (k + 1) = CommQAlg.zero := h (k + 1)
    rw [h1] at h2
    change CommQAlg.add (oneSubInvPow (R := R) 1 (k + 1)) (CommQAlg.neg (oneSubInvPow 1 k)) = CommQAlg.zero at h2
    rw [ih] at h2
    calc
      oneSubInvPow (R := R) 1 (k + 1)
          = CommQAlg.add (oneSubInvPow 1 (k + 1)) CommQAlg.zero := (CommQAlg.add_zero _).symm
      _ = CommQAlg.add (oneSubInvPow 1 (k + 1)) (CommQAlg.add (CommQAlg.neg CommQAlg.one) CommQAlg.one) := by
            rw [CommQAlg.neg_add]
      _ = CommQAlg.add (CommQAlg.add (oneSubInvPow 1 (k + 1)) (CommQAlg.neg CommQAlg.one)) CommQAlg.one :=
            (CommQAlg.add_assoc _ _ _).symm
      _ = CommQAlg.add CommQAlg.zero CommQAlg.one := by rw [h2]
      _ = CommQAlg.one := CommQAlg.zero_add _

/-! #### Formal Composition `comp f g` (for `g 0 = 0`) -/

/-- Formal composition `(f ∘ g)_n = ∑_{j=0}^{n} f_j · [u^n](g^j)`. Requires `g 0 = 0`. -/
def comp (f g : FPS R) : FPS R := fun n =>
  CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (f j) (pow g j n))

theorem pow_vanishes_of_zero {g : FPS R} (hg : g 0 = CommQAlg.zero) (j : Nat) :
    VanishesBelow j (pow g j) := by
  have hg1 : VanishesBelow 1 g := fun n hn => by
    cases n with
    | zero => exact hg
    | succ k => exact False.elim (Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ hn))
  have h := vanishesBelow_pow hg1 j
  rwa [Nat.mul_one] at h

/-- When `g 0 = 0`, truncating `comp f g n` at any `N ≥ n + 1` yields the same sum. -/
theorem comp_eq_finSum_ge (f g : FPS R) (hg : g 0 = CommQAlg.zero) {n N : Nat} (hN : n + 1 ≤ N) :
    comp f g n = CommQAlg.finSum N (fun j => CommQAlg.mul (f j) (pow g j n)) := by
  have hsplit : N = (n + 1) + (N - (n + 1)) := (Nat.add_sub_of_le hN).symm
  rw [hsplit, CommQAlg.finSum_split]
  have hz : CommQAlg.finSum (N - (n + 1)) (fun k => CommQAlg.mul (f (n + 1 + k)) (pow g (n + 1 + k) n)) =
      CommQAlg.zero := by
    rw [CommQAlg.finSum_congr (fun k _ => by
      have hlt : n < n + 1 + k := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right (n + 1) k)
      rw [pow_vanishes_of_zero hg (n + 1 + k) n hlt, CommQAlg.mul_zero])]
    exact CommQAlg.finSum_zero_fn _
  rw [hz, CommQAlg.add_zero]
  rfl

theorem comp_zero_at (f g : FPS R) : comp f g 0 = f 0 := by
  change CommQAlg.finSum 1 (fun j => CommQAlg.mul (f j) (pow g j 0)) = f 0
  rw [CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]
  exact CommQAlg.mul_one (f 0)

theorem comp_congr {f₁ f₂ g₁ g₂ : FPS R} (hf : Eqv f₁ f₂) (hg : Eqv g₁ g₂) :
    Eqv (comp f₁ g₁) (comp f₂ g₂) := fun n => by
  apply CommQAlg.finSum_congr
  intro j _
  rw [hf j, pow_congr hg j n]

theorem comp_add (f₁ f₂ g : FPS R) : Eqv (comp (add f₁ f₂) g) (add (comp f₁ g) (comp f₂ g)) := fun n => by
  change CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (CommQAlg.add (f₁ j) (f₂ j)) (pow g j n)) =
      CommQAlg.add (CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (f₁ j) (pow g j n)))
                   (CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (f₂ j) (pow g j n)))
  rw [← CommQAlg.finSum_add]
  apply CommQAlg.finSum_congr
  intro j _
  exact CommQAlg.right_distrib _ _ _

theorem comp_smulQ (q : RatQ) (f g : FPS R) : Eqv (comp (smulQ q f) g) (smulQ q (comp f g)) := fun n => by
  change CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (CommQAlg.smulQ q (f j)) (pow g j n)) =
      CommQAlg.smulQ q (CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (f j) (pow g j n)))
  rw [← CommQAlg.finSum_smulQ]
  apply CommQAlg.finSum_congr
  intro j _
  exact CommQAlg.smulQ_mul_left _ _ _

theorem comp_const (c : R) (g : FPS R) : Eqv (comp (const c) g) (const c) := fun n => by
  change CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (const c j) (pow g j n)) = const c n
  rw [CommQAlg.finSum_single (Nat.zero_lt_succ n)]
  · cases n with
    | zero => exact CommQAlg.mul_one c
    | succ k => exact CommQAlg.mul_zero c
  · intro j _ hne
    cases j with
    | zero => exact False.elim (hne rfl)
    | succ _ => exact CommQAlg.zero_mul _

theorem comp_one (g : FPS R) : Eqv (comp one g) one := comp_const CommQAlg.one g

theorem comp_X_left (g : FPS R) (hg : g 0 = CommQAlg.zero) : Eqv (comp X g) g := fun n => by
  cases n with
  | zero => rw [comp_zero_at]; exact hg.symm
  | succ k =>
    change CommQAlg.finSum (k + 2) (fun j => CommQAlg.mul (X j) (pow g j (k + 1))) = g (k + 1)
    rw [CommQAlg.finSum_single (Nat.succ_lt_succ (Nat.zero_lt_succ k))]
    · change CommQAlg.mul CommQAlg.one (pow g 1 (k + 1)) = g (k + 1)
      rw [CommQAlg.one_mul, pow_one g (k + 1)]
    · intro j _ hne
      cases j with
      | zero => exact CommQAlg.zero_mul _
      | succ m =>
        cases m with
        | zero => exact False.elim (hne rfl)
        | succ _ => exact CommQAlg.zero_mul _

theorem pow_X_coeff (j n : Nat) :
    pow (X : FPS R) j n = if n = j then CommQAlg.one else CommQAlg.zero := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ k =>
      split
      · rename_i hc; exact False.elim (Nat.succ_ne_zero k hc)
      · rfl
  | succ m ih =>
    rw [pow_succ, mul_X_eq_shift (pow X m) n]
    cases n with
    | zero =>
      split
      · rename_i hc; exact False.elim (Nat.succ_ne_zero m hc.symm)
      · rfl
    | succ k =>
      change pow (X : FPS R) m k = if k + 1 = m + 1 then CommQAlg.one else CommQAlg.zero
      rw [ih k]
      by_cases hkm : k = m
      · subst hkm
        split
        · split
          · rfl
          · rename_i hc; exact False.elim (hc rfl)
        · rename_i hc; exact False.elim (hc rfl)
      · split
        · rename_i hc; exact False.elim (hkm hc)
        · split
          · rename_i hc; exact False.elim (hkm (Nat.succ.inj hc))
          · rfl

theorem comp_X_right (f : FPS R) : Eqv (comp f X) f := fun n => by
  change CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (f j) (pow X j n)) = f n
  rw [CommQAlg.finSum_single (Nat.lt_succ_self n)]
  · rw [pow_X_coeff]
    split
    · exact CommQAlg.mul_one _
    · rename_i hc; exact False.elim (hc rfl)
  · intro j _ hne
    rw [pow_X_coeff]
    split
    · rename_i hc; exact False.elim (hne hc.symm)
    · exact CommQAlg.mul_zero _

/-- Multiplicativity of formal composition: `(f₁ * f₂) ∘ g ≈ (f₁ ∘ g) * (f₂ ∘ g)`. -/
theorem comp_mul (f₁ f₂ g : FPS R) (hg : g 0 = CommQAlg.zero) :
    Eqv (comp (mul f₁ f₂) g) (mul (comp f₁ g) (comp f₂ g)) := fun n => by
  -- Expand RHS using `comp_eq_finSum_ge` at `N = n + 1`:
  have hR : mul (comp f₁ g) (comp f₂ g) n =
      CommQAlg.finSum (n + 1) (fun a =>
        CommQAlg.finSum (n + 1) (fun b =>
          CommQAlg.mul (CommQAlg.mul (f₁ a) (f₂ b)) (pow g (a + b) n))) := by
    change CommQAlg.finSum (n + 1) (fun i =>
        CommQAlg.mul (comp f₁ g i) (comp f₂ g (n - i))) = _
    have h1 : CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (comp f₁ g i) (comp f₂ g (n - i))) =
        CommQAlg.finSum (n + 1) (fun i =>
          CommQAlg.finSum (n + 1) (fun a =>
            CommQAlg.finSum (n + 1) (fun b =>
              CommQAlg.mul (CommQAlg.mul (f₁ a) (f₂ b))
                (CommQAlg.mul (pow g a i) (pow g b (n - i)))))) := by
      apply CommQAlg.finSum_congr
      intro i hi
      have hile : i ≤ n := Nat.le_of_lt_succ hi
      have hsuble : n - i ≤ n := Nat.sub_le n i
      rw [comp_eq_finSum_ge f₁ g hg (Nat.succ_le_succ hile),
          comp_eq_finSum_ge f₂ g hg (Nat.succ_le_succ hsuble)]
      rw [CommQAlg.finSum_mul]
      apply CommQAlg.finSum_congr
      intro a _
      rw [CommQAlg.mul_finSum]
      apply CommQAlg.finSum_congr
      intro b _
      -- `(f₁ a * g^a_i) * (f₂ b * g^b_{n-i}) = (f₁ a * f₂ b) * (g^a_i * g^b_{n-i})`
      calc
        CommQAlg.mul (CommQAlg.mul (f₁ a) (pow g a i)) (CommQAlg.mul (f₂ b) (pow g b (n - i)))
            = CommQAlg.mul (f₁ a) (CommQAlg.mul (pow g a i) (CommQAlg.mul (f₂ b) (pow g b (n - i)))) :=
              CommQAlg.mul_assoc _ _ _
        _ = CommQAlg.mul (f₁ a) (CommQAlg.mul (f₂ b) (CommQAlg.mul (pow g a i) (pow g b (n - i)))) := by
              rw [← CommQAlg.mul_assoc (pow g a i), CommQAlg.mul_comm (pow g a i) (f₂ b), CommQAlg.mul_assoc]
        _ = CommQAlg.mul (CommQAlg.mul (f₁ a) (f₂ b)) (CommQAlg.mul (pow g a i) (pow g b (n - i))) :=
              (CommQAlg.mul_assoc _ _ _).symm
    rw [h1, CommQAlg.finSum_swap]
    apply CommQAlg.finSum_congr
    intro a _
    rw [CommQAlg.finSum_swap]
    apply CommQAlg.finSum_congr
    intro b _
    rw [← CommQAlg.mul_finSum]
    exact congrArg (CommQAlg.mul (CommQAlg.mul (f₁ a) (f₂ b))) (pow_add g a b n).symm
  -- Expand LHS: `∑_{k=0}^{n} (∑_{a=0}^{k} f₁ a * f₂ (k - a)) * g^k_n`
  have hL : comp (mul f₁ f₂) g n =
      CommQAlg.finSum (n + 1) (fun a =>
        CommQAlg.finSum (n + 1) (fun b =>
          CommQAlg.mul (CommQAlg.mul (f₁ a) (f₂ b)) (pow g (a + b) n))) := by
    change CommQAlg.finSum (n + 1) (fun k =>
        CommQAlg.mul (CommQAlg.finSum (k + 1) (fun a => CommQAlg.mul (f₁ a) (f₂ (k - a)))) (pow g k n)) = _
    have h1 : CommQAlg.finSum (n + 1) (fun k =>
        CommQAlg.mul (CommQAlg.finSum (k + 1) (fun a => CommQAlg.mul (f₁ a) (f₂ (k - a)))) (pow g k n)) =
        CommQAlg.finSum (n + 1) (fun k =>
          CommQAlg.finSum (k + 1) (fun a => CommQAlg.mul (CommQAlg.mul (f₁ a) (f₂ (k - a))) (pow g k n))) := by
      apply CommQAlg.finSum_congr
      intro k _
      exact CommQAlg.finSum_mul _ _ _
    rw [h1]
    have htri := finSum_tri_swap (R := R) n (fun a b _ => CommQAlg.mul (CommQAlg.mul (f₁ a) (f₂ b)) (pow g (a + b) n))
    have htriL : CommQAlg.finSum (n + 1) (fun k =>
        CommQAlg.finSum (k + 1) (fun a => CommQAlg.mul (CommQAlg.mul (f₁ a) (f₂ (k - a))) (pow g k n))) =
        CommQAlg.finSum (n + 1) (fun k =>
          CommQAlg.finSum (k + 1) (fun a => CommQAlg.mul (CommQAlg.mul (f₁ a) (f₂ (k - a))) (pow g (a + (k - a)) n))) := by
      apply CommQAlg.finSum_congr
      intro k _
      apply CommQAlg.finSum_congr
      intro a ha
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ ha)]
    rw [htriL, htri]
    apply CommQAlg.finSum_congr
    intro a ha
    have hale : a ≤ n := Nat.le_of_lt_succ ha
    have hsplit : n + 1 = ((n - a) + 1) + a := by
      rw [Nat.add_comm (n - a) 1, Nat.add_assoc, Nat.add_comm (n - a) a, Nat.add_sub_of_le hale, Nat.add_comm]
    rw [hsplit, CommQAlg.finSum_split ((n - a) + 1) a]
    have hz : CommQAlg.finSum a (fun j =>
        CommQAlg.mul (CommQAlg.mul (f₁ a) (f₂ ((n - a) + 1 + j))) (pow g (a + ((n - a) + 1 + j)) n)) = CommQAlg.zero := by
      rw [CommQAlg.finSum_congr (fun j _ => by
        have hlt : n < a + ((n - a) + 1 + j) := by
          have heq : a + ((n - a) + 1 + j) = (n + 1) + j := by
            calc
              a + ((n - a) + 1 + j) = (a + (n - a)) + (1 + j) := by
                simp only [Nat.add_assoc]
              _ = n + (1 + j) := by rw [Nat.add_sub_of_le hale]
              _ = (n + 1) + j := (Nat.add_assoc n 1 j).symm
          rw [heq]
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right (n + 1) j)
        rw [pow_vanishes_of_zero hg _ n hlt, CommQAlg.mul_zero])]
      exact CommQAlg.finSum_zero_fn a
    rw [hz, CommQAlg.add_zero]
  rw [hL, hR]

theorem comp_pow (f g : FPS R) (hg : g 0 = CommQAlg.zero) (m : Nat) :
    Eqv (comp (pow f m) g) (pow (comp f g) m) := by
  induction m with
  | zero => exact comp_one g
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (comp_mul f (pow f m) g hg).trans (mul_congr (Eqv.refl _) ih)

/-- Associativity of formal composition: `(f ∘ g) ∘ h ≈ f ∘ (g ∘ h)` when `g 0 = h 0 = 0`. -/
theorem comp_assoc (f g h : FPS R) (hg : g 0 = CommQAlg.zero) (hh : h 0 = CommQAlg.zero) :
    Eqv (comp (comp f g) h) (comp f (comp g h)) := fun n => by
  change CommQAlg.finSum (n + 1) (fun k => CommQAlg.mul (comp f g k) (pow h k n)) =
      CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (f j) (pow (comp g h) j n))
  have h1 : CommQAlg.finSum (n + 1) (fun k => CommQAlg.mul (comp f g k) (pow h k n)) =
      CommQAlg.finSum (n + 1) (fun k =>
        CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (f j) (CommQAlg.mul (pow g j k) (pow h k n)))) := by
    apply CommQAlg.finSum_congr
    intro k hk
    rw [comp_eq_finSum_ge f g hg (Nat.succ_le_succ (Nat.le_of_lt_succ hk)), CommQAlg.finSum_mul]
    apply CommQAlg.finSum_congr
    intro j _
    exact CommQAlg.mul_assoc _ _ _
  rw [h1, CommQAlg.finSum_swap]
  apply CommQAlg.finSum_congr
  intro j _
  rw [← CommQAlg.mul_finSum]
  exact congrArg (CommQAlg.mul (f j)) (comp_pow g h hh j n)

/-- Chain rule for formal power series: `(f ∘ g)' ≈ (f' ∘ g) * g'`. -/
theorem deriv_comp (f g : FPS R) (hg : g 0 = CommQAlg.zero) :
    Eqv (deriv (comp f g)) (mul (comp (deriv f) g) (deriv g)) := fun n => by
  change CommQAlg.smulQ (RatQ.ofNat (n + 1)) (comp f g (n + 1)) =
      mul (comp (deriv f) g) (deriv g) n
  have hL : CommQAlg.smulQ (RatQ.ofNat (n + 1)) (comp f g (n + 1)) =
      CommQAlg.finSum (n + 2) (fun j => CommQAlg.mul (f j) (deriv (pow g j) n)) := by
    change CommQAlg.smulQ (RatQ.ofNat (n + 1))
        (CommQAlg.finSum (n + 2) (fun j => CommQAlg.mul (f j) (pow g j (n + 1)))) = _
    rw [← CommQAlg.finSum_smulQ]
    apply CommQAlg.finSum_congr
    intro j _
    exact (CommQAlg.smulQ_mul_right _ _ _).symm
  rw [hL]
  -- Split off `j = 0` (whose derivative is `0`)
  have hsp := CommQAlg.finSum_split (R := R) 1 (n + 1) (fun j => CommQAlg.mul (f j) (deriv (pow g j) n))
  have h1 : 1 + (n + 1) = n + 2 := Nat.add_comm 1 (n + 1)
  rw [h1] at hsp
  rw [hsp, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]
  have hz : CommQAlg.mul (f 0) (deriv (pow g 0) n) = CommQAlg.zero := by
    rw [pow_zero, deriv_one n]
    exact CommQAlg.mul_zero _
  rw [hz, CommQAlg.zero_add]
  have hsum : CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (f (1 + j)) (deriv (pow g (1 + j)) n)) =
      CommQAlg.finSum (n + 1) (fun j =>
        CommQAlg.mul (deriv f j) (mul (pow g j) (deriv g) n)) := by
    apply CommQAlg.finSum_congr
    intro j _
    have hj : 1 + j = j + 1 := Nat.add_comm 1 j
    rw [hj, deriv_pow g j n]
    change CommQAlg.mul (f (j + 1)) (CommQAlg.smulQ (RatQ.ofNat (j + 1)) (mul (pow g j) (deriv g) n)) =
        CommQAlg.mul (CommQAlg.smulQ (RatQ.ofNat (j + 1)) (f (j + 1))) (mul (pow g j) (deriv g) n)
    rw [CommQAlg.smulQ_mul_right, CommQAlg.smulQ_mul_left]
  rw [hsum]
  -- Expand RHS and swap finite sums!
  have hR : mul (comp (deriv f) g) (deriv g) n =
      CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (deriv f j) (mul (pow g j) (deriv g) n)) := by
    change CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (comp (deriv f) g i) (deriv g (n - i))) = _
    have hR1 : CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (comp (deriv f) g i) (deriv g (n - i))) =
        CommQAlg.finSum (n + 1) (fun i =>
          CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (deriv f j) (CommQAlg.mul (pow g j i) (deriv g (n - i))))) := by
      apply CommQAlg.finSum_congr
      intro i hi
      rw [comp_eq_finSum_ge (deriv f) g hg (Nat.succ_le_succ (Nat.le_of_lt_succ hi)), CommQAlg.finSum_mul]
      apply CommQAlg.finSum_congr
      intro j _
      exact CommQAlg.mul_assoc _ _ _
    rw [hR1, CommQAlg.finSum_swap]
    apply CommQAlg.finSum_congr
    intro j _
    rw [← CommQAlg.mul_finSum]
    rfl
  rw [hR]

/-! #### Formal Logarithm, Exponential, and Arbitrary Ring-Parameter Power `f^t` -/

/-- Formal logarithm `log f` for `f 0 = 1`, defined via `(log f)' = f' · f⁻¹` and `(log f)_0 = 0`. -/
def logFPS (f : FPS R) : FPS R := fun n =>
  match n with
  | 0 => CommQAlg.zero
  | k + 1 => CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (k + 1))) (mul (deriv f) (invUnit f) k)

theorem logFPS_zero_at (f : FPS R) : logFPS f 0 = CommQAlg.zero := rfl

theorem deriv_logFPS (f : FPS R) : Eqv (deriv (logFPS f)) (mul (deriv f) (invUnit f)) := fun k => by
  change CommQAlg.smulQ (RatQ.ofNat (k + 1))
      (CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (k + 1))) (mul (deriv f) (invUnit f) k)) =
    mul (deriv f) (invUnit f) k
  rw [← CommQAlg.mul_smulQ, RatQ.ofNat_mul_inv (k + 1) (Nat.succ_pos k), CommQAlg.one_smulQ]

theorem logFPS_congr {f g : FPS R} (h : Eqv f g) (hf : f 0 = CommQAlg.one) :
    Eqv (logFPS f) (logFPS g) := by
  have hg : g 0 = CommQAlg.one := (h 0).symm.trans hf
  have hinv : Eqv (invUnit f) (invUnit g) := by
    apply eqv_of_unit_mul_eqv hf
    exact (mul_invUnit f hf).trans ((mul_invUnit g hg).symm.trans (mul_congr h.symm (Eqv.refl _)))
  apply eqv_of_deriv_eqv (by rfl)
  exact (deriv_logFPS f).trans ((mul_congr (deriv_congr h) hinv).trans (deriv_logFPS g).symm)

theorem logFPS_one : Eqv (logFPS (one : FPS R)) zero := by
  apply eqv_of_deriv_eqv (by rfl)
  exact (deriv_logFPS one).trans ((mul_congr deriv_one (Eqv.refl _)).trans ((zero_mul _).trans deriv_zero.symm))

theorem logFPS_mul (f g : FPS R) (hf : f 0 = CommQAlg.one) (hg : g 0 = CommQAlg.one) :
    Eqv (logFPS (mul f g)) (add (logFPS f) (logFPS g)) := by
  have hfg0 : mul f g 0 = CommQAlg.one := by rw [mul_zero_at, hf, hg, CommQAlg.one_mul]
  have hinv_fg : Eqv (invUnit (mul f g)) (mul (invUnit f) (invUnit g)) := by
    apply eqv_of_unit_mul_eqv hfg0
    refine (mul_invUnit (mul f g) hfg0).trans ?_
    have hprod : Eqv (mul (mul f g) (mul (invUnit f) (invUnit g))) one :=
      (mul_assoc f g _).trans
        ((mul_congr (Eqv.refl f) (mul_left_comm g (invUnit f) (invUnit g))).trans
          ((mul_assoc f (invUnit f) (mul g (invUnit g))).symm.trans
            ((mul_congr (mul_invUnit f hf) (mul_invUnit g hg)).trans (one_mul one))))
    exact hprod.symm
  apply eqv_of_deriv_eqv
  · change CommQAlg.zero = CommQAlg.add CommQAlg.zero CommQAlg.zero
    exact (CommQAlg.zero_add CommQAlg.zero).symm
  · refine (deriv_logFPS (mul f g)).trans ?_
    refine (mul_congr (deriv_mul f g) hinv_fg).trans ?_
    refine (right_distrib _ _ _).trans ?_
    refine (add_congr ?_ ?_).trans (deriv_add (logFPS f) (logFPS g)).symm
    · -- `(f' * g) * (f⁻¹ * g⁻¹) ≈ f' * f⁻¹ ≈ (log f)'`
      have h1 : Eqv (mul (mul (deriv f) g) (mul (invUnit f) (invUnit g)))
          (mul (mul (deriv f) (invUnit f)) (mul g (invUnit g))) :=
        (mul_assoc (deriv f) g _).trans
          ((mul_congr (Eqv.refl _) (mul_left_comm g (invUnit f) (invUnit g))).trans
            (mul_assoc (deriv f) (invUnit f) (mul g (invUnit g))).symm)
      exact (h1.trans ((mul_congr (Eqv.refl _) (mul_invUnit g hg)).trans (mul_one _))).trans (deriv_logFPS f).symm
    · -- `(f * g') * (f⁻¹ * g⁻¹) ≈ g' * g⁻¹ ≈ (log g)'`
      have h1 : Eqv (mul (mul f (deriv g)) (mul (invUnit f) (invUnit g)))
          (mul (mul f (invUnit f)) (mul (deriv g) (invUnit g))) :=
        (mul_assoc f (deriv g) _).trans
          ((mul_congr (Eqv.refl _) (mul_left_comm (deriv g) (invUnit f) (invUnit g))).trans
            (mul_assoc f (invUnit f) (mul (deriv g) (invUnit g))).symm)
      exact (h1.trans ((mul_congr (mul_invUnit f hf) (Eqv.refl _)).trans (one_mul _))).trans (deriv_logFPS g).symm

theorem logFPS_comp (f g : FPS R) (hf : f 0 = CommQAlg.one) (hg : g 0 = CommQAlg.zero) :
    Eqv (logFPS (comp f g)) (comp (logFPS f) g) := by
  have hfg0 : comp f g 0 = CommQAlg.one := by rw [comp_zero_at]; exact hf
  have hinv : Eqv (invUnit (comp f g)) (comp (invUnit f) g) := by
    apply eqv_of_unit_mul_eqv hfg0
    exact (mul_invUnit (comp f g) hfg0).trans
      (((comp_mul f (invUnit f) g hg).symm.trans (comp_congr (mul_invUnit f hf) (Eqv.refl g))).trans (comp_one g)).symm
  apply eqv_of_deriv_eqv
  · rw [logFPS_zero_at, comp_zero_at, logFPS_zero_at]
  · refine (deriv_logFPS (comp f g)).trans ?_
    refine (mul_congr (deriv_comp f g hg) hinv).trans ?_
    have hre : Eqv (mul (mul (comp (deriv f) g) (deriv g)) (comp (invUnit f) g))
        (mul (mul (comp (deriv f) g) (comp (invUnit f) g)) (deriv g)) :=
      (mul_assoc _ _ _).trans ((mul_congr (Eqv.refl _) (mul_comm _ _)).trans (mul_assoc _ _ _).symm)
    refine hre.trans ?_
    refine (mul_congr ((comp_mul (deriv f) (invUnit f) g hg).symm.trans
      (comp_congr (deriv_logFPS f).symm (Eqv.refl g))) (Eqv.refl _)).trans ?_
    exact (deriv_comp (logFPS f) g hg).symm

private def expFPSPrefix (f : FPS R) : Nat → FPS R
  | 0 => fun _ => CommQAlg.one
  | k + 1 =>
    let prev := expFPSPrefix f k
    let next := CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (k + 1)))
      (CommQAlg.finSum (k + 1) (fun i => CommQAlg.mul (deriv f i) (prev (k - i))))
    fun m => if m = k + 1 then next else prev m

/-- Structurally recursive formal exponential `exp f` defined via `(exp f)_0 = 1`, `(exp f)' = f' · exp f`. -/
def expFPS (f : FPS R) (n : Nat) : R := expFPSPrefix f n n

theorem expFPS_zero_at (f : FPS R) : expFPS f 0 = CommQAlg.one := rfl

private theorem expFPSPrefix_eq_of_le (f : FPS R) {m n : Nat} (h : m ≤ n) :
    expFPSPrefix f n m = expFPS f m := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm; rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · have hle : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmk)
      change (if m = k + 1 then _ else expFPSPrefix f k m) = expFPS f m
      split
      · rename_i hc; exact False.elim (hmk hc)
      · exact ih hle

theorem expFPS_succ (f : FPS R) (k : Nat) :
    expFPS f (k + 1) =
      CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (k + 1)))
        (CommQAlg.finSum (k + 1) (fun i => CommQAlg.mul (deriv f i) (expFPS f (k - i)))) := by
  change (if k + 1 = k + 1 then
      CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (k + 1)))
        (CommQAlg.finSum (k + 1) (fun i => CommQAlg.mul (deriv f i) (expFPSPrefix f k (k - i))))
    else expFPSPrefix f k (k + 1)) = _
  split
  · apply congrArg (CommQAlg.smulQ _)
    apply CommQAlg.finSum_congr
    intro i _
    rw [expFPSPrefix_eq_of_le f (Nat.sub_le k i)]
  · rename_i hne; exact False.elim (hne rfl)

theorem deriv_expFPS (f : FPS R) : Eqv (deriv (expFPS f)) (mul (deriv f) (expFPS f)) := fun k => by
  change CommQAlg.smulQ (RatQ.ofNat (k + 1)) (expFPS f (k + 1)) =
      CommQAlg.finSum (k + 1) (fun i => CommQAlg.mul (deriv f i) (expFPS f (k - i)))
  rw [expFPS_succ f k, ← CommQAlg.mul_smulQ, RatQ.ofNat_mul_inv (k + 1) (Nat.succ_pos k), CommQAlg.one_smulQ]

/-- Uniqueness of the linear first-order formal ODE `y' ≈ h * y` given `y 0`. -/
theorem ode_linear_unique {h y₁ y₂ : FPS R}
    (h0 : y₁ 0 = y₂ 0)
    (hy₁ : Eqv (deriv y₁) (mul h y₁))
    (hy₂ : Eqv (deriv y₂) (mul h y₂)) : Eqv y₁ y₂ := by
  -- Strong induction on `n` via `∀ m, m ≤ n → y₁ m = y₂ m`
  have hstrong : ∀ n m, m ≤ n → y₁ m = y₂ m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      rw [hm0]; exact h0
    | succ k ih =>
      intro m hm
      cases m with
      | zero => exact h0
      | succ j =>
        have hjk : j ≤ k := Nat.le_of_succ_le_succ hm
        have hdj : deriv y₁ j = deriv y₂ j := by
          rw [hy₁ j, hy₂ j]
          apply CommQAlg.finSum_congr
          intro i hi
          have hsub : j - i ≤ k := Nat.le_trans (Nat.sub_le j i) hjk
          rw [ih (j - i) hsub]
        have hinv := congrArg (CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (j + 1)))) hdj
        change CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (j + 1))) (CommQAlg.smulQ (RatQ.ofNat (j + 1)) (y₁ (j + 1))) =
            CommQAlg.smulQ (RatQ.inv (RatQ.ofNat (j + 1))) (CommQAlg.smulQ (RatQ.ofNat (j + 1)) (y₂ (j + 1))) at hinv
        rw [← CommQAlg.mul_smulQ, ← CommQAlg.mul_smulQ,
            RatQ.ofNat_inv_mul (j + 1) (Nat.succ_pos j),
            CommQAlg.one_smulQ, CommQAlg.one_smulQ] at hinv
        exact hinv
  intro n
  exact hstrong n n (Nat.le_refl n)

theorem expFPS_congr {f g : FPS R} (h : Eqv f g) : Eqv (expFPS f) (expFPS g) :=
  ode_linear_unique rfl (deriv_expFPS f) ((deriv_expFPS g).trans (mul_congr (deriv_congr h.symm) (Eqv.refl _)))

theorem expFPS_zero : Eqv (expFPS (zero : FPS R)) one :=
  ode_linear_unique rfl (deriv_expFPS zero)
    (deriv_one.trans ((zero_mul one).symm.trans (mul_congr deriv_zero.symm (Eqv.refl one))))

theorem expFPS_add (f g : FPS R) : Eqv (expFPS (add f g)) (mul (expFPS f) (expFPS g)) := by
  apply ode_linear_unique (h := deriv (add f g))
  · rw [expFPS_zero_at, mul_zero_at, expFPS_zero_at, expFPS_zero_at, CommQAlg.one_mul]
  · exact deriv_expFPS (add f g)
  · refine (deriv_mul (expFPS f) (expFPS g)).trans ?_
    refine (add_congr (mul_congr (deriv_expFPS f) (Eqv.refl _)) (mul_congr (Eqv.refl _) (deriv_expFPS g))).trans ?_
    refine (add_congr (mul_assoc _ _ _) (mul_left_comm (expFPS f) (deriv g) (expFPS g))).trans ?_
    exact (right_distrib _ _ _).symm.trans (mul_congr (deriv_add f g).symm (Eqv.refl _))

theorem expFPS_logFPS (f : FPS R) (hf : f 0 = CommQAlg.one) : Eqv (expFPS (logFPS f)) f := by
  apply ode_linear_unique (h := deriv (logFPS f))
  · exact hf.symm
  · exact deriv_expFPS (logFPS f)
  · have h : Eqv (mul (deriv (logFPS f)) f) (deriv f) :=
      (mul_congr (deriv_logFPS f) (Eqv.refl f)).trans
        ((mul_assoc _ _ _).trans ((mul_congr (Eqv.refl _) (invUnit_mul f hf)).trans (mul_one _)))
    exact h.symm

theorem logFPS_expFPS (f : FPS R) (hf : f 0 = CommQAlg.zero) : Eqv (logFPS (expFPS f)) f := by
  apply eqv_of_deriv_eqv
  · exact hf.symm
  · refine (deriv_logFPS (expFPS f)).trans ?_
    refine (mul_congr (deriv_expFPS f) (Eqv.refl _)).trans ?_
    exact (mul_assoc _ _ _).trans ((mul_congr (Eqv.refl _) (mul_invUnit (expFPS f) rfl)).trans (mul_one _))

theorem expFPS_comp (f g : FPS R) (hg : g 0 = CommQAlg.zero) :
    Eqv (expFPS (comp f g)) (comp (expFPS f) g) := by
  apply ode_linear_unique (h := deriv (comp f g))
  · rw [expFPS_zero_at, comp_zero_at, expFPS_zero_at]
  · exact deriv_expFPS (comp f g)
  · refine (deriv_comp (expFPS f) g hg).trans ?_
    refine (mul_congr ((comp_congr (deriv_expFPS f) (Eqv.refl g)).trans
      (comp_mul (deriv f) (expFPS f) g hg)) (Eqv.refl _)).trans ?_
    refine ((mul_assoc _ _ _).trans
      ((mul_congr (Eqv.refl _) (mul_comm _ _)).trans (mul_assoc _ _ _).symm)).trans ?_
    exact mul_congr (deriv_comp f g hg).symm (Eqv.refl _)

/-- Arbitrary base-ring-parameter power `f^t := exp(t · log f)` for `f 0 = 1`, `t : R`. -/
def rpowBase (t : R) (f : FPS R) : FPS R := expFPS (smulR t (logFPS f))

/-- Rational power `f^r := exp(r · log f)` for `f 0 = 1`, `r : RatQ`. -/
def rpowFPS (r : RatQ) (f : FPS R) : FPS R := expFPS (smulQ r (logFPS f))

theorem rpowBase_zero_at (t : R) (f : FPS R) : rpowBase t f 0 = CommQAlg.one := rfl
theorem rpowFPS_zero_at (r : RatQ) (f : FPS R) : rpowFPS r f 0 = CommQAlg.one := rfl

theorem rpowBase_smulQ (r : RatQ) (f : FPS R) :
    Eqv (rpowBase (CommQAlg.smulQ r CommQAlg.one) f) (rpowFPS r f) := by
  apply expFPS_congr
  intro n
  change CommQAlg.mul (CommQAlg.smulQ r CommQAlg.one) (logFPS f n) = CommQAlg.smulQ r (logFPS f n)
  rw [CommQAlg.smulQ_mul_left, CommQAlg.one_mul]

theorem rpowBase_congr (t : R) {f g : FPS R} (h : Eqv f g) (hf : f 0 = CommQAlg.one) :
    Eqv (rpowBase t f) (rpowBase t g) :=
  expFPS_congr (smulR_congr t (logFPS_congr h hf))

theorem rpowFPS_congr (r : RatQ) {f g : FPS R} (h : Eqv f g) (hf : f 0 = CommQAlg.one) :
    Eqv (rpowFPS r f) (rpowFPS r g) :=
  expFPS_congr (smulQ_congr r (logFPS_congr h hf))

theorem rpowBase_zero (f : FPS R) : Eqv (rpowBase CommQAlg.zero f) one :=
  (expFPS_congr (fun n => CommQAlg.zero_mul (logFPS f n))).trans expFPS_zero

theorem rpowBase_one (f : FPS R) (hf : f 0 = CommQAlg.one) : Eqv (rpowBase CommQAlg.one f) f :=
  (expFPS_congr (fun n => CommQAlg.one_mul (logFPS f n))).trans (expFPS_logFPS f hf)

theorem rpowBase_add (s t : R) (f : FPS R) :
    Eqv (rpowBase (CommQAlg.add s t) f) (mul (rpowBase s f) (rpowBase t f)) :=
  (expFPS_congr (fun n => CommQAlg.right_distrib s t (logFPS f n))).trans (expFPS_add _ _)

theorem rpowBase_mul_exp (s t : R) (f : FPS R) :
    Eqv (rpowBase s (rpowBase t f)) (rpowBase (CommQAlg.mul s t) f) := by
  have hlog : Eqv (logFPS (rpowBase t f)) (smulR t (logFPS f)) :=
    logFPS_expFPS _ (by change CommQAlg.mul t CommQAlg.zero = CommQAlg.zero; exact CommQAlg.mul_zero t)
  exact expFPS_congr ((smulR_congr s hlog).trans (fun n => (CommQAlg.mul_assoc s t (logFPS f n)).symm))

theorem rpowBase_mul_base (t : R) (f g : FPS R) (hf : f 0 = CommQAlg.one) (hg : g 0 = CommQAlg.one) :
    Eqv (rpowBase t (mul f g)) (mul (rpowBase t f) (rpowBase t g)) := by
  have h1 : Eqv (smulR t (logFPS (mul f g))) (add (smulR t (logFPS f)) (smulR t (logFPS g))) :=
    (smulR_congr t (logFPS_mul f g hf hg)).trans (fun n => CommQAlg.left_distrib t _ _)
  exact (expFPS_congr h1).trans (expFPS_add _ _)

theorem rpowBase_comp (t : R) (f g : FPS R) (hf : f 0 = CommQAlg.one) (hg : g 0 = CommQAlg.zero) :
    Eqv (rpowBase t (comp f g)) (comp (rpowBase t f) g) := by
  have h1 : Eqv (smulR t (logFPS (comp f g))) (comp (smulR t (logFPS f)) g) := by
    refine (smulR_congr t (logFPS_comp f g hf hg)).trans ?_
    intro n
    change CommQAlg.mul t (CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (logFPS f j) (pow g j n))) =
        CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (CommQAlg.mul t (logFPS f j)) (pow g j n))
    rw [CommQAlg.mul_finSum]
    apply CommQAlg.finSum_congr
    intro j _
    exact (CommQAlg.mul_assoc _ _ _).symm
  exact (expFPS_congr h1).trans (expFPS_comp _ g hg)

theorem rpowFPS_zero (f : FPS R) : Eqv (rpowFPS 0 f) one :=
  (expFPS_congr (fun n => CommQAlg.zero_smulQ (logFPS f n))).trans expFPS_zero

theorem rpowFPS_one (f : FPS R) (hf : f 0 = CommQAlg.one) : Eqv (rpowFPS 1 f) f :=
  (expFPS_congr (fun n => CommQAlg.one_smulQ (logFPS f n))).trans (expFPS_logFPS f hf)

theorem rpowFPS_add (r s : RatQ) (f : FPS R) :
    Eqv (rpowFPS (r + s) f) (mul (rpowFPS r f) (rpowFPS s f)) :=
  (expFPS_congr (fun n => CommQAlg.add_smulQ r s (logFPS f n))).trans (expFPS_add _ _)

theorem rpowFPS_mul_exp (r s : RatQ) (f : FPS R) :
    Eqv (rpowFPS r (rpowFPS s f)) (rpowFPS (r * s) f) := by
  have hlog : Eqv (logFPS (rpowFPS s f)) (smulQ s (logFPS f)) :=
    logFPS_expFPS _ (by change CommQAlg.smulQ s CommQAlg.zero = CommQAlg.zero; exact CommQAlg.smulQ_zero s)
  exact expFPS_congr ((smulQ_congr r hlog).trans (fun n => (CommQAlg.mul_smulQ r s (logFPS f n)).symm))

theorem rpowFPS_nat (f : FPS R) (hf : f 0 = CommQAlg.one) (m : Nat) :
    Eqv (rpowFPS (RatQ.ofNat m) f) (pow f m) := by
  induction m with
  | zero => exact rpowFPS_zero f
  | succ k ih =>
    have hk : RatQ.ofNat (k + 1) = 1 + RatQ.ofNat k := by
      rw [Nat.add_comm]; exact RatQ.ofNat_add 1 k
    rw [hk, pow_succ]
    exact (rpowFPS_add 1 (RatQ.ofNat k) f).trans (mul_congr (rpowFPS_one f hf) ih)

theorem rpowFPS_neg_cancel (r : RatQ) (f : FPS R) :
    Eqv (mul (rpowFPS r f) (rpowFPS (-r) f)) one :=
  ((rpowFPS_add r (-r) f).symm.trans (by rw [RatQ.add_neg_cancel]; exact rpowFPS_zero f))

theorem rpowFPS_neg_one (f : FPS R) (hf : f 0 = CommQAlg.one) :
    Eqv (rpowFPS (-1) f) (invUnit f) := by
  apply eqv_of_unit_mul_eqv hf
  exact ((mul_congr (rpowFPS_one f hf).symm (Eqv.refl _)).trans (rpowFPS_neg_cancel 1 f)).trans (mul_invUnit f hf).symm

theorem rpowFPS_comp (r : RatQ) (f g : FPS R) (hf : f 0 = CommQAlg.one) (hg : g 0 = CommQAlg.zero) :
    Eqv (rpowFPS r (comp f g)) (comp (rpowFPS r f) g) :=
  (expFPS_congr ((smulQ_congr r (logFPS_comp f g hf hg)).trans (comp_smulQ r (logFPS f) g).symm)).trans
    (expFPS_comp _ g hg)

theorem deriv_rpowFPS (r : RatQ) (f : FPS R) :
    Eqv (deriv (rpowFPS r f)) (smulQ r (mul (mul (deriv f) (invUnit f)) (rpowFPS r f))) :=
  (deriv_expFPS _).trans ((mul_congr ((deriv_smulQ r _).trans (smulQ_congr r (deriv_logFPS f))) (Eqv.refl _)).trans
    (smulQ_mul_left r _ _))

/-- Exact bridge: `((1 - u)^{-1})^a ≈ (1 - u)^{-a}` for all `a ∈ ℚ`. -/
theorem rpowFPS_oneSubInv_eq (a : RatQ) :
    Eqv (rpowFPS a (oneSubInvPow (R := R) 1)) (oneSubInvPow a) := by
  have h10 : oneSubInvPow (R := R) 1 0 = CommQAlg.one := oneSubInvPow_zero_at 1
  have hinv1 : Eqv (invUnit (oneSubInvPow (R := R) 1)) (sub one X) := by
    apply eqv_of_unit_mul_eqv h10
    have h0 : (1 : RatQ) = 0 + 1 := (RatQ.zero_add 1).symm
    have hm : Eqv (mul (sub one X) (oneSubInvPow (R := R) 1)) one := by
      rw [h0]; exact (oneSub_mul_oneSubInvPow 0).trans oneSubInvPow_zero
    exact (mul_invUnit _ h10).trans (hm.symm.trans (mul_comm _ _))
  have hlog1 : Eqv (deriv (logFPS (oneSubInvPow (R := R) 1))) (oneSubInvPow 1) := by
    refine (deriv_logFPS _).trans ?_
    refine (mul_congr (deriv_oneSubInvPow 1) hinv1).trans ?_
    refine (smulQ_mul_left 1 _ _).trans ?_
    have hsm1 : ∀ h : FPS R, Eqv (smulQ 1 h) h := fun h n => CommQAlg.one_smulQ (h n)
    exact (hsm1 _).trans ((mul_comm _ _).trans (oneSub_mul_oneSubInvPow 1))
  apply ode_linear_unique (h := smulQ a (oneSubInvPow 1))
  · rw [rpowFPS_zero_at, oneSubInvPow_zero_at]
  · exact (deriv_expFPS _).trans (mul_congr ((deriv_smulQ a _).trans (smulQ_congr a hlog1)) (Eqv.refl _))
  · exact (deriv_oneSubInvPow a).trans
      ((smulQ_congr a (by rw [RatQ.add_comm a 1]; exact (oneSubInvPow_add 1 a).symm)).trans
        (smulQ_mul_left a (oneSubInvPow 1) (oneSubInvPow a)).symm)

/-- Power of `oneSubInvPow`: `(1-u)^{-a} = ((1-u)^{-1})^a` satisfies `((1-u)^{-1})' = (1-u)^{-2}` etc. -/
theorem rpowFPS_oneSub_neg (a : RatQ) :
    Eqv (rpowFPS (-a) (sub one X)) (oneSubInvPow (R := R) a) := by
  have hsub0 : (sub (one : FPS R) X) 0 = CommQAlg.one := by
    change CommQAlg.add CommQAlg.one (CommQAlg.neg CommQAlg.zero) = CommQAlg.one
    rw [CommQAlg.neg_eq_smulQ, CommQAlg.smulQ_zero, CommQAlg.add_zero]
  have hprod : Eqv (mul (sub one X) (oneSubInvPow (R := R) 1)) one := by
    have h0 : (1 : RatQ) = 0 + 1 := (RatQ.zero_add 1).symm
    rw [h0]; exact (oneSub_mul_oneSubInvPow 0).trans oneSubInvPow_zero
  have hlog : Eqv (add (logFPS (sub one X)) (logFPS (oneSubInvPow (R := R) 1))) zero :=
    ((logFPS_mul _ _ hsub0 (oneSubInvPow_zero_at 1)).symm.trans
      (logFPS_congr hprod (by rw [mul_zero_at, hsub0, oneSubInvPow_zero_at, CommQAlg.one_mul]))).trans logFPS_one
  have hlog_neg : Eqv (logFPS (sub one X)) (neg (logFPS (oneSubInvPow (R := R) 1))) := by
    intro n
    have hn := hlog n
    change CommQAlg.add (logFPS (sub one X) n) (logFPS (oneSubInvPow 1) n) = CommQAlg.zero at hn
    calc
      logFPS (sub one X) n
          = CommQAlg.add (logFPS (sub one X) n) CommQAlg.zero := (CommQAlg.add_zero _).symm
      _ = CommQAlg.add (logFPS (sub one X) n) (CommQAlg.add (logFPS (oneSubInvPow 1) n) (CommQAlg.neg (logFPS (oneSubInvPow 1) n))) := by
            rw [CommQAlg.add_neg]
      _ = CommQAlg.add (CommQAlg.add (logFPS (sub one X) n) (logFPS (oneSubInvPow 1) n)) (CommQAlg.neg (logFPS (oneSubInvPow 1) n)) :=
            (CommQAlg.add_assoc _ _ _).symm
      _ = CommQAlg.add CommQAlg.zero (CommQAlg.neg (logFPS (oneSubInvPow 1) n)) := by rw [hn]
      _ = CommQAlg.neg (logFPS (oneSubInvPow 1) n) := CommQAlg.zero_add _
  have hsmul : Eqv (smulQ (-a) (logFPS (sub one X))) (smulQ a (logFPS (oneSubInvPow (R := R) 1))) := by
    refine (smulQ_congr (-a) hlog_neg).trans ?_
    intro n
    change CommQAlg.smulQ (-a) (CommQAlg.neg (logFPS (oneSubInvPow 1) n)) =
        CommQAlg.smulQ a (logFPS (oneSubInvPow 1) n)
    rw [CommQAlg.neg_eq_smulQ, ← CommQAlg.mul_smulQ, RatQ.neg_mul, RatQ.mul_neg, RatQ.mul_one, RatQ.neg_neg]
  exact (expFPS_congr hsmul).trans (rpowFPS_oneSubInv_eq a)

end FPS

/-! ### Dual Numbers `Dual R = R[ε]/(ε²)` for Exact Algebraic Differentiation ∂_r -/

/-- Dual numbers `a + b ε` (`ε² = 0`) over any commutative ℚ-algebra `R`. -/
structure Dual (R : Type) where
  val : R
  der : R

namespace Dual

variable {R : Type} [CommQAlg R]

def zero : Dual R := ⟨CommQAlg.zero, CommQAlg.zero⟩
def one : Dual R := ⟨CommQAlg.one, CommQAlg.zero⟩
def const (a : R) : Dual R := ⟨a, CommQAlg.zero⟩
def add (x y : Dual R) : Dual R := ⟨CommQAlg.add x.val y.val, CommQAlg.add x.der y.der⟩
def neg (x : Dual R) : Dual R := ⟨CommQAlg.neg x.val, CommQAlg.neg x.der⟩
def mul (x y : Dual R) : Dual R :=
  ⟨CommQAlg.mul x.val y.val, CommQAlg.add (CommQAlg.mul x.val y.der) (CommQAlg.mul x.der y.val)⟩
def smulQ (q : RatQ) (x : Dual R) : Dual R := ⟨CommQAlg.smulQ q x.val, CommQAlg.smulQ q x.der⟩

instance : CommQAlg (Dual R) where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  smulQ := smulQ
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [add, mk.injEq]
    exact ⟨CommQAlg.add_assoc _ _ _, CommQAlg.add_assoc _ _ _⟩
  add_comm := fun a b => by
    cases a; cases b
    simp only [add, mk.injEq]
    exact ⟨CommQAlg.add_comm _ _, CommQAlg.add_comm _ _⟩
  zero_add := fun a => by
    cases a
    simp only [zero, add, mk.injEq]
    exact ⟨CommQAlg.zero_add _, CommQAlg.zero_add _⟩
  add_neg := fun a => by
    cases a
    simp only [zero, add, neg, mk.injEq]
    exact ⟨CommQAlg.add_neg _, CommQAlg.add_neg _⟩
  mul_assoc := fun a b c => by
    cases a with | mk a0 a1 =>
    cases b with | mk b0 b1 =>
    cases c with | mk c0 c1 =>
    simp only [mul, mk.injEq]
    constructor
    · exact CommQAlg.mul_assoc a0 b0 c0
    · rw [CommQAlg.right_distrib, CommQAlg.left_distrib,
          CommQAlg.mul_assoc, CommQAlg.mul_assoc, CommQAlg.mul_assoc, CommQAlg.add_assoc]
  mul_comm := fun a b => by
    cases a with | mk a0 a1 =>
    cases b with | mk b0 b1 =>
    simp only [mul, mk.injEq]
    constructor
    · exact CommQAlg.mul_comm a0 b0
    · rw [CommQAlg.add_comm, CommQAlg.mul_comm a0 b1, CommQAlg.mul_comm a1 b0]
  one_mul := fun a => by
    cases a
    simp only [one, mul, mk.injEq]
    exact ⟨CommQAlg.one_mul _, by rw [CommQAlg.one_mul, CommQAlg.zero_mul, CommQAlg.add_zero]⟩
  left_distrib := fun a b c => by
    cases a with | mk a0 a1 =>
    cases b with | mk b0 b1 =>
    cases c with | mk c0 c1 =>
    simp only [add, mul, mk.injEq]
    constructor
    · exact CommQAlg.left_distrib _ _ _
    · rw [CommQAlg.left_distrib, CommQAlg.left_distrib]
      calc
        CommQAlg.add (CommQAlg.add (CommQAlg.mul a0 b1) (CommQAlg.mul a0 c1))
            (CommQAlg.add (CommQAlg.mul a1 b0) (CommQAlg.mul a1 c0))
            = CommQAlg.add (CommQAlg.mul a0 b1)
                (CommQAlg.add (CommQAlg.mul a0 c1) (CommQAlg.add (CommQAlg.mul a1 b0) (CommQAlg.mul a1 c0))) :=
              CommQAlg.add_assoc _ _ _
        _ = CommQAlg.add (CommQAlg.mul a0 b1)
                (CommQAlg.add (CommQAlg.add (CommQAlg.mul a0 c1) (CommQAlg.mul a1 b0)) (CommQAlg.mul a1 c0)) := by
              rw [CommQAlg.add_assoc (CommQAlg.mul a0 c1)]
        _ = CommQAlg.add (CommQAlg.mul a0 b1)
                (CommQAlg.add (CommQAlg.add (CommQAlg.mul a1 b0) (CommQAlg.mul a0 c1)) (CommQAlg.mul a1 c0)) := by
              rw [CommQAlg.add_comm (CommQAlg.mul a0 c1)]
        _ = CommQAlg.add (CommQAlg.mul a0 b1)
                (CommQAlg.add (CommQAlg.mul a1 b0) (CommQAlg.add (CommQAlg.mul a0 c1) (CommQAlg.mul a1 c0))) := by
              rw [CommQAlg.add_assoc]
        _ = CommQAlg.add (CommQAlg.add (CommQAlg.mul a0 b1) (CommQAlg.mul a1 b0))
                (CommQAlg.add (CommQAlg.mul a0 c1) (CommQAlg.mul a1 c0)) :=
              (CommQAlg.add_assoc _ _ _).symm
  one_smulQ := fun a => by
    cases a; simp only [smulQ, mk.injEq]; exact ⟨CommQAlg.one_smulQ _, CommQAlg.one_smulQ _⟩
  zero_smulQ := fun a => by
    cases a; simp only [zero, smulQ, mk.injEq]; exact ⟨CommQAlg.zero_smulQ _, CommQAlg.zero_smulQ _⟩
  smulQ_add := fun q a b => by
    cases a; cases b; simp only [add, smulQ, mk.injEq]; exact ⟨CommQAlg.smulQ_add _ _ _, CommQAlg.smulQ_add _ _ _⟩
  add_smulQ := fun p q a => by
    cases a; simp only [add, smulQ, mk.injEq]; exact ⟨CommQAlg.add_smulQ _ _ _, CommQAlg.add_smulQ _ _ _⟩
  mul_smulQ := fun p q a => by
    cases a; simp only [smulQ, mk.injEq]; exact ⟨CommQAlg.mul_smulQ _ _ _, CommQAlg.mul_smulQ _ _ _⟩
  smulQ_mul_left := fun q a b => by
    cases a; cases b
    simp only [mul, smulQ, mk.injEq]
    exact ⟨CommQAlg.smulQ_mul_left _ _ _,
           by rw [CommQAlg.smulQ_mul_left, CommQAlg.smulQ_mul_left, CommQAlg.smulQ_add]⟩

/-- Lift `f : FPS R` to a constant-in-`ε` series `⟨f n, 0⟩ : FPS (Dual R)`. -/
def liftFPS (f : FPS R) : FPS (Dual R) := fun n => ⟨f n, CommQAlg.zero⟩

/-- Value (ε⁰) projection of a dual-valued FPS. -/
def valFPS (F : FPS (Dual R)) : FPS R := fun n => (F n).val

/-- Derivative (ε¹) projection of a dual-valued FPS. -/
def derFPS (F : FPS (Dual R)) : FPS R := fun n => (F n).der

theorem finSum_val (n : Nat) (f : Nat → Dual R) :
    (CommQAlg.finSum n f).val = CommQAlg.finSum n (fun i => (f i).val) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change CommQAlg.add (CommQAlg.finSum k f).val (f k).val =
        CommQAlg.add (CommQAlg.finSum k (fun i => (f i).val)) (f k).val
    rw [ih]

theorem finSum_der (n : Nat) (f : Nat → Dual R) :
    (CommQAlg.finSum n f).der = CommQAlg.finSum n (fun i => (f i).der) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change CommQAlg.add (CommQAlg.finSum k f).der (f k).der =
        CommQAlg.add (CommQAlg.finSum k (fun i => (f i).der)) (f k).der
    rw [ih]

theorem valFPS_mul (F G : FPS (Dual R)) :
    FPS.Eqv (valFPS (FPS.mul F G)) (FPS.mul (valFPS F) (valFPS G)) := fun n =>
  finSum_val (n + 1) _

theorem derFPS_mul (F G : FPS (Dual R)) :
    FPS.Eqv (derFPS (FPS.mul F G))
      (FPS.add (FPS.mul (valFPS F) (derFPS G)) (FPS.mul (derFPS F) (valFPS G))) := fun n => by
  change (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (F i) (G (n - i)))).der =
      CommQAlg.add
        (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (valFPS F i) (derFPS G (n - i))))
        (CommQAlg.finSum (n + 1) (fun i => CommQAlg.mul (derFPS F i) (valFPS G (n - i))))
  rw [finSum_der, ← CommQAlg.finSum_add]
  rfl

theorem valFPS_pow (F : FPS (Dual R)) (m : Nat) :
    FPS.Eqv (valFPS (FPS.pow F m)) (FPS.pow (valFPS F) m) := by
  induction m with
  | zero => intro n; cases n <;> rfl
  | succ m ih =>
    rw [FPS.pow_succ, FPS.pow_succ]
    exact (valFPS_mul F (FPS.pow F m)).trans (FPS.mul_congr (FPS.Eqv.refl _) ih)

theorem derFPS_pow (F : FPS (Dual R)) (m : Nat) :
    FPS.Eqv (derFPS (FPS.pow F (m + 1)))
      (FPS.smulQ (RatQ.ofNat (m + 1)) (FPS.mul (FPS.pow (valFPS F) m) (derFPS F))) := by
  induction m with
  | zero =>
    have h1 : FPS.Eqv (FPS.pow F 1) F := FPS.pow_one F
    intro n
    have hd : derFPS (FPS.pow F 1) n = derFPS F n := congrArg Dual.der (h1 n)
    rw [hd]
    change derFPS F n = CommQAlg.smulQ (1 : RatQ) (FPS.mul FPS.one (derFPS F) n)
    rw [FPS.one_mul (derFPS F) n, CommQAlg.one_smulQ]
  | succ k ih =>
    rw [FPS.pow_succ F (k + 1)]
    refine (derFPS_mul F (FPS.pow F (k + 1))).trans ?_
    refine (FPS.add_congr (FPS.mul_congr (FPS.Eqv.refl _) ih)
      (FPS.mul_congr (FPS.Eqv.refl _) (valFPS_pow F (k + 1)))).trans ?_
    refine (FPS.add_congr
      ((FPS.smulQ_mul_right (RatQ.ofNat (k + 1)) _ _).trans
        (FPS.smulQ_congr (RatQ.ofNat (k + 1)) (FPS.mul_assoc _ _ _).symm))
      (FPS.mul_comm (derFPS F) (FPS.pow (valFPS F) (k + 1)))).trans ?_
    intro n
    change CommQAlg.add (CommQAlg.smulQ (RatQ.ofNat (k + 1)) (FPS.mul (FPS.pow (valFPS F) (k + 1)) (derFPS F) n))
        (FPS.mul (FPS.pow (valFPS F) (k + 1)) (derFPS F) n) =
      CommQAlg.smulQ (RatQ.ofNat (k + 2)) (FPS.mul (FPS.pow (valFPS F) (k + 1)) (derFPS F) n)
    have hk : RatQ.ofNat (k + 2) = RatQ.ofNat (k + 1) + 1 := RatQ.ofNat_add (k + 1) 1
    rw [hk, CommQAlg.add_smulQ, CommQAlg.one_smulQ]

theorem valFPS_comp_lift (f : FPS R) (W : FPS (Dual R)) :
    FPS.Eqv (valFPS (FPS.comp (liftFPS f) W)) (FPS.comp f (valFPS W)) := fun n => by
  change (CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (liftFPS f j) (FPS.pow W j n))).val = _
  rw [finSum_val]
  apply CommQAlg.finSum_congr
  intro j _
  change CommQAlg.mul (f j) (valFPS (FPS.pow W j) n) = CommQAlg.mul (f j) (FPS.pow (valFPS W) j n)
  rw [valFPS_pow W j n]

/-- Dual-number chain rule: `∂_ε (f ∘ W) ≈ (f' ∘ val(W)) * ∂_ε W` when `val(W)_0 = 0` and `der(W)_0 = 0`. -/
theorem derFPS_comp_lift (f : FPS R) (W : FPS (Dual R)) (hW0 : W 0 = CommQAlg.zero) :
    FPS.Eqv (derFPS (FPS.comp (liftFPS f) W))
      (FPS.mul (FPS.comp (FPS.deriv f) (valFPS W)) (derFPS W)) := fun n => by
  have hv0 : valFPS W 0 = CommQAlg.zero := congrArg Dual.val hW0
  change (CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (liftFPS f j) (FPS.pow W j n))).der = _
  rw [finSum_der]
  have hterm : CommQAlg.finSum (n + 1) (fun j => (CommQAlg.mul (liftFPS f j) (FPS.pow W j n)).der) =
      CommQAlg.finSum (n + 1) (fun j => CommQAlg.mul (f j) (derFPS (FPS.pow W j) n)) := by
    apply CommQAlg.finSum_congr
    intro j _
    change CommQAlg.add (CommQAlg.mul (f j) (derFPS (FPS.pow W j) n)) (CommQAlg.mul CommQAlg.zero _) = _
    rw [CommQAlg.zero_mul, CommQAlg.add_zero]
  rw [hterm]
  cases n with
  | zero =>
    rw [CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]
    have hd0 : derFPS (FPS.pow W 0) 0 = CommQAlg.zero := rfl
    rw [hd0, CommQAlg.mul_zero, FPS.mul_zero_at]
    have hdw0 : derFPS W 0 = CommQAlg.zero := congrArg Dual.der hW0
    rw [hdw0, CommQAlg.mul_zero]
  | succ m =>
    have hsp := CommQAlg.finSum_split (R := R) 1 (m + 1)
      (fun j => CommQAlg.mul (f j) (derFPS (FPS.pow W j) (m + 1)))
    have h1 : 1 + (m + 1) = m + 2 := Nat.add_comm 1 (m + 1)
    rw [h1] at hsp
    rw [hsp, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add]
    have hz : CommQAlg.mul (f 0) (derFPS (FPS.pow W 0) (m + 1)) = CommQAlg.zero := by
      change CommQAlg.mul (f 0) CommQAlg.zero = CommQAlg.zero
      exact CommQAlg.mul_zero _
    rw [hz, CommQAlg.zero_add]
    have hL : CommQAlg.finSum (m + 1) (fun j => CommQAlg.mul (f (1 + j)) (derFPS (FPS.pow W (1 + j)) (m + 1))) =
        CommQAlg.finSum (m + 1) (fun j =>
          CommQAlg.mul (FPS.deriv f j) (FPS.mul (FPS.pow (valFPS W) j) (derFPS W) (m + 1))) := by
      apply CommQAlg.finSum_congr
      intro j _
      have hj : 1 + j = j + 1 := Nat.add_comm 1 j
      rw [hj, derFPS_pow W j (m + 1)]
      change CommQAlg.mul (f (j + 1)) (CommQAlg.smulQ (RatQ.ofNat (j + 1)) _) =
          CommQAlg.mul (CommQAlg.smulQ (RatQ.ofNat (j + 1)) (f (j + 1))) _
      rw [CommQAlg.smulQ_mul_right, CommQAlg.smulQ_mul_left]
    rw [hL]
    -- Also add the `j = m + 1` term (which is `0` because `(valFPS W)^{m+1}` vanishes on `≤ m` and `derFPS W 0 = 0`!)
    have hdw0 : derFPS W 0 = CommQAlg.zero := congrArg Dual.der hW0
    have hlast : CommQAlg.mul (FPS.deriv f (m + 1))
        (FPS.mul (FPS.pow (valFPS W) (m + 1)) (derFPS W) (m + 1)) = CommQAlg.zero := by
      have hm_van : FPS.mul (FPS.pow (valFPS W) (m + 1)) (derFPS W) (m + 1) = CommQAlg.zero := by
        have h1 : FPS.VanishesBelow (m + 1) (FPS.pow (valFPS W) (m + 1)) :=
          FPS.pow_vanishes_of_zero hv0 (m + 1)
        have h2 : FPS.VanishesBelow 1 (derFPS W) := fun k hk => by
          cases k with
          | zero => exact hdw0
          | succ j => exact False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ hk))
        exact FPS.vanishesBelow_mul h1 h2 (m + 1) (Nat.lt_succ_self (m + 1))
      rw [hm_van, CommQAlg.mul_zero]
    have hL2 : CommQAlg.finSum (m + 1) (fun j =>
        CommQAlg.mul (FPS.deriv f j) (FPS.mul (FPS.pow (valFPS W) j) (derFPS W) (m + 1))) =
        CommQAlg.finSum (m + 2) (fun j =>
          CommQAlg.mul (FPS.deriv f j) (FPS.mul (FPS.pow (valFPS W) j) (derFPS W) (m + 1))) := by
      rw [CommQAlg.finSum_succ (m + 1), hlast, CommQAlg.add_zero]
    rw [hL2]
    -- Match RHS by swapping finite sums!
    have hR : FPS.mul (FPS.comp (FPS.deriv f) (valFPS W)) (derFPS W) (m + 1) =
        CommQAlg.finSum (m + 2) (fun j =>
          CommQAlg.mul (FPS.deriv f j) (FPS.mul (FPS.pow (valFPS W) j) (derFPS W) (m + 1))) := by
      change CommQAlg.finSum (m + 2) (fun i =>
          CommQAlg.mul (FPS.comp (FPS.deriv f) (valFPS W) i) (derFPS W ((m + 1) - i))) = _
      have hR1 : CommQAlg.finSum (m + 2) (fun i =>
          CommQAlg.mul (FPS.comp (FPS.deriv f) (valFPS W) i) (derFPS W ((m + 1) - i))) =
          CommQAlg.finSum (m + 2) (fun i =>
            CommQAlg.finSum (m + 2) (fun j =>
              CommQAlg.mul (FPS.deriv f j) (CommQAlg.mul (FPS.pow (valFPS W) j i) (derFPS W ((m + 1) - i))))) := by
        apply CommQAlg.finSum_congr
        intro i hi
        rw [FPS.comp_eq_finSum_ge (FPS.deriv f) (valFPS W) hv0 (Nat.succ_le_succ (Nat.le_of_lt_succ hi)),
            CommQAlg.finSum_mul]
        apply CommQAlg.finSum_congr
        intro j _
        exact CommQAlg.mul_assoc _ _ _
      rw [hR1, CommQAlg.finSum_swap]
      apply CommQAlg.finSum_congr
      intro j _
      rw [← CommQAlg.mul_finSum]
      rfl
    rw [hR]

theorem valFPS_deriv (F : FPS (Dual R)) : FPS.Eqv (valFPS (FPS.deriv F)) (FPS.deriv (valFPS F)) :=
  fun _ => rfl

theorem derFPS_deriv (F : FPS (Dual R)) : FPS.Eqv (derFPS (FPS.deriv F)) (FPS.deriv (derFPS F)) :=
  fun _ => rfl

theorem valFPS_exp (F : FPS (Dual R)) : FPS.Eqv (valFPS (FPS.expFPS F)) (FPS.expFPS (valFPS F)) := by
  apply FPS.ode_linear_unique (h := FPS.deriv (valFPS F))
  · rfl
  · have hstep : FPS.Eqv (valFPS (FPS.deriv (FPS.expFPS F))) (valFPS (FPS.mul (FPS.deriv F) (FPS.expFPS F))) :=
      fun n => congrArg Dual.val (FPS.deriv_expFPS F n)
    exact (valFPS_deriv (FPS.expFPS F)).symm.trans (hstep.trans (valFPS_mul (FPS.deriv F) (FPS.expFPS F)))
  · exact FPS.deriv_expFPS (valFPS F)

/-- Dual derivative of `exp F`: `∂_ε (exp F) ≈ (exp (val F)) * ∂_ε F` when `der(F)_0 = 0`. -/
theorem derFPS_exp (F : FPS (Dual R)) (hF0 : derFPS F 0 = CommQAlg.zero) :
    FPS.Eqv (derFPS (FPS.expFPS F)) (FPS.mul (FPS.expFPS (valFPS F)) (derFPS F)) := by
  let E := FPS.expFPS (valFPS F)
  let Y := derFPS (FPS.expFPS F)
  have hY' : FPS.Eqv (FPS.deriv Y)
      (FPS.add (FPS.mul (FPS.deriv (valFPS F)) Y) (FPS.mul (FPS.deriv (derFPS F)) E)) := by
    have hstep : FPS.Eqv (derFPS (FPS.deriv (FPS.expFPS F))) (derFPS (FPS.mul (FPS.deriv F) (FPS.expFPS F))) :=
      fun n => congrArg Dual.der (FPS.deriv_expFPS F n)
    exact (derFPS_deriv (FPS.expFPS F)).symm.trans
      (hstep.trans
        ((derFPS_mul (FPS.deriv F) (FPS.expFPS F)).trans
          (FPS.add_congr (FPS.Eqv.refl _) (FPS.mul_congr (FPS.Eqv.refl _) (valFPS_exp F)))))
  have hE0 : E 0 = CommQAlg.one := rfl
  have hZ : FPS.Eqv (FPS.mul (FPS.invUnit E) Y) (derFPS F) := by
    apply FPS.eqv_of_deriv_eqv
    · rw [FPS.mul_zero_at, hF0]
      change CommQAlg.mul CommQAlg.one CommQAlg.zero = CommQAlg.zero
      exact CommQAlg.mul_zero _
    · -- `(E⁻¹ * Y)' = (E⁻¹)' * Y + E⁻¹ * Y'`, and `(E⁻¹)' = -(val F)' * E⁻¹`!
      have hEinv' : FPS.Eqv (FPS.deriv (FPS.invUnit E))
          (FPS.neg (FPS.mul (FPS.deriv (valFPS F)) (FPS.invUnit E))) := by
        apply FPS.eqv_of_unit_mul_eqv hE0
        have h0 : FPS.Eqv (FPS.add (FPS.mul (FPS.deriv E) (FPS.invUnit E)) (FPS.mul E (FPS.deriv (FPS.invUnit E)))) FPS.zero :=
          ((FPS.deriv_mul E (FPS.invUnit E)).symm.trans (FPS.deriv_congr (FPS.mul_invUnit E hE0))).trans FPS.deriv_one
        have h1 : FPS.Eqv (FPS.mul (FPS.deriv E) (FPS.invUnit E)) (FPS.deriv (valFPS F)) :=
          (FPS.mul_congr (FPS.deriv_expFPS (valFPS F)) (FPS.Eqv.refl _)).trans
            ((FPS.mul_assoc _ _ _).trans ((FPS.mul_congr (FPS.Eqv.refl _) (FPS.mul_invUnit E hE0)).trans (FPS.mul_one _)))
        have h2 : FPS.Eqv (FPS.mul E (FPS.neg (FPS.mul (FPS.deriv (valFPS F)) (FPS.invUnit E))))
            (FPS.neg (FPS.deriv (valFPS F))) :=
          (FPS.mul_neg _ _).trans (FPS.neg_congr
            ((FPS.mul_left_comm E (FPS.deriv (valFPS F)) (FPS.invUnit E)).trans
              ((FPS.mul_congr (FPS.Eqv.refl _) (FPS.mul_invUnit E hE0)).trans (FPS.mul_one _))))
        refine FPS.Eqv.trans ?_ h2.symm
        intro n
        have hn : CommQAlg.add (FPS.mul (FPS.deriv E) (FPS.invUnit E) n)
            (FPS.mul E (FPS.deriv (FPS.invUnit E)) n) = CommQAlg.zero := h0 n
        rw [h1 n] at hn
        calc
          FPS.mul E (FPS.deriv (FPS.invUnit E)) n
              = CommQAlg.add CommQAlg.zero (FPS.mul E (FPS.deriv (FPS.invUnit E)) n) := (CommQAlg.zero_add _).symm
          _ = CommQAlg.add (CommQAlg.add (CommQAlg.neg (FPS.deriv (valFPS F) n)) (FPS.deriv (valFPS F) n))
                (FPS.mul E (FPS.deriv (FPS.invUnit E)) n) := by rw [CommQAlg.neg_add]
          _ = CommQAlg.add (CommQAlg.neg (FPS.deriv (valFPS F) n))
                (CommQAlg.add (FPS.deriv (valFPS F) n) (FPS.mul E (FPS.deriv (FPS.invUnit E)) n)) :=
                CommQAlg.add_assoc _ _ _
          _ = CommQAlg.add (CommQAlg.neg (FPS.deriv (valFPS F) n)) CommQAlg.zero := by rw [hn]
          _ = CommQAlg.neg (FPS.deriv (valFPS F) n) := CommQAlg.add_zero _
      refine (FPS.deriv_mul (FPS.invUnit E) Y).trans ?_
      refine (FPS.add_congr (FPS.mul_congr hEinv' (FPS.Eqv.refl Y))
        ((FPS.mul_congr (FPS.Eqv.refl _) hY').trans (FPS.left_distrib _ _ _))).trans ?_
      refine (FPS.add_assoc _ _ _).symm.trans ?_
      have hcancel : FPS.Eqv (FPS.add (FPS.mul (FPS.neg (FPS.mul (FPS.deriv (valFPS F)) (FPS.invUnit E))) Y)
          (FPS.mul (FPS.invUnit E) (FPS.mul (FPS.deriv (valFPS F)) Y))) FPS.zero := by
        have ha : FPS.Eqv (FPS.mul (FPS.neg (FPS.mul (FPS.deriv (valFPS F)) (FPS.invUnit E))) Y)
            (FPS.neg (FPS.mul (FPS.invUnit E) (FPS.mul (FPS.deriv (valFPS F)) Y))) :=
          (FPS.neg_mul _ _).trans (FPS.neg_congr
            ((FPS.mul_congr (FPS.mul_comm _ _) (FPS.Eqv.refl Y)).trans (FPS.mul_assoc _ _ _)))
        exact (FPS.add_congr ha (FPS.Eqv.refl _)).trans (FPS.neg_add _)
      refine (FPS.add_congr hcancel (FPS.Eqv.refl _)).trans ((FPS.zero_add _).trans ?_)
      exact (FPS.mul_left_comm (FPS.invUnit E) (FPS.deriv (derFPS F)) E).trans
        ((FPS.mul_congr (FPS.Eqv.refl _) (FPS.invUnit_mul E hE0)).trans (FPS.mul_one _))
  -- Multiply both sides of `E⁻¹ * Y ≈ derFPS F` by `E`:
  exact ((FPS.one_mul Y).symm.trans
    ((FPS.mul_congr (FPS.mul_invUnit E hE0).symm (FPS.Eqv.refl Y)).trans
      (FPS.mul_assoc E (FPS.invUnit E) Y))).trans (FPS.mul_congr (FPS.Eqv.refl E) hZ)

theorem valFPS_log (F : FPS (Dual R)) (hF0 : F 0 = CommQAlg.one) :
    FPS.Eqv (valFPS (FPS.logFPS F)) (FPS.logFPS (valFPS F)) := by
  have hv0 : valFPS F 0 = CommQAlg.one := congrArg Dual.val hF0
  have hinv_val : FPS.Eqv (valFPS (FPS.invUnit F)) (FPS.invUnit (valFPS F)) := by
    apply FPS.eqv_of_unit_mul_eqv hv0
    have hstep : FPS.Eqv (valFPS (FPS.mul F (FPS.invUnit F))) (valFPS FPS.one) :=
      fun n => congrArg Dual.val (FPS.mul_invUnit F hF0 n)
    have hone : FPS.Eqv (valFPS (FPS.one : FPS (Dual R))) (FPS.one : FPS R) := fun n => by
      cases n <;> rfl
    exact ((valFPS_mul F (FPS.invUnit F)).symm.trans (hstep.trans hone)).trans (FPS.mul_invUnit (valFPS F) hv0).symm
  apply FPS.eqv_of_deriv_eqv (by rfl)
  have hstep : FPS.Eqv (valFPS (FPS.deriv (FPS.logFPS F))) (valFPS (FPS.mul (FPS.deriv F) (FPS.invUnit F))) :=
    fun n => congrArg Dual.val (FPS.deriv_logFPS F n)
  exact (valFPS_deriv (FPS.logFPS F)).symm.trans
    (hstep.trans ((valFPS_mul _ _).trans ((FPS.mul_congr (valFPS_deriv F) hinv_val).trans (FPS.deriv_logFPS (valFPS F)).symm)))

/-- Dual derivative of `log F`: `∂_ε (log F) ≈ (val F)⁻¹ * ∂_ε F` when `F 0 = 1`. -/
theorem derFPS_log (F : FPS (Dual R)) (hF0 : F 0 = CommQAlg.one) :
    FPS.Eqv (derFPS (FPS.logFPS F)) (FPS.mul (FPS.invUnit (valFPS F)) (derFPS F)) := by
  have hv0 : valFPS F 0 = CommQAlg.one := congrArg Dual.val hF0
  have hd_log0 : derFPS (FPS.logFPS F) 0 = CommQAlg.zero := rfl
  have hexp_eq : FPS.Eqv (FPS.expFPS (FPS.logFPS F)) F := FPS.expFPS_logFPS F hF0
  have hder_eq : FPS.Eqv (derFPS (FPS.expFPS (FPS.logFPS F))) (derFPS F) :=
    fun n => congrArg Dual.der (hexp_eq n)
  have hder_exp : FPS.Eqv (derFPS (FPS.expFPS (FPS.logFPS F)))
      (FPS.mul (valFPS F) (derFPS (FPS.logFPS F))) :=
    (derFPS_exp (FPS.logFPS F) hd_log0).trans
      (FPS.mul_congr ((FPS.expFPS_congr (valFPS_log F hF0)).trans (FPS.expFPS_logFPS (valFPS F) hv0)) (FPS.Eqv.refl _))
  -- Now `val(F) * der(log F) ≈ der(F)`; cancel `val(F)` via `invUnit (val F)`!
  apply FPS.eqv_of_unit_mul_eqv hv0
  exact (hder_exp.symm.trans hder_eq).trans
    (((FPS.one_mul (derFPS F)).symm.trans
      (FPS.mul_congr (FPS.mul_invUnit (valFPS F) hv0).symm (FPS.Eqv.refl _))).trans
        (FPS.mul_assoc (valFPS F) (FPS.invUnit (valFPS F)) (derFPS F)))

end Dual

end AllRFussCatalan
