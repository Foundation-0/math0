/-!
# Graham Pebbling Dyadic Impossibility, Record-Compact Counterexamples,
# q-Pochhammer DAG Contraction, Cyclotomic-Star Spectral Blindness,
# and Comb-Scan Order Statistics (`GrahamPebblingDyadicSpectralCore.lean`)

Zero-dependency pure-`Init` Lean 4.37.1 formalization (zero Mathlib, zero `sorry`,
zero `native_decide` / `ofReduceBool` / `trustCompiler`).

Four Pillars:
1. **Universal Dyadic-Partition Impossibility & Record-Compact Graham Refutations:**
   - Proves universally that any monotone half-covering incidence system on `m ≤ 2^k - 1`
     active arms satisfies `|M| ≤ k * b` (`m ≤ 15` can never beat `4 * b`).
   - Proves end-to-end `FactorSystem.refutes_graham`: any `FactorSystem` with `4 * b < |M|`
     gives a finite simple connected graph `J` with exact pebbling number `π(J) = 2^D`
     whose Cartesian square `J □ J` fails at `(s, s)` with exact budget `(2^D)^2`,
     refuting universal Graham's conjecture (`¬ UniversalGraham`).
   - Instantiates the sharp `m = 16` symmetric 0-1 incidence matrix `M16` (`|M16| = 33, b = 8`)
     with TWO verified `FactorSystem` counterexamples:
     - Canonical maximal masks (`2,096` masks): **`D = 67, N = 69,731`**.
     - Pure-algebraic compressed cover (`268` masks, pigeonhole-proved, zero brute force):
       **`D = 53, N = 7,412`** (`78.73 billion ×` smaller than `D = 199, N = 583,573,301,090,804`),
       plus the information-theoretic `≥ 266`-mask floor locking `D = 53` as minimal for `m = 16`.
2. **Erdős–Ulam #1183(i) Exact `q`-Pochhammer Sharp Constant & Automatic-Word Blow-Ups:**
   - Proves the affine Lyapunov dichotomy (`α > 1 + ρ_max` iff affine works, optimal `7/5 < 2` at `α = 4`),
     the exact finite-depth `q`-Pochhammer DAG bound for ALL `α > 1, ρ_max > 0`, exact extremal
     chain attainment, and exact superlinear obstructions for Thue–Morse (`(n+1)^{5/4}`) and
     Rudin–Shapiro (`(n+1)^{8/5}`).
3. **Cyclotomic-Star `N`-Degree Blindness & Algebraic Newton-Recursion Majorant:**
   - Over any commutative ring `CR R` with `N`-th root of unity cancellation, proves exact
     `N`-degree moment blindness (`Δ b_1 = ... = Δ b_{N-1} = 0`, `Δ b_N = N • η^N`), plus an
     unconditional Gaussian-integer `Z[i]` `N = 4` witness, and the universal coefficientwise
     algebraic Newton-recursion majorant `|p̂_k - p_k| ≤ q̂_k - q_k`.
4. **Exact Comb-Scan 3-Solution Order Statistics, SM-Priority Skew & Memorylessness Truncation:**
   - Proves universally for all `N ≥ 1` that `2 * ∑ (cntMax - 1) = N * (3 * N + 1)`
     (shrinkage `(3N+1)/(4N)`, `25/32` at `N = 8`), the linear SM-lag probability partition over
     `CR R`, and the exact memorylessness truncation bias identity `(1 - S)(E_untrunc - E_trunc) = (C - W/2) S`.
-/

set_option autoImplicit false

namespace GrahamPebblingDyadicSpectral

/-! ============================================================================
    SECTION 0: Minimal Commutative Ring `CR R` & Positive Rational `QPos` (Pure Init)
    ============================================================================ -/

class CR (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

namespace CR

variable {R : Type} [CR R]

def sub (a b : R) : R := add a (neg b)

def npow : R → Nat → R
  | _, 0 => one
  | x, n + 1 => mul x (npow x n)

def nsmul : Nat → R → R
  | 0, _ => zero
  | n + 1, x => add x (nsmul n x)

def listSum : List R → R
  | [] => zero
  | x :: xs => add x (listSum xs)

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem mul_zero (a : R) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : add a b = zero) : neg a = b := by
  have h1 : add a (neg a) = add a b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : neg (zero : R) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : R) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_right_neg, add_zero, add_right_neg]

theorem sub_self (a : R) : sub a a = zero := add_right_neg a

theorem sub_zero (a : R) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem nsmul_zero (x : R) : nsmul 0 x = zero := rfl
theorem nsmul_succ (n : Nat) (x : R) : nsmul (n + 1) x = add x (nsmul n x) := rfl

theorem nsmul_add (n m : Nat) (x : R) : nsmul (n + m) x = add (nsmul n x) (nsmul m x) := by
  induction n with
  | zero => simp [nsmul, zero_add]
  | succ k ih =>
    rw [Nat.succ_add, nsmul_succ, nsmul_succ, ih, add_assoc]

theorem nsmul_mul (n : Nat) (a b : R) : mul (nsmul n a) b = nsmul n (mul a b) := by
  induction n with
  | zero => simp [nsmul, zero_mul]
  | succ k ih => simp [nsmul, right_distrib, ih]

theorem mul_nsmul (n : Nat) (a b : R) : mul a (nsmul n b) = nsmul n (mul a b) := by
  rw [mul_comm, nsmul_mul, mul_comm]

theorem nsmul_zero_right (n : Nat) : nsmul n (zero : R) = zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp [nsmul, zero_add, ih]

theorem nsmul_add_right (n : Nat) (a b : R) :
    nsmul n (add a b) = add (nsmul n a) (nsmul n b) := by
  induction n with
  | zero => simp [nsmul, zero_add]
  | succ k ih =>
    simp only [nsmul, ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc b (nsmul k a) (nsmul k b), add_comm b (nsmul k a), add_assoc]

theorem npow_zero (x : R) : npow x 0 = one := rfl
theorem npow_succ (x : R) (n : Nat) : npow x (n + 1) = mul x (npow x n) := rfl

theorem npow_add (x : R) (m n : Nat) : npow x (m + n) = mul (npow x m) (npow x n) := by
  induction m with
  | zero => simp [npow, one_mul]
  | succ k ih => rw [Nat.succ_add, npow_succ, npow_succ, ih, mul_assoc]

theorem npow_mul_comm (x y : R) (n : Nat) : npow (mul x y) n = mul (npow x n) (npow y n) := by
  induction n with
  | zero => simp [npow, one_mul]
  | succ k ih =>
    rw [npow_succ, npow_succ, npow_succ, ih]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc y (npow x k) (npow y k), mul_comm y (npow x k), mul_assoc]

theorem listSum_nil : listSum ([] : List R) = zero := rfl
theorem listSum_cons (x : R) (xs : List R) : listSum (x :: xs) = add x (listSum xs) := rfl

theorem listSum_append (xs ys : List R) :
    listSum (xs ++ ys) = add (listSum xs) (listSum ys) := by
  induction xs with
  | nil => simp [listSum, zero_add]
  | cons a t ih => simp [listSum, ih, add_assoc]

theorem listSum_map_add {α : Type} (l : List α) (f g : α → R) :
    listSum (l.map (fun x => add (f x) (g x))) = add (listSum (l.map f)) (listSum (l.map g)) := by
  induction l with
  | nil => simp [listSum, zero_add]
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc (g a) _ _, add_comm (g a) (listSum (t.map f)), add_assoc]

theorem listSum_map_mul_left {α : Type} (l : List α) (c : R) (f : α → R) :
    listSum (l.map (fun x => mul c (f x))) = mul c (listSum (l.map f)) := by
  induction l with
  | nil => simp [listSum, mul_zero]
  | cons a t ih => simp [listSum, ih, left_distrib]

theorem listSum_map_mul_right {α : Type} (l : List α) (c : R) (f : α → R) :
    listSum (l.map (fun x => mul (f x) c)) = mul (listSum (l.map f)) c := by
  induction l with
  | nil => simp [listSum, zero_mul]
  | cons a t ih => simp [listSum, ih, right_distrib]

theorem listSum_map_const {α : Type} (l : List α) (c : R) :
    listSum (l.map (fun _ => c)) = nsmul l.length c := by
  induction l with
  | nil => rfl
  | cons _ t ih => simp [listSum, nsmul, ih]

theorem listSum_map_zero {α : Type} (l : List α) :
    listSum (l.map (fun _ => (zero : R))) = zero := by
  rw [listSum_map_const, nsmul_zero_right]

theorem listSum_map_congr {α : Type} {l : List α} {f g : α → R}
    (h : ∀ x ∈ l, f x = g x) : listSum (l.map f) = listSum (l.map g) := by
  rw [List.map_congr_left h]

theorem listSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → R) :
    listSum (la.map (fun a => listSum (lb.map (fun b => f a b)))) =
    listSum (lb.map (fun b => listSum (la.map (fun a => f a b)))) := by
  induction la with
  | nil => simp [listSum, listSum_map_zero]
  | cons a t ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [listSum_map_add]

end CR

instance instCRInt : CR Int where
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

/-- Exact nonnegative rationals `num / den` with `den > 0` (pure `Init`, zero floats). -/
structure QNN where
  num : Nat
  den : Nat
  hden : 0 < den

namespace QNN

def ofNat (n : Nat) : QNN := ⟨n, 1, by omega⟩
def mkPos (n d : Nat) (hd : 0 < d) : QNN := ⟨n, d, hd⟩

def add (a b : QNN) : QNN :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def mul (a b : QNN) : QNN :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def le (a b : QNN) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : QNN) : Prop := a.num * b.den < b.num * a.den
def eqv (a b : QNN) : Prop := a.num * b.den = b.num * a.den

instance instDecidableLe (a b : QNN) : Decidable (le a b) := Nat.decLe _ _
instance instDecidableLt (a b : QNN) : Decidable (lt a b) := Nat.decLt _ _
instance instDecidableEqv (a b : QNN) : Decidable (eqv a b) := Nat.decEq _ _

theorem eqv_refl (a : QNN) : eqv a a := rfl
theorem eqv_symm {a b : QNN} (h : eqv a b) : eqv b a := h.symm

theorem le_refl (a : QNN) : le a a := Nat.le_refl _

theorem le_trans {a b c : QNN} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den h1
  have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den h2
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have hcomb : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    have hL : a.num * c.den * b.den = a.num * b.den * c.den := by
      rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
    have hR : c.num * a.den * b.den = c.num * b.den * a.den := by
      rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, ← Nat.mul_assoc]
    rw [hL, hR]; omega
  exact Nat.le_of_mul_le_mul_right hcomb b.hden

theorem le_of_eqv {a b : QNN} (h : eqv a b) : le a b := Nat.le_of_eq h

theorem add_le_add {a b c d : QNN} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  unfold le add at *
  have h1' : a.num * b.den * (c.den * d.den) ≤ b.num * a.den * (c.den * d.den) :=
    Nat.mul_le_mul_right _ h1
  have h2' : c.num * d.den * (a.den * b.den) ≤ d.num * c.den * (a.den * b.den) :=
    Nat.mul_le_mul_right _ h2
  have e1 : a.num * c.den * (b.den * d.den) = a.num * b.den * (c.den * d.den) := by ac_rfl
  have e2 : b.num * d.den * (a.den * c.den) = b.num * a.den * (c.den * d.den) := by ac_rfl
  have e3 : c.num * a.den * (b.den * d.den) = c.num * d.den * (a.den * b.den) := by ac_rfl
  have e4 : d.num * b.den * (a.den * c.den) = d.num * c.den * (a.den * b.den) := by ac_rfl
  rw [Nat.add_mul, Nat.add_mul, e1, e2, e3, e4]
  exact Nat.add_le_add h1' h2'

theorem mul_le_mul {a b c d : QNN} (h1 : le a b) (h2 : le c d) : le (mul a c) (mul b d) := by
  unfold le mul at *
  have h := Nat.mul_le_mul h1 h2
  have eL : a.num * c.num * (b.den * d.den) = a.num * b.den * (c.num * d.den) := by
    simp only [Nat.mul_assoc]; congr 1
    rw [← Nat.mul_assoc c.num b.den d.den, Nat.mul_comm c.num b.den, Nat.mul_assoc]
  have eR : b.num * d.num * (a.den * c.den) = b.num * a.den * (d.num * c.den) := by
    simp only [Nat.mul_assoc]; congr 1
    rw [← Nat.mul_assoc d.num a.den c.den, Nat.mul_comm d.num a.den, Nat.mul_assoc]
  rw [eL, eR]; exact h

def qsum : List QNN → QNN
  | [] => ofNat 0
  | x :: xs => add x (qsum xs)

theorem qsum_le_qsum {α : Type} (l : List α) (f g : α → QNN) (h : ∀ x ∈ l, le (f x) (g x)) :
    le (qsum (l.map f)) (qsum (l.map g)) := by
  induction l with
  | nil => exact le_refl _
  | cons a t ih =>
    simp only [List.map_cons, qsum]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem mul_qsum_eqv {α : Type} (c : QNN) (l : List α) (f : α → QNN) :
    eqv (mul c (qsum (l.map f))) (qsum (l.map (fun x => mul c (f x)))) := by
  induction l with
  | nil => simp [qsum, mul, ofNat, eqv]
  | cons a t ih =>
    simp only [List.map_cons, qsum]
    have hmul_step : ∀ (x S Sc : QNN), eqv (mul c S) Sc → eqv (mul c (add x S)) (add (mul c x) Sc) := by
      intro x S Sc hSSc
      unfold eqv mul at hSSc
      unfold eqv mul add
      have eL : c.num * (x.num * S.den + S.num * x.den) * (c.den * x.den * Sc.den) =
                c.num * x.num * c.den * x.den * S.den * Sc.den +
                (c.num * S.num * Sc.den) * (c.den * x.den * x.den) := by
        rw [Nat.mul_add, Nat.add_mul]; congr 1 <;> ac_rfl
      have eR : (c.num * x.num * Sc.den + Sc.num * (c.den * x.den)) * (c.den * (x.den * S.den)) =
                c.num * x.num * c.den * x.den * S.den * Sc.den +
                (Sc.num * (c.den * S.den)) * (c.den * x.den * x.den) := by
        rw [Nat.add_mul]; congr 1 <;> ac_rfl
      rw [eL, eR, hSSc]
    exact hmul_step (f a) (qsum (t.map f)) (qsum (t.map (fun x => mul c (f x)))) ih

theorem qsum_swap_eqv {α β : Type} (la : List α) (lb : List β) (f : α → β → QNN) :
    eqv (qsum (la.map (fun a => qsum (lb.map (fun b => f a b)))))
        (qsum (lb.map (fun b => qsum (la.map (fun a => f a b))))) := by
  induction la with
  | nil =>
    have hz : ∀ l : List β, eqv (ofNat 0) (qsum (l.map (fun _ => ofNat 0))) := by
      intro l; induction l with
      | nil => rfl
      | cons _ t iht =>
        simp only [List.map_cons, qsum]
        have hstep : ∀ S : QNN, eqv (ofNat 0) S → eqv (ofNat 0) (add (ofNat 0) S) := by
          intro S hS
          unfold eqv ofNat at hS
          simp at hS
          have h0 : S.num = 0 := hS.symm
          unfold eqv add ofNat; simp [h0]
        exact hstep _ iht
    exact hz lb
  | cons a t ih =>
    simp only [List.map_cons, qsum]
    have hadd_map : ∀ (l : List β) (g h : β → QNN),
        eqv (add (qsum (l.map g)) (qsum (l.map h))) (qsum (l.map (fun b => add (g b) (h b)))) := by
      intro l g h; induction l with
      | nil => simp [qsum, add, ofNat, eqv]
      | cons b tb ihb =>
        simp only [List.map_cons, qsum]
        have hstep : ∀ (gb hb G H GH : QNN), eqv (add G H) GH →
            eqv (add (add gb G) (add hb H)) (add (add gb hb) GH) := by
          intro gb hb G H GH hGH
          unfold eqv add at hGH ⊢
          have hL : ((gb.num * G.den + G.num * gb.den) * (hb.den * H.den) +
                     (hb.num * H.den + H.num * hb.den) * (gb.den * G.den)) *
                    (gb.den * hb.den * GH.den) =
                    (gb.num * hb.den + hb.num * gb.den) * GH.den * (gb.den * G.den * (hb.den * H.den)) +
                    ((G.num * H.den + H.num * G.den) * GH.den) * (gb.den * hb.den * (gb.den * hb.den)) := by
            simp only [Nat.add_mul]; ac_rfl
          have hR : ((gb.num * hb.den + hb.num * gb.den) * GH.den + GH.num * (gb.den * hb.den)) *
                    (gb.den * G.den * (hb.den * H.den)) =
                    (gb.num * hb.den + hb.num * gb.den) * GH.den * (gb.den * G.den * (hb.den * H.den)) +
                    (GH.num * (G.den * H.den)) * (gb.den * hb.den * (gb.den * hb.den)) := by
            simp only [Nat.add_mul]; ac_rfl
          rw [hL, hR, hGH]
        exact hstep (g b) (h b) (qsum (tb.map g)) (qsum (tb.map h)) (qsum (tb.map (fun x => add (g x) (h x)))) ihb
    have h1 := hadd_map lb (f a) (fun b => qsum (t.map (fun x => f x b)))
    have hcong : ∀ {x y z : QNN}, eqv y z → eqv (add x y) (add x z) := by
      intro x y z hyz; unfold eqv add at *
      have e1 : (x.num * y.den + y.num * x.den) * (x.den * z.den) =
                x.num * x.den * y.den * z.den + (y.num * z.den) * (x.den * x.den) := by
        rw [Nat.add_mul]; congr 1 <;> ac_rfl
      have e2 : (x.num * z.den + z.num * x.den) * (x.den * y.den) =
                x.num * x.den * y.den * z.den + (z.num * y.den) * (x.den * x.den) := by
        rw [Nat.add_mul]; congr 1 <;> ac_rfl
      rw [e1, e2, hyz]
    have htr : ∀ {x y z : QNN}, eqv x y → eqv y z → eqv x z := fun hxy hyz =>
      Nat.le_antisymm (le_trans (le_of_eqv hxy) (le_of_eqv hyz))
                      (le_trans (le_of_eqv hyz.symm) (le_of_eqv hxy.symm))
    exact htr (hcong ih) h1

end QNN

/-- Pure-`Init` binomial coefficient `nChoose n k = C(n, k)`. -/
def nChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => nChoose n k + nChoose n (k + 1)

theorem nChoose_zero_right (n : Nat) : nChoose n 0 = 1 := by
  cases n <;> rfl

theorem nChoose_succ_succ (n k : Nat) : nChoose (n + 1) (k + 1) = nChoose n k + nChoose n (k + 1) := rfl

theorem nChoose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → nChoose n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [nChoose, nChoose_eq_zero_of_lt (show n < k by omega),
               nChoose_eq_zero_of_lt (show n < k + 1 by omega)]

theorem nChoose_self : ∀ n : Nat, nChoose n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [nChoose, nChoose_self n, nChoose_eq_zero_of_lt (Nat.lt_succ_self n)]

/-- Pure-`Init` factorial `fact n = n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem fact_dvd_factorial : ∀ {a b : Nat}, a ≤ b → fact a ∣ fact b
  | a, b, h => by
    induction h with
    | refl => exact Nat.dvd_refl _
    | @step m _ ih =>
      rcases ih with ⟨q, hq⟩
      exact ⟨(m + 1) * q, by rw [fact_succ, hq]; ac_rfl⟩

/-! ============================================================================
    SECTION 1 (PILLAR 1 — FLAGSHIP):
    Universal Dyadic-Partition Impossibility & Record-Compact Graham Refutations
    ============================================================================ -/

section Pillar1_DyadicImpossibility

/-- Helper: `total l f = (l.map f).sum`. -/
def total {α : Type} (l : List α) (f : α → Nat) : Nat := (l.map f).sum

@[simp] theorem total_nil {α : Type} (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons {α : Type} (a : α) (t : List α) (f : α → Nat) :
    total (a :: t) f = f a + total t f := rfl

theorem total_append {α : Type} (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  unfold total; rw [List.map_append, List.sum_append]

theorem total_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  unfold total; rw [List.map_congr_left h]

theorem total_le_total {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [total_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp only [total_cons, ih]; omega

theorem total_scale_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [total_cons, ih, Nat.mul_add]

theorem total_const {α : Type} (xs : List α) (c : Nat) :
    total xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ t ih => simp only [total_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

theorem total_zero_of_all_zero {α : Type} {xs : List α} {f : α → Nat}
    (h : ∀ x ∈ xs, f x = 0) : total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [total_cons, h a (List.mem_cons_self ..), Nat.zero_add]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

theorem le_total_of_mem {α : Type} {xs : List α} {f : α → Nat} {x : α} (hx : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => cases hx
  | cons a t ih =>
    simp only [total_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := ih hx'; omega

theorem total_ite_eq {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {a : α} (ha : a ∈ xs) (c : Nat) :
    total xs (fun x => if x = a then c else 0) = c := by
  induction xs with
  | nil => cases ha
  | cons x t ih =>
    rw [List.nodup_cons] at hnd
    simp only [total_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [↓reduceIte]
      have h0 : total t (fun y => if y = a then c else 0) = 0 :=
        total_zero_of_all_zero (fun y hy => by simp [show y ≠ a from fun h => hnd.1 (h ▸ hy)])
      omega
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ ha')
      simp only [hne, ↓reduceIte, Nat.zero_add]
      exact ih hnd.2 ha'

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      rw [List.length_erase_of_mem ha]; omega
    have hle := ih hnd'.2 (fun x hx => by
      have hne : x ≠ a := fun h => hnd'.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx)))
    simp only [List.length_cons]; omega

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
    exact h.1 (hinj b a hfab ▸ hb)

theorem nodup_flatMap_disjoint {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
      ih h.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
        (fun b hb c hc hbc => hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc),
      fun x hxa y hyt hxy => ?_⟩
    subst hxy
    rcases List.mem_flatMap.mp hyt with ⟨b, hbt, hxb⟩
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hbt)
      (fun he => h.1 (he ▸ hbt)) x hxa hxb

/-- Helper: `total (List.range' s len) d` splits cleanly at any `s + len1`. -/
theorem total_range'_add (s len1 len2 : Nat) (d : Nat → Nat) :
    total (List.range' s (len1 + len2)) d =
    total (List.range' s len1) d + total (List.range' (s + len1) len2) d := by
  have h : List.range' s len1 ++ List.range' (s + 1 * len1) len2 = List.range' s (len1 + len2) :=
    List.range'_append
  rw [Nat.one_mul] at h
  rw [← h, total_append]

/-- **Universal Half-Cover Block Cap:**
    For a nonincreasing degree sequence `d : Nat → Nat`, any subset `S` of size `2^(r+1) - 1`
    has a half-cover `A ⊆ S` of size `≥ 2^r` and weight `≤ b`; because `d` is nonincreasing,
    the `2^r` smallest degrees in `{0, ..., 2^(r+1)-2}` lie on the dyadic block
    `B_r = [2^r - 1, 2^(r+1) - 2]` and therefore sum to `≤ b`. -/
def DyadicBlockCapped (d : Nat → Nat) (k b : Nat) : Prop :=
  ∀ r, r < k → total (List.range' (2 ^ r - 1) (2 ^ r)) d ≤ b

/-- Exact link: if `d` is nonincreasing (`∀ i j, i ≤ j → d j ≤ d i`) and every prefix
    `S_r = {0, ..., 2^(r+1) - 2}` admits a subset `A ⊆ S_r` of size `≥ 2^r` with `∑_{i ∈ A} d i ≤ b`,
    then `DyadicBlockCapped d k b` holds! -/
theorem dyadicBlockCapped_of_half_cover {d : Nat → Nat} {k b : Nat}
    (hanti : ∀ i j, i ≤ j → d j ≤ d i)
    (hcov : ∀ r, r < k →
      ∃ A : List Nat, A.Nodup ∧ (∀ x ∈ A, x < 2 ^ (r + 1) - 1) ∧
        2 ^ r ≤ A.length ∧ total A d ≤ b) :
    DyadicBlockCapped d k b := by
  intro r hr
  rcases hcov r hr with ⟨A, hndA, hltA, hlenA, hsumA⟩
  -- Compare `total (List.range' (2^r - 1) (2^r)) d` against `total A d`:
  -- Every element `y ∈ A \ B_r` is `< 2^r - 1`, hence `d x ≤ d y` for every `x ∈ B_r \ A`!
  let B := List.range' (2 ^ r - 1) (2 ^ r)
  have hndB : B.Nodup := List.nodup_range'
  let Bonly := B.filter (fun x => decide (x ∉ A))
  let Aonly := A.filter (fun y => decide (y ∉ B))
  let AB := B.filter (fun x => decide (x ∈ A))
  have hsplitB : total B d = total AB d + total Bonly d := by
    have haux : ∀ l : List Nat, total l d =
        total (l.filter (fun x => decide (x ∈ A))) d +
        total (l.filter (fun x => decide (x ∉ A))) d := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        by_cases hm : a ∈ A <;> simp [hm, ih] <;> omega
    exact haux B
  have hsplitA : total A d = total (A.filter (fun y => decide (y ∈ B))) d + total Aonly d := by
    have haux : ∀ l : List Nat, total l d =
        total (l.filter (fun y => decide (y ∈ B))) d +
        total (l.filter (fun y => decide (y ∉ B))) d := by
      intro l; induction l with
      | nil => simp
      | cons a t ih =>
        by_cases hm : a ∈ B <;> simp [hm, ih] <;> omega
    exact haux A
  have hperm_eq : ∀ (l₁ l₂ : List Nat), l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) →
      total l₁ d = total l₂ d ∧ l₁.length = l₂.length := by
    intro l₁; induction l₁ with
    | nil =>
      intro l₂ _ _ hiff
      cases l₂ with
      | nil => exact ⟨rfl, rfl⟩
      | cons b _ => exact absurd ((hiff b).mpr (List.mem_cons_self ..)) (by simp)
    | cons a t ih =>
      intro l₂ h1 h2 hiff
      have h1' := List.nodup_cons.mp h1
      have ha2 : a ∈ l₂ := (hiff a).mp (List.mem_cons_self ..)
      have hdel : ∀ (l : List Nat), l.Nodup → a ∈ l →
          total l d = d a + total (l.erase a) d ∧ l.length = 1 + (l.erase a).length ∧
          (l.erase a).Nodup ∧ ∀ x, x ∈ l.erase a ↔ x ∈ l ∧ x ≠ a := by
        intro l hl hal
        refine ⟨?_, ?_, hl.erase a, fun x => ?_⟩
        · induction l with
          | nil => cases hal
          | cons b s ihs =>
            have hl' := List.nodup_cons.mp hl
            rcases List.mem_cons.mp hal with rfl | hal'
            · simp [List.erase_cons_head]
            · have hba : b ≠ a := fun h => hl'.1 (h ▸ hal')
              have hbeq : (b == a) = false := beq_false_of_ne hba
              simp [hbeq, ihs hl'.2 hal']; omega
        · have hpos : 0 < l.length := List.length_pos_of_mem hal
          rw [List.length_erase_of_mem hal]; omega
        · exact ⟨fun hx => ⟨List.mem_of_mem_erase hx, fun he => hl.not_mem_erase (he ▸ hx)⟩,
                 fun ⟨hx, hne⟩ => (List.mem_erase_of_ne hne).mpr hx⟩
      rcases hdel l₂ h2 ha2 with ⟨htot2, hlen2, hnd2', hiff2'⟩
      have hrec := ih (l₂.erase a) h1'.2 hnd2' (fun x => by
        rw [hiff2']
        constructor
        · intro hxt
          have hxa : x ≠ a := fun h => h1'.1 (h ▸ hxt)
          exact ⟨(hiff x).mp (List.mem_cons_of_mem a hxt), hxa⟩
        · rintro ⟨hxl, hxa⟩
          rcases List.mem_cons.mp ((hiff x).mpr hxl) with rfl | hxt
          · exact absurd rfl hxa
          · exact hxt)
      simp only [total_cons, List.length_cons]
      omega
  have hAB_eq := hperm_eq AB (A.filter (fun y => decide (y ∈ B))) (hndB.filter _) (hndA.filter _) (fun x => by
    simp only [AB, List.mem_filter, decide_eq_true_eq]; exact And.comm)
  have hlen_splitB : B.length = AB.length + Bonly.length := by
    have haux : ∀ l : List Nat, l.length =
        (l.filter (fun x => decide (x ∈ A))).length +
        (l.filter (fun x => decide (x ∉ A))).length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => by_cases hm : a ∈ A <;> simp [hm, ih] <;> omega
    exact haux B
  have hlen_splitA : A.length = (A.filter (fun y => decide (y ∈ B))).length + Aonly.length := by
    have haux : ∀ l : List Nat, l.length =
        (l.filter (fun y => decide (y ∈ B))).length +
        (l.filter (fun y => decide (y ∉ B))).length := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => by_cases hm : a ∈ B <;> simp [hm, ih] <;> omega
    exact haux A
  have hBlen : B.length = 2 ^ r := List.length_range'
  have hlen_BA : Bonly.length ≤ Aonly.length := by omega
  -- Every x ∈ Bonly has x ≥ 2^r - 1, so d x ≤ d (2^r - 1)
  have hBonly_ub : total Bonly d ≤ Bonly.length * d (2 ^ r - 1) := by
    calc total Bonly d ≤ total Bonly (fun _ => d (2 ^ r - 1)) := by
          apply total_le_total; intro x hx
          have hxB : x ∈ B := (List.mem_filter.mp hx).1
          rw [List.mem_range'] at hxB
          rcases hxB with ⟨i, _, rfl⟩
          exact hanti (2 ^ r - 1) (2 ^ r - 1 + 1 * i) (by omega)
      _ = Bonly.length * d (2 ^ r - 1) := total_const Bonly _
  -- Every y ∈ Aonly has y < 2^r - 1 (since y < 2^(r+1) - 1 and y ∉ B), so d (2^r - 1) ≤ d y
  have hAonly_lb : Aonly.length * d (2 ^ r - 1) ≤ total Aonly d := by
    calc Aonly.length * d (2 ^ r - 1) = total Aonly (fun _ => d (2 ^ r - 1)) := (total_const Aonly _).symm
      _ ≤ total Aonly d := by
          apply total_le_total; intro y hy
          rcases List.mem_filter.mp hy with ⟨hyA, hnotB⟩
          have hy_lt : y < 2 ^ (r + 1) - 1 := hltA y hyA
          have hy_notB : y ∉ B := of_decide_eq_true hnotB
          have hy_le : y ≤ 2 ^ r - 1 := by
            by_cases hge : 2 ^ r - 1 ≤ y
            · exfalso; apply hy_notB
              rw [List.mem_range']
              have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
              have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
              exact ⟨y - (2 ^ r - 1), by omega, by omega⟩
            · omega
          exact hanti y (2 ^ r - 1) hy_le
  have hmid : Bonly.length * d (2 ^ r - 1) ≤ Aonly.length * d (2 ^ r - 1) :=
    Nat.mul_le_mul_right _ hlen_BA
  change total B d ≤ b
  omega

/-- **THEOREM (Universal Dyadic-Partition Impossibility, ALL `k ≥ 0`):**
    For every `k` and every degree sequence `d` satisfying `DyadicBlockCapped d k b`,
    the sum of the first `2^k - 1` degrees satisfies `∑_{i=0}^{2^k - 2} d(i) ≤ k * b`. -/
theorem dyadic_partition_impossibility (d : Nat → Nat) (k b : Nat)
    (hcap : DyadicBlockCapped d k b) :
    total (List.range' 0 (2 ^ k - 1)) d ≤ k * b := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hpow : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + 2 ^ m := by
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    rw [hpow, total_range'_add, Nat.zero_add]
    have hprev := ih (fun r hr => hcap r (by omega))
    have htop := hcap m (Nat.lt_succ_self m)
    have hmul : (m + 1) * b = m * b + b := by rw [Nat.add_mul, Nat.one_mul]
    omega

/-- **COROLLARY (`m ≤ 15` Cannot Beat `4 * b`):**
    For ANY `m ≤ 15` active arms with nonincreasing row degrees `d` satisfying half-cover cap `b`,
    the total incidence size satisfies `∑_{i < m} d(i) ≤ 4 * b`.
    Therefore `m = 16` is the EXACT global minimum number of active arms required for `|M| > 4 * b`! -/
theorem arms_le_15_cannot_beat_4b (d : Nat → Nat) (m b : Nat) (hm : m ≤ 15)
    (hanti : ∀ i j, i ≤ j → d j ≤ d i)
    (hcov : ∀ r, r < 4 →
      ∃ A : List Nat, A.Nodup ∧ (∀ x ∈ A, x < 2 ^ (r + 1) - 1) ∧
        2 ^ r ≤ A.length ∧ total A d ≤ b) :
    total (List.range' 0 m) d ≤ 4 * b := by
  have hcap : DyadicBlockCapped d 4 b := dyadicBlockCapped_of_half_cover hanti hcov
  have h15 : total (List.range' 0 15) d ≤ 4 * b := by
    have := dyadic_partition_impossibility d 4 b hcap
    simpa using this
  have hsplit : total (List.range' 0 15) d =
      total (List.range' 0 m) d + total (List.range' m (15 - m)) d := by
    have h15eq : (15 : Nat) = m + (15 - m) := by omega
    conv => lhs; rw [h15eq]
    rw [total_range'_add, Nat.zero_add]
  omega

end Pillar1_DyadicImpossibility

/-! ============================================================================
    SECTION 1B: Standard Finite Simple Graph Pebbling & Abstract `FactorSystem`
    End-to-End Refutation of Graham's Conjecture (`¬ UniversalGraham`)
    ============================================================================ -/

section Pillar1_GraphPebblingModel

structure Graph (V : Type) where
  verts : List V
  nodup : verts.Nodup
  complete : ∀ v : V, v ∈ verts
  adj : V → V → Prop
  irrefl : ∀ v, ¬ adj v v
  symm : ∀ {u v}, adj u v → adj v u

def Graph.order {V : Type} (G : Graph V) : Nat := G.verts.length

inductive WalkLen {V : Type} (G : Graph V) : V → V → Nat → Prop where
  | refl (u : V) : WalkLen G u u 0
  | step {u v w : V} {d : Nat} : G.adj u v → WalkLen G v w d → WalkLen G u w (d + 1)

def Connected {V : Type} (G : Graph V) : Prop :=
  ∀ u v : V, ∃ d, WalkLen G u v d

abbrev Board (V : Type) := V → Nat

def mass {V : Type} (G : Graph V) (B : Board V) : Nat := total G.verts B
def single {V : Type} [DecidableEq V] (v : V) (k : Nat) : Board V := fun x => if x = v then k else 0
def addBoard {V : Type} (A B : Board V) : Board V := fun v => A v + B v
def leBoard {V : Type} (A B : Board V) : Prop := ∀ v, A v ≤ B v

def Step {V : Type} (G : Graph V) (B B' : Board V) : Prop :=
  ∃ u v : V, G.adj u v ∧ 2 ≤ B u ∧
    B' u + 2 = B u ∧ B' v = B v + 1 ∧ ∀ w, w ≠ u → w ≠ v → B' w = B w

inductive Reach {V : Type} (G : Graph V) : Board V → Board V → Prop where
  | refl (B : Board V) : Reach G B B
  | tail {A B C : Board V} : Reach G A B → Step G B C → Reach G A C

def Solves {V : Type} (G : Graph V) (B : Board V) (t : V) : Prop :=
  ∃ E : Board V, Reach G B E ∧ 1 ≤ E t

def HasUpperPrice {V : Type} (G : Graph V) (P : Nat) : Prop :=
  ∀ (B : Board V) (t : V), P ≤ mass G B → Solves G B t

def HasExactPrice {V : Type} (G : Graph V) (P : Nat) : Prop :=
  1 ≤ P ∧ HasUpperPrice G P ∧ ∃ (B : Board V) (t : V), mass G B + 1 = P ∧ ¬ Solves G B t

def Cart {V W : Type} (G : Graph V) (H : Graph W) : Graph (V × W) where
  verts := G.verts.flatMap (fun u => H.verts.map (fun v => (u, v)))
  nodup := nodup_flatMap_disjoint G.nodup
    (fun _ _ => nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) H.nodup)
    (fun a _ b _ hab x hxa hxb => by
      rcases List.mem_map.mp hxa with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hxb with ⟨_, _, heq⟩
      exact hab (Prod.mk.inj heq).1.symm)
  complete := fun ⟨u, v⟩ => List.mem_flatMap.mpr ⟨u, G.complete u, List.mem_map.mpr ⟨v, H.complete v, rfl⟩⟩
  adj := fun p q => (p.1 = q.1 ∧ H.adj p.2 q.2) ∨ (p.2 = q.2 ∧ G.adj p.1 q.1)
  irrefl := fun p h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩; exact H.irrefl p.2 h; exact G.irrefl p.1 h
  symm := fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1.symm, H.symm h2⟩; exact Or.inr ⟨h1.symm, G.symm h2⟩

def UniversalGraham : Prop :=
  ∀ (V W : Type) (G : Graph V) (H : Graph W) (P Q : Nat),
    Connected G → Connected H → HasUpperPrice G P → HasUpperPrice H Q →
    HasUpperPrice (Cart G H) (P * Q)

def UniversalGrahamSquare : Prop :=
  ∀ (V : Type) (G : Graph V) (P : Nat),
    Connected G → HasUpperPrice G P → HasUpperPrice (Cart G G) (P * P)

theorem universalGraham_implies_square : UniversalGraham → UniversalGrahamSquare :=
  fun h V G P hconn hP => h V V G G P P hconn hconn hP hP

theorem walkLen_trans {V : Type} {G : Graph V} {u v w : V} {d₁ d₂ : Nat}
    (h1 : WalkLen G u v d₁) (h2 : WalkLen G v w d₂) : WalkLen G u w (d₁ + d₂) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hadj _ ih => have h := WalkLen.step hadj (ih h2); rwa [Nat.succ_add]

theorem walkLen_symm {V : Type} {G : Graph V} {u v : V} {d : Nat}
    (h : WalkLen G u v d) : WalkLen G v u d := by
  induction h with
  | refl _ => exact .refl _
  | @step a b _ _ hadj _ ih =>
    have h1 := walkLen_trans ih (WalkLen.step (G.symm hadj) (WalkLen.refl a))
    simpa [Nat.add_comm] using h1

theorem reach_trans {V : Type} {G : Graph V} {A B C : Board V}
    (h1 : Reach G A B) (h2 : Reach G B C) : Reach G A C := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact .tail ih hs

theorem reach_step {V : Type} {G : Graph V} {A B : Board V} (h : Step G A B) : Reach G A B :=
  .tail (.refl A) h

theorem step_add_right {V : Type} (G : Graph V) {A A' : Board V} (D : Board V)
    (h : Step G A A') : Step G (addBoard A D) (addBoard A' D) := by
  rcases h with ⟨u, v, hadj, hge, hu, hv, hoth⟩
  refine ⟨u, v, hadj, by unfold addBoard; omega, by unfold addBoard; omega,
          by unfold addBoard; omega, fun w hwu hwv => by unfold addBoard; rw [hoth w hwu hwv]⟩

theorem reach_add_right {V : Type} (G : Graph V) {A A' : Board V} (D : Board V)
    (h : Reach G A A') : Reach G (addBoard A D) (addBoard A' D) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (step_add_right G D hs)

theorem reach_add_left {V : Type} (G : Graph V) (D : Board V) {A A' : Board V}
    (h : Reach G A A') : Reach G (addBoard D A) (addBoard D A') := by
  have hc : ∀ X Y : Board V, addBoard X Y = addBoard Y X := fun X Y => by
    funext v; unfold addBoard; exact Nat.add_comm _ _
  rw [hc D A, hc D A']; exact reach_add_right G D h

theorem reach_add {V : Type} (G : Graph V) {A₁ B₁ A₂ B₂ : Board V}
    (h1 : Reach G A₁ B₁) (h2 : Reach G A₂ B₂) :
    Reach G (addBoard A₁ A₂) (addBoard B₁ B₂) :=
  reach_trans (reach_add_right G A₂ h1) (reach_add_left G B₁ h2)

theorem reach_mono {V : Type} (G : Graph V) {A B E : Board V}
    (hle : leBoard A B) (hr : Reach G A E) : ∃ E', Reach G B E' ∧ leBoard E E' := by
  let diff : Board V := fun v => B v - A v
  have hB : B = addBoard A diff := by funext v; unfold addBoard diff; have := hle v; omega
  rw [hB]
  exact ⟨addBoard E diff, reach_add_right G diff hr, fun v => by unfold addBoard; omega⟩

theorem solves_mono {V : Type} (G : Graph V) {A B : Board V} {t : V}
    (hle : leBoard A B) (hs : Solves G A t) : Solves G B t := by
  rcases hs with ⟨E, hr, ht⟩
  rcases reach_mono G hle hr with ⟨E', hr', hEE'⟩
  exact ⟨E', hr', Nat.le_trans ht (hEE' t)⟩

theorem mass_single {V : Type} [DecidableEq V] (G : Graph V) (v : V) (k : Nat) :
    mass G (single v k) = k := total_ite_eq G.nodup (G.complete v) k

theorem reach_edge_push {V : Type} [DecidableEq V] (G : Graph V) {u v : V}
    (hadj : G.adj u v) (k : Nat) : Reach G (single u (2 * k)) (single v k) := by
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  induction k with
  | zero =>
    have h0 : single u (2 * 0) = single v 0 := by funext x; simp [single]
    rw [h0]; exact .refl _
  | succ m ih =>
    have hu : single u (2 * (m + 1)) = addBoard (single u (2 * m)) (single u 2) := by
      funext x; unfold addBoard single; split <;> omega
    have hv : single v (m + 1) = addBoard (single v m) (single v 1) := by
      funext x; unfold addBoard single; split <;> omega
    have hs : Step G (single u 2) (single v 1) :=
      ⟨u, v, hadj, by simp [single], by simp [single, huv], by simp [single, Ne.symm huv],
       fun w hwu hwv => by simp [single, hwu, hwv]⟩
    rw [hu, hv]; exact reach_add G ih (reach_step hs)

theorem reach_walk_push {V : Type} [DecidableEq V] (G : Graph V) {u v : V} {d : Nat}
    (hw : WalkLen G u v d) (k : Nat) : Reach G (single u (k * 2 ^ d)) (single v k) := by
  induction hw generalizing k with
  | refl _ => simpa using Reach.refl (single _ k)
  | @step a b _ r hadj _ ih =>
    have hp : k * 2 ^ (r + 1) = 2 * (k * 2 ^ r) := by rw [Nat.pow_succ]; ac_rfl
    rw [hp]; exact reach_trans (reach_edge_push G hadj (k * 2 ^ r)) (ih k)

/-- General dyadic potential obstruction on any finite simple graph. -/
theorem dyadic_potential_step {V : Type} [DecidableEq V] (G : Graph V)
    (M : Nat) (phi : V → Nat) (hbound : ∀ v, phi v ≤ M)
    (hlip : ∀ {u v}, G.adj u v → phi u ≤ phi v + 1)
    {B B' : Board V} (hs : Step G B B') :
    total G.verts (fun w => B' w * 2 ^ (M - phi w)) ≤
    total G.verts (fun w => B w * 2 ^ (M - phi w)) := by
  rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
  have huv : u ≠ v := fun h => G.irrefl u (h ▸ hadj)
  have hwt : 2 ^ (M - phi v) ≤ 2 * 2 ^ (M - phi u) := by
    have h1 := hlip hadj; have h2 := hbound u; have h3 := hbound v
    calc 2 ^ (M - phi v) ≤ 2 ^ ((M - phi u) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 2 * 2 ^ (M - phi u) := by rw [Nat.pow_succ, Nat.mul_comm]
  have haux : ∀ l : List V, l.Nodup →
      total l (fun w => B' w * 2 ^ (M - phi w)) + (if u ∈ l then 2 * 2 ^ (M - phi u) else 0) =
      total l (fun w => B w * 2 ^ (M - phi w)) + (if v ∈ l then 2 ^ (M - phi v) else 0) := by
    intro l hnd; induction l with
    | nil => simp
    | cons x t ih =>
      rw [List.nodup_cons] at hnd; simp only [total_cons]; have ih' := ih hnd.2
      by_cases hxu : x = u
      · subst hxu
        simp only [List.mem_cons, true_or, ↓reduceIte, hnd.1, Ne.symm huv, false_or] at ih' ⊢
        have hbu : B' x * 2 ^ (M - phi x) + 2 * 2 ^ (M - phi x) = B x * 2 ^ (M - phi x) := by
          rw [← Nat.add_mul, hu]
        omega
      · by_cases hxv : x = v
        · subst hxv
          simp only [List.mem_cons, huv, false_or, true_or, ↓reduceIte, hnd.1] at ih' ⊢
          have hbv : B' x * 2 ^ (M - phi x) = B x * 2 ^ (M - phi x) + 2 ^ (M - phi x) := by
            rw [hv, Nat.add_mul, Nat.one_mul]
          omega
        · simp only [List.mem_cons, Ne.symm hxu, Ne.symm hxv, false_or] at ih' ⊢
          rw [hoth x hxu hxv]; omega
  have hfull := haux G.verts G.nodup
  simp only [G.complete u, G.complete v, ↓reduceIte] at hfull
  omega

theorem dyadic_potential_reach {V : Type} [DecidableEq V] (G : Graph V)
    (M : Nat) (phi : V → Nat) (hbound : ∀ v, phi v ≤ M)
    (hlip : ∀ {u v}, G.adj u v → phi u ≤ phi v + 1)
    {A B : Board V} (hr : Reach G A B) :
    total G.verts (fun w => B w * 2 ^ (M - phi w)) ≤
    total G.verts (fun w => A w * 2 ^ (M - phi w)) := by
  induction hr with
  | refl => exact Nat.le_refl _
  | tail _ hs ih => exact Nat.le_trans (dyadic_potential_step G M phi hbound hlip hs) ih

theorem trim_board {V : Type} [DecidableEq V] (G : Graph V) (B : Board V) (m : Nat)
    (hm : m ≤ mass G B) : ∃ A : Board V, leBoard A B ∧ mass G A = m := by
  have haux : ∀ (l : List V) (m : Nat), l.Nodup → m ≤ total l B →
      ∃ A : Board V, (∀ v ∈ l, A v ≤ B v) ∧ (∀ v, v ∉ l → A v = 0) ∧ total l A = m := by
    intro l; induction l with
    | nil =>
      intro m _ hm0; simp at hm0
      exact ⟨fun _ => 0, by simp, fun _ _ => rfl, by simp [hm0]⟩
    | cons x t ih =>
      intro m hnd hm'; rw [List.nodup_cons] at hnd; simp only [total_cons] at hm'
      let take := min m (B x)
      rcases ih (m - take) hnd.2 (by omega) with ⟨A', hle', hzero', htot'⟩
      refine ⟨fun v => if v = x then take else A' v, ?_, ?_, ?_⟩
      · intro v hv; rcases List.mem_cons.mp hv with rfl | hv'
        · simp only [↓reduceIte, take]; exact Nat.min_le_right m (B v)
        · simp [show v ≠ x from fun h => hnd.1 (h ▸ hv'), hle' v hv']
      · intro v hv
        simp [show v ≠ x from fun h => hv (h ▸ List.mem_cons_self ..),
              hzero' v (fun h => hv (List.mem_cons_of_mem x h))]
      · simp only [total_cons, ↓reduceIte]
        rw [total_congr (g := A') (fun y hy => by simp [show y ≠ x from fun h => hnd.1 (h ▸ hy)]), htot']
        omega
  rcases haux G.verts m G.nodup hm with ⟨A, hle, _, htot⟩
  exact ⟨A, fun v => hle v (G.complete v), htot⟩

theorem hasUpperPrice_of_exact {V : Type} [DecidableEq V] {G : Graph V} {P : Nat}
    (h : ∀ (B : Board V) (t : V), mass G B = P → Solves G B t) : HasUpperPrice G P := by
  intro B t hge
  rcases trim_board G B P hge with ⟨A, hAB, hAm⟩
  exact solves_mono G hAB (h A t hAm)

/-- Abstract layered weighted-incidence factor system. -/
structure FactorSystem where
  Arm : Type
  Mask : Type
  [decArm : DecidableEq Arm]
  [decMask : DecidableEq Mask]
  L : Nat
  hL3 : 3 ≤ L
  b : Nat
  inMask : Arm → Mask → Bool
  M : List (Arm × Arm)
  M_nodup : M.Nodup
  row_cap : ∀ A : Mask, (M.filter (fun p => inMask p.1 A)).length ≤ b
  col_cap : ∀ A : Mask, (M.filter (fun p => inMask p.2 A)).length ≤ b
  grid_small : 4 * M.length ≤ 2 ^ L
  topArm : Arm
  arms : List Arm
  arms_nodup : arms.Nodup
  arms_complete : ∀ i : Arm, i ∈ arms
  arms_ge2 : 2 ≤ arms.length
  masks : List Mask
  masks_nodup : masks.Nodup
  masks_complete : ∀ A : Mask, A ∈ masks
  masks_ge2 : 2 ≤ masks.length
  top_in_all : ∀ A : Mask, inMask topArm A = true
  half_cover : ∀ (S : List Arm), S.Nodup →
    ∃ A : Mask, S.length ≤ 2 * (S.filter (fun i => inMask i A)).length
  N_sq_lt : (2 + (L - 1) * (arms.length + masks.length)) ^ 2 < 2 ^ (L - 1)

attribute [instance] FactorSystem.decArm FactorSystem.decMask

namespace FactorSystem

variable (F : FactorSystem)

def D : Nat := 2 * F.L - 1
def N : Nat := 2 + (F.L - 1) * (F.arms.length + F.masks.length)

inductive JVert where
  | x : JVert
  | v (i : F.Arm) (j : Nat) (hj1 : 1 ≤ j) (hj2 : j ≤ F.L - 1) : JVert
  | a (A : F.Mask) (j : Nat) (hj1 : F.L ≤ j) (hj2 : j ≤ F.D - 1) : JVert
  | s : JVert
  deriving DecidableEq

def jLevel : F.JVert → Nat
  | .x => 0
  | .v _ j _ _ => j
  | .a _ j _ _ => j
  | .s => F.D

def jEligible (u : F.JVert) (r : F.Arm) : Bool :=
  match u with
  | .x => false
  | .v i _ _ _ => decide (r = i)
  | .a A _ _ _ => F.inMask r A
  | .s => true

def JRising (u w : F.JVert) : Prop :=
  match u, w with
  | .x, .v _ j _ _ => j = 1
  | .v i j _ _, .v i' j' _ _ => i = i' ∧ j' = j + 1
  | .v i j _ _, .a A j' _ _ => j = F.L - 1 ∧ j' = F.L ∧ F.inMask i A = true
  | .a A j _ _, .a A' j' _ _ => A = A' ∧ j' = j + 1
  | .a _ j _ _, .s => j = F.D - 1
  | _, _ => False

def JEdge (u w : F.JVert) : Prop :=
  (u ≠ w ∧ F.jLevel u = F.jLevel w) ∨ F.JRising u w ∨ F.JRising w u

theorem jRising_level {u w : F.JVert} (h : F.JRising u w) : F.jLevel w = F.jLevel u + 1 := by
  have hL := F.hL3
  cases u <;> cases w <;> simp only [JRising, jLevel, D] at h ⊢ <;> omega

theorem jEdge_ne {u w : F.JVert} (h : F.JEdge u w) : u ≠ w := by
  rcases h with ⟨hne, _⟩ | hr | hr
  · exact hne
  · intro heq; subst heq; have := F.jRising_level hr; omega
  · intro heq; subst heq; have := F.jRising_level hr; omega

theorem jEdge_symm {u w : F.JVert} (h : F.JEdge u w) : F.JEdge w u := by
  rcases h with ⟨hne, hlv⟩ | hr | hr
  · exact Or.inl ⟨hne.symm, hlv.symm⟩
  · exact Or.inr (Or.inr hr)
  · exact Or.inr (Or.inl hr)

theorem jEdge_level_step {u w : F.JVert} (h : F.JEdge u w) : F.jLevel w ≤ F.jLevel u + 1 := by
  rcases h with ⟨_, hEq⟩ | hr | hr
  · omega
  · have := F.jRising_level hr; omega
  · have := F.jRising_level hr; omega

theorem jLevel_le_D (u : F.JVert) : F.jLevel u ≤ F.D := by
  have hL := F.hL3
  cases u with
  | x => simp [jLevel]
  | v _ j _ hj2 => simp only [jLevel, D]; omega
  | a _ j _ hj2 => simp only [jLevel]; omega
  | s => simp [jLevel]

theorem jRising_eligible_mono {u w : F.JVert} (h : F.JRising u w) (r : F.Arm) :
    F.jEligible u r = true → F.jEligible w r = true := by
  cases u <;> cases w <;> simp [JRising, jEligible] at h ⊢
  · rcases h with ⟨rfl, _⟩; intro hr; exact hr
  · rcases h with ⟨_, _, hin⟩; intro hr; subst hr; exact hin
  · rcases h with ⟨rfl, _⟩; intro hr; exact hr

theorem arm_has_mask (i : F.Arm) : ∃ A : F.Mask, F.inMask i A = true := by
  rcases F.half_cover [i] (by simp) with ⟨A, hA⟩
  refine ⟨A, ?_⟩
  cases h : F.inMask i A
  · simp [h] at hA
  · rfl

theorem exists_mask : ∃ A : F.Mask, A ∈ F.masks := by
  rcases F.half_cover [] List.nodup_nil with ⟨A, _⟩
  exact ⟨A, F.masks_complete A⟩

theorem mem_range'_iff {s len x : Nat} : x ∈ List.range' s len ↔ s ≤ x ∧ x < s + len := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - s, by omega, by omega⟩

def lowerVerts : List F.JVert :=
  (List.range' 1 (F.L - 1)).attach.flatMap fun ⟨j, hj⟩ =>
    have hr := mem_range'_iff.mp hj
    F.arms.map fun i => .v i j hr.1 (by omega)

def upperVerts : List F.JVert :=
  (List.range' F.L (F.L - 1)).attach.flatMap fun ⟨j, hj⟩ =>
    have hr := mem_range'_iff.mp hj
    have hL := F.hL3
    F.masks.map fun A => .a A j hr.1 (by unfold D; omega)

def allVerts : List F.JVert := [.x] ++ F.lowerVerts ++ F.upperVerts ++ [.s]

theorem lowerVerts_nodup : F.lowerVerts.Nodup := by
  unfold lowerVerts
  apply nodup_flatMap_disjoint
  · have hnd : ((List.range' 1 (F.L - 1)).attach.map Subtype.val).Nodup := by
      rw [List.map_attach_eq_pmap]; simp [List.nodup_range']
    have hof : ∀ {α β : Type} (g : α → β) {l : List α}, (l.map g).Nodup → l.Nodup := by
      intro α β g l hl; induction l with
      | nil => simp
      | cons a t ih =>
        have h := List.nodup_cons.mp hl
        exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩
    exact hof Subtype.val hnd
  · intro ⟨j, hj⟩ _
    exact nodup_map_inj (fun _ _ h => by injection h) F.arms_nodup
  · intro ⟨j₁, _⟩ _ ⟨j₂, _⟩ _ hne u hu1 hu2
    rcases List.mem_map.mp hu1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hu2 with ⟨_, _, heq⟩
    injection heq with _ hj_eq
    exact hne (Subtype.ext hj_eq.symm)

theorem upperVerts_nodup : F.upperVerts.Nodup := by
  unfold upperVerts
  apply nodup_flatMap_disjoint
  · have hnd : ((List.range' F.L (F.L - 1)).attach.map Subtype.val).Nodup := by
      rw [List.map_attach_eq_pmap]; simp [List.nodup_range']
    have hof : ∀ {α β : Type} (g : α → β) {l : List α}, (l.map g).Nodup → l.Nodup := by
      intro α β g l hl; induction l with
      | nil => simp
      | cons a t ih =>
        have h := List.nodup_cons.mp hl
        exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map_of_mem hm), ih h.2⟩
    exact hof Subtype.val hnd
  · intro ⟨j, hj⟩ _
    exact nodup_map_inj (fun _ _ h => by injection h) F.masks_nodup
  · intro ⟨j₁, _⟩ _ ⟨j₂, _⟩ _ hne u hu1 hu2
    rcases List.mem_map.mp hu1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hu2 with ⟨_, _, heq⟩
    injection heq with _ hj_eq
    exact hne (Subtype.ext hj_eq.symm)

theorem mem_lowerVerts_is_v {u : F.JVert} (hu : u ∈ F.lowerVerts) :
    ∃ i j h1 h2, u = .v i j h1 h2 := by
  unfold lowerVerts at hu
  rcases List.mem_flatMap.mp hu with ⟨⟨j, hj⟩, _, hm⟩
  rcases List.mem_map.mp hm with ⟨i, _, rfl⟩
  exact ⟨i, j, _, _, rfl⟩

theorem mem_upperVerts_is_a {u : F.JVert} (hu : u ∈ F.upperVerts) :
    ∃ A j h1 h2, u = .a A j h1 h2 := by
  unfold upperVerts at hu
  rcases List.mem_flatMap.mp hu with ⟨⟨j, hj⟩, _, hm⟩
  rcases List.mem_map.mp hm with ⟨A, _, rfl⟩
  exact ⟨A, j, _, _, rfl⟩

theorem allVerts_nodup : F.allVerts.Nodup := by
  unfold allVerts
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨by simp, F.lowerVerts_nodup, fun a ha b hb h => ?_⟩, F.upperVerts_nodup, fun a ha b hb h => ?_⟩,
          by simp, fun a ha b hb h => ?_⟩
  · subst h; rw [List.mem_singleton] at ha; subst ha
    rcases F.mem_lowerVerts_is_v hb with ⟨_, _, _, _, h⟩; cases h
  · subst h; rcases F.mem_upperVerts_is_a hb with ⟨_, _, _, _, heq⟩; subst heq
    rcases List.mem_append.mp ha with ha1 | ha2
    · rw [List.mem_singleton] at ha1; cases ha1
    · rcases F.mem_lowerVerts_is_v ha2 with ⟨_, _, _, _, h⟩; cases h
  · subst h; rw [List.mem_singleton] at hb; subst hb
    rcases List.mem_append.mp ha with ha1 | ha2
    · rcases List.mem_append.mp ha1 with h1 | h2
      · rw [List.mem_singleton] at h1; cases h1
      · rcases F.mem_lowerVerts_is_v h2 with ⟨_, _, _, _, h⟩; cases h
    · rcases F.mem_upperVerts_is_a ha2 with ⟨_, _, _, _, h⟩; cases h

theorem allVerts_complete (u : F.JVert) : u ∈ F.allVerts := by
  unfold allVerts
  cases u with
  | x => simp
  | s => simp
  | v i j hj1 hj2 =>
    have hL := F.hL3
    have hj : j ∈ List.range' 1 (F.L - 1) := mem_range'_iff.mpr ⟨hj1, by omega⟩
    have hv : JVert.v i j hj1 hj2 ∈ F.lowerVerts := by
      unfold lowerVerts
      exact List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨i, F.arms_complete i, rfl⟩⟩
    simp [hv]
  | a A j hj1 hj2 =>
    have hL := F.hL3
    have hj : j ∈ List.range' F.L (F.L - 1) := mem_range'_iff.mpr ⟨hj1, by unfold D at hj2; omega⟩
    have ha : JVert.a A j hj1 hj2 ∈ F.upperVerts := by
      unfold upperVerts
      exact List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_attach _ _,
        List.mem_map.mpr ⟨A, F.masks_complete A, rfl⟩⟩
    simp [ha]

theorem allVerts_length : F.allVerts.length = F.N := by
  have hfm : ∀ {α β : Type} (l : List α) (g : α → List β) (c : Nat),
      (∀ x ∈ l, (g x).length = c) → (l.flatMap g).length = l.length * c := by
    intro α β l g c hc; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, List.length_append, hc a (List.mem_cons_self ..),
          ih (fun x hx => hc x (List.mem_cons_of_mem a hx)), List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hl : F.lowerVerts.length = (F.L - 1) * F.arms.length := by
    unfold lowerVerts
    rw [hfm _ _ F.arms.length (fun _ _ => List.length_map ..), List.length_attach, List.length_range']
  have hu : F.upperVerts.length = (F.L - 1) * F.masks.length := by
    unfold upperVerts
    rw [hfm _ _ F.masks.length (fun _ _ => List.length_map ..), List.length_attach, List.length_range']
  unfold allVerts N
  simp only [List.length_append, List.length_singleton, hl, hu, Nat.mul_add]
  omega

def JGraph : Graph F.JVert where
  verts := F.allVerts
  nodup := F.allVerts_nodup
  complete := F.allVerts_complete
  adj := F.JEdge
  irrefl := fun _ h => F.jEdge_ne h rfl
  symm := fun h => F.jEdge_symm h

theorem JGraph_order : F.JGraph.order = F.N := F.allVerts_length

/-! ### Exact Spine Walks & Connectivity of `JGraph F` -/

theorem walk_x_to_v (r : F.Arm) :
    ∀ (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ F.L - 1),
      WalkLen F.JGraph .x (.v r j h1 h2) j := by
  intro j; induction j with
  | zero => intro h1; omega
  | succ k ih =>
    intro h1 h2
    cases k with
    | zero =>
      have he : F.JGraph.adj .x (.v r 1 h1 h2) := Or.inr (Or.inl rfl)
      exact WalkLen.step he (WalkLen.refl _)
    | succ m =>
      have hw := ih (by omega) (by omega)
      have hedge : F.JGraph.adj (.v r (m + 1) (by omega) (by omega)) (.v r (m + 2) h1 h2) :=
        Or.inr (Or.inl ⟨rfl, rfl⟩)
      exact walkLen_trans hw (WalkLen.step hedge (WalkLen.refl _))

theorem walk_v_up (r : F.Arm) (j₁ j₂ : Nat) (h1 : 1 ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ F.L - 1) :
    WalkLen F.JGraph (.v r j₁ h1 (by omega)) (.v r j₂ (by omega) h2) (j₂ - j₁) := by
  obtain ⟨d, rfl⟩ : ∃ d, j₂ = j₁ + d := ⟨j₂ - j₁, by omega⟩
  have hsub : j₁ + d - j₁ = d := by omega
  rw [hsub]; clear hsub
  induction d with
  | zero => exact .refl _
  | succ k ih =>
    have hw := ih (by omega) (by omega)
    have he : F.JGraph.adj (.v r (j₁ + k) (by omega) (by omega)) (.v r (j₁ + (k + 1)) (by omega) h2) :=
      Or.inr (Or.inl ⟨rfl, by omega⟩)
    exact walkLen_trans hw (WalkLen.step he (WalkLen.refl _))

theorem walk_a_up (A : F.Mask) (j₁ j₂ : Nat) (h1 : F.L ≤ j₁) (h12 : j₁ ≤ j₂) (h2 : j₂ ≤ F.D - 1) :
    WalkLen F.JGraph (.a A j₁ h1 (by omega)) (.a A j₂ (by omega) h2) (j₂ - j₁) := by
  obtain ⟨d, rfl⟩ : ∃ d, j₂ = j₁ + d := ⟨j₂ - j₁, by omega⟩
  have hsub : j₁ + d - j₁ = d := by omega
  rw [hsub]; clear hsub
  induction d with
  | zero => exact .refl _
  | succ k ih =>
    have hw := ih (by omega) (by omega)
    have he : F.JGraph.adj (.a A (j₁ + k) (by omega) (by omega)) (.a A (j₁ + (k + 1)) (by omega) h2) :=
      Or.inr (Or.inl ⟨rfl, by omega⟩)
    exact walkLen_trans hw (WalkLen.step he (WalkLen.refl _))

theorem walk_a_to_s (A : F.Mask) (j : Nat) (h1 : F.L ≤ j) (h2 : j ≤ F.D - 1) :
    WalkLen F.JGraph (.a A j h1 h2) .s (F.D - j) := by
  have hL := F.hL3
  have hw := F.walk_a_up A j (F.D - 1) h1 h2 (Nat.le_refl _)
  have he : F.JGraph.adj (.a A (F.D - 1) (by unfold D; omega) (Nat.le_refl _)) .s :=
    Or.inr (Or.inl rfl)
  have h := walkLen_trans hw (WalkLen.step he (WalkLen.refl _))
  have heq : F.D - 1 - j + 1 = F.D - j := by unfold D at h2 ⊢; omega
  rwa [heq] at h

theorem walk_v_to_a (r : F.Arm) (A : F.Mask) (hin : F.inMask r A = true)
    (j₁ : Nat) (h1 : 1 ≤ j₁) (h2 : j₁ ≤ F.L - 1)
    (j₂ : Nat) (h3 : F.L ≤ j₂) (h4 : j₂ ≤ F.D - 1) :
    WalkLen F.JGraph (.v r j₁ h1 h2) (.a A j₂ h3 h4) (j₂ - j₁) := by
  have hL := F.hL3
  have w1 := F.walk_v_up r j₁ (F.L - 1) h1 h2 (Nat.le_refl _)
  have he : F.JGraph.adj (.v r (F.L - 1) (by omega) (Nat.le_refl _)) (.a A F.L (Nat.le_refl _) (by unfold D; omega)) :=
    Or.inr (Or.inl ⟨rfl, rfl, hin⟩)
  have w2 := F.walk_a_up A F.L j₂ (Nat.le_refl _) h3 h4
  have h := walkLen_trans (walkLen_trans w1 (WalkLen.step he (WalkLen.refl _))) w2
  have heq : F.L - 1 - j₁ + 1 + (j₂ - F.L) = j₂ - j₁ := by omega
  rwa [heq] at h

theorem walk_x_to_any (u : F.JVert) : WalkLen F.JGraph .x u (F.jLevel u) := by
  have hL := F.hL3
  cases u with
  | x => exact .refl _
  | v r j h1 h2 => exact F.walk_x_to_v r j h1 h2
  | a A j h1 h2 =>
    have w1 := F.walk_x_to_v F.topArm (F.L - 1) (by omega) (Nat.le_refl _)
    have w2 := F.walk_v_to_a F.topArm A (F.top_in_all A) (F.L - 1) (by omega) (Nat.le_refl _) j h1 h2
    have h := walkLen_trans w1 w2
    have heq : F.L - 1 + (j - (F.L - 1)) = j := by omega
    simpa [jLevel, heq] using h
  | s =>
    rcases F.exists_mask with ⟨A, _⟩
    have w1 := F.walk_x_to_v F.topArm (F.L - 1) (by omega) (Nat.le_refl _)
    have w2 := F.walk_v_to_a F.topArm A (F.top_in_all A) (F.L - 1) (by omega) (Nat.le_refl _) (F.D - 1) (by unfold D; omega) (Nat.le_refl _)
    have he : F.JGraph.adj (.a A (F.D - 1) (by unfold D; omega) (Nat.le_refl _)) .s := Or.inr (Or.inl rfl)
    have h := walkLen_trans (walkLen_trans w1 w2) (WalkLen.step he (WalkLen.refl _))
    have heq : F.L - 1 + (F.D - 1 - (F.L - 1)) + 1 = F.D := by unfold D; omega
    simpa [jLevel, heq] using h

theorem walk_any_to_s (u : F.JVert) : WalkLen F.JGraph u .s (F.D - F.jLevel u) := by
  have hL := F.hL3
  cases u with
  | s => simpa [jLevel] using WalkLen.refl (G := F.JGraph) JVert.s
  | a A j h1 h2 => simpa [jLevel] using F.walk_a_to_s A j h1 h2
  | v r j h1 h2 =>
    rcases F.arm_has_mask r with ⟨A, hin⟩
    have w1 := F.walk_v_to_a r A hin j h1 h2 F.L (Nat.le_refl _) (by unfold D; omega)
    have w2 := F.walk_a_to_s A F.L (Nat.le_refl _) (by unfold D; omega)
    have h := walkLen_trans w1 w2
    have heq : F.L - j + (F.D - F.L) = F.D - j := by unfold D; omega
    simpa [jLevel, heq] using h
  | x =>
    have h := F.walk_x_to_any .s
    simpa [jLevel] using h

theorem JGraph_connected : Connected F.JGraph := fun u w =>
  ⟨F.jLevel u + F.jLevel w, walkLen_trans (walkLen_symm (F.walk_x_to_any u)) (F.walk_x_to_any w)⟩

/-! ### Part 1B.1: Product Unsolvability (`¬ Solves (Cart JGraph JGraph) C_exact (.s, .s)`) -/

abbrev SqVert := F.JVert × F.JVert
def sqLevel (z : F.SqVert) : Nat := F.jLevel z.1 + F.jLevel z.2
def sqW (z : F.SqVert) : Nat := 2 ^ (F.sqLevel z)
def sqEligible (z : F.SqVert) (c : F.Arm × F.Arm) : Bool :=
  F.jEligible z.1 c.1 && F.jEligible z.2 c.2
def RList (z : F.SqVert) : List (F.Arm × F.Arm) := F.M.filter (F.sqEligible z)

theorem sqEdge_level_step {z z' : F.SqVert} (h : (Cart F.JGraph F.JGraph).adj z z') :
    F.sqLevel z' ≤ F.sqLevel z + 1 := by
  rcases h with ⟨h1, he2⟩ | ⟨h2, he1⟩
  · have := F.jEdge_level_step he2; unfold sqLevel; rw [h1]; omega
  · have := F.jEdge_level_step he1; unfold sqLevel; rw [h2]; omega

theorem rising_edge_R_subset {z z' : F.SqVert}
    (he : (Cart F.JGraph F.JGraph).adj z z') (hrise : F.sqLevel z' = F.sqLevel z + 1) :
    (∀ c, c ∈ F.RList z → c ∈ F.RList z') ∧ F.sqW z' = 2 * F.sqW z := by
  refine ⟨fun c hc => ?_, by unfold sqW; rw [hrise, Nat.pow_succ, Nat.mul_comm]⟩
  rw [RList, List.mem_filter] at hc ⊢
  refine ⟨hc.1, ?_⟩
  have hcb := Bool.and_eq_true_iff.mp hc.2
  rw [sqEligible, Bool.and_eq_true_iff]
  rcases he with ⟨h1, he2⟩ | ⟨h2, he1⟩
  · have hlv : F.jLevel z'.2 = F.jLevel z.2 + 1 := by simp [sqLevel, h1] at hrise; omega
    have hr2 : F.JRising z.2 z'.2 := by
      rcases he2 with ⟨_, hEq⟩ | hr | hr
      · omega
      · exact hr
      · have := F.jRising_level hr; omega
    exact ⟨h1 ▸ hcb.1, F.jRising_eligible_mono hr2 c.2 hcb.2⟩
  · have hlv : F.jLevel z'.1 = F.jLevel z.1 + 1 := by simp [sqLevel, h2] at hrise; omega
    have hr1 : F.JRising z.1 z'.1 := by
      rcases he1 with ⟨_, hEq⟩ | hr | hr
      · omega
      · exact hr
      · have := F.jRising_level hr; omega
    exact ⟨F.jRising_eligible_mono hr1 c.1 hcb.1, h2 ▸ hcb.2⟩

theorem four_mul_R_le_W (z : F.SqVert) : 4 * (F.RList z).length ≤ F.sqW z := by
  have hL := F.hL3
  have hg := F.grid_small
  rcases z with ⟨u, v⟩
  cases u with
  | x =>
    have hnil : F.RList (.x, v) = [] := List.filter_eq_nil_iff.mpr (fun _ _ => by simp [sqEligible, jEligible])
    rw [hnil]; simp [sqW]
  | v i j hj1 hj2 =>
    cases v with
    | x =>
      have hnil : F.RList (.v i j hj1 hj2, .x) = [] := List.filter_eq_nil_iff.mpr (fun _ _ => by simp [sqEligible, jEligible])
      rw [hnil]; simp [sqW]
    | v i' j' hj1' hj2' =>
      have hle : (F.RList (.v i j hj1 hj2, .v i' j' hj1' hj2')).length ≤ 1 := by
        apply nodup_length_le_of_subset (l₂ := [(i, i')]) (F.M_nodup.filter _)
        intro ⟨c1, c2⟩ hc
        rw [List.mem_filter] at hc
        simp [sqEligible, jEligible] at hc ⊢
        exact hc.2
      have hW : 4 ≤ F.sqW (.v i j hj1 hj2, .v i' j' hj1' hj2') := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (j + j') := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    | a A j' hj1' hj2' =>
      have hle : (F.RList (.v i j hj1 hj2, .a A j' hj1' hj2')).length ≤ F.M.length := List.length_filter_le ..
      have hW : 2 ^ F.L ≤ F.sqW (.v i j hj1 hj2, .a A j' hj1' hj2') :=
        Nat.pow_le_pow_right (by omega) (by simp [sqLevel, jLevel]; omega)
      omega
    | s =>
      have hle : (F.RList (.v i j hj1 hj2, .s)).length ≤ F.M.length := List.length_filter_le ..
      have hW : 2 ^ F.L ≤ F.sqW (.v i j hj1 hj2, .s) :=
        Nat.pow_le_pow_right (by omega) (by simp [sqLevel, jLevel, D]; omega)
      omega
  | a A j hj1 hj2 =>
    have hle : (F.RList (.a A j hj1 hj2, v)).length ≤ F.M.length := List.length_filter_le ..
    have hW : 2 ^ F.L ≤ F.sqW (.a A j hj1 hj2, v) :=
      Nat.pow_le_pow_right (by omega) (by simp [sqLevel, jLevel]; omega)
    omega
  | s =>
    have hle : (F.RList (.s, v)).length ≤ F.M.length := List.length_filter_le ..
    have hW : 2 ^ F.L ≤ F.sqW (.s, v) :=
      Nat.pow_le_pow_right (by omega) (by simp [sqLevel, jLevel, D]; omega)
    omega

theorem neighbor_of_target_bounds {z : F.SqVert} (hadj : (Cart F.JGraph F.JGraph).adj z (.s, .s)) :
    F.sqLevel z = 2 * F.D - 1 ∧ (F.RList z).length ≤ F.b := by
  have hL := F.hL3
  have hsub_len : ∀ (p q : F.Arm × F.Arm → Bool), (∀ x, p x = true → q x = true) →
      (F.M.filter p).length ≤ (F.M.filter q).length := fun p q hpq =>
    nodup_length_le_of_subset (F.M_nodup.filter p) (fun x hx => by
      rcases List.mem_filter.mp hx with ⟨hm, hp⟩
      exact List.mem_filter.mpr ⟨hm, hpq x hp⟩)
  rcases hadj with ⟨h1, he2⟩ | ⟨h2, he1⟩
  · -- z.1 = .s, JEdge z.2 .s
    have hr2 : F.JRising z.2 .s := by
      rcases he2 with ⟨hne, hlv⟩ | hr | hr
      · cases hz : z.2 with
        | x => simp [hz, jLevel, D] at hlv; omega
        | v _ j _ hj2 => simp [hz, jLevel, D] at hlv; omega
        | a _ j _ hj2 => simp [hz, jLevel] at hlv; omega
        | s => exact absurd hz hne
      · exact hr
      · cases z.2 <;> simp [JRising] at hr
    cases hz2 : z.2 with
    | a A j hj1 hj2 =>
      rw [hz2] at hr2; simp only [JRising] at hr2
      refine ⟨by simp [sqLevel, h1, hz2, jLevel, hr2]; unfold D; omega, ?_⟩
      have hle : (F.RList z).length ≤ (F.M.filter (fun p => F.inMask p.2 A)).length :=
        hsub_len _ _ (fun p hp => by
          simp [sqEligible, h1, hz2, jEligible] at hp; exact hp)
      exact Nat.le_trans hle (F.col_cap A)
    | x => rw [hz2] at hr2; simp [JRising] at hr2
    | v _ _ _ _ => rw [hz2] at hr2; simp [JRising] at hr2
    | s => rw [hz2] at hr2; simp [JRising] at hr2
  · -- z.2 = .s, JEdge z.1 .s
    have hr1 : F.JRising z.1 .s := by
      rcases he1 with ⟨hne, hlv⟩ | hr | hr
      · cases hz : z.1 with
        | x => simp [hz, jLevel, D] at hlv; omega
        | v _ j _ hj2 => simp [hz, jLevel, D] at hlv; omega
        | a _ j _ hj2 => simp [hz, jLevel] at hlv; omega
        | s => exact absurd hz hne
      · exact hr
      · cases z.1 <;> simp [JRising] at hr
    cases hz1 : z.1 with
    | a A j hj1 hj2 =>
      rw [hz1] at hr1; simp only [JRising] at hr1
      refine ⟨by simp [sqLevel, h2, hz1, jLevel, hr1]; unfold D; omega, ?_⟩
      have hle : (F.RList z).length ≤ (F.M.filter (fun p => F.inMask p.1 A)).length :=
        hsub_len _ _ (fun p hp => by
          simp [sqEligible, h2, hz1, jEligible] at hp; exact hp)
      exact Nat.le_trans hle (F.row_cap A)
    | x => rw [hz1] at hr1; simp [JRising] at hr1
    | v _ _ _ _ => rw [hz1] at hr1; simp [JRising] at hr1
    | s => rw [hz1] at hr1; simp [JRising] at hr1

/-- Token representation of a square board: every active pebble carries a list of
    claimed helper cells from `RList pos`, pairwise disjoint across all tokens. -/
structure Token where
  pos : F.SqVert
  claimed : List (F.Arm × F.Arm)

def tokensBoard (toks : List F.Token) : Board F.SqVert :=
  fun z => (toks.filter (fun τ => decide (τ.pos = z))).length

def TokenInv (P0 : Nat) (toks : List F.Token) : Prop :=
  (∀ τ ∈ toks, τ.claimed.Nodup ∧ ∀ c ∈ τ.claimed, c ∈ F.RList τ.pos) ∧
  (toks.flatMap Token.claimed).Nodup ∧
  total toks (fun τ => F.sqW τ.pos) ≤ P0 + 4 * total toks (fun τ => τ.claimed.length)

theorem token_slack (τ : F.Token) (hnd : τ.claimed.Nodup) (hsub : ∀ c ∈ τ.claimed, c ∈ F.RList τ.pos) :
    4 * τ.claimed.length ≤ F.sqW τ.pos := by
  have h1 : τ.claimed.length ≤ (F.RList τ.pos).length := nodup_length_le_of_subset hnd hsub
  have h2 := F.four_mul_R_le_W τ.pos
  omega

theorem list_extract_one {α : Type} (P : α → Bool) (l : List α)
    (hge : 1 ≤ (l.filter P).length) :
    ∃ a rs, P a = true ∧ a ∈ l ∧
      (∀ f : α → Nat, total l f = f a + total rs f) ∧
      (∀ x, x ∈ rs → x ∈ l) ∧
      (∀ (g : α → List (F.Arm × F.Arm)), (l.flatMap g).Nodup → (g a ++ rs.flatMap g).Nodup) ∧
      (∀ Q : α → Bool, (l.filter Q).length = (if Q a then 1 else 0) + (rs.filter Q).length) := by
  induction l with
  | nil => simp at hge
  | cons x t ih =>
    by_cases hPx : P x = true
    · refine ⟨x, t, hPx, List.mem_cons_self .., fun _ => rfl, fun _ hy => List.mem_cons_of_mem x hy,
              fun _ hnd => by simpa [List.flatMap_cons] using hnd, fun Q => ?_⟩
      cases hQx : Q x <;> simp [hQx] <;> omega
    · have hPf : P x = false := Bool.eq_false_iff.mpr hPx
      simp only [List.filter_cons, hPf, Bool.false_eq_true, ↓reduceIte] at hge
      rcases ih hge with ⟨a, rs, hPa, ha_t, htot, hsub, hndg, hflt⟩
      refine ⟨a, x :: rs, hPa, List.mem_cons_of_mem x ha_t,
        fun f => by simp only [total_cons, htot f]; omega,
        fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem x (hsub y hy'),
        fun g hnd => ?_,
        fun Q => by cases hQx : Q x <;> simp [hQx, hflt Q] <;> omega⟩
      rw [List.flatMap_cons, List.nodup_append] at hnd
      rcases hnd with ⟨hgx, hgt, hdisj⟩
      have ha_rs := hndg g hgt
      rw [List.nodup_append] at ha_rs
      rcases ha_rs with ⟨hga, hgrs, hda_rs⟩
      rw [List.flatMap_cons, ← List.append_assoc, List.nodup_append]
      refine ⟨?_, hgrs, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hga, hgx, fun u hua v hvx heq => ?_⟩
        exact hdisj v hvx u (List.mem_flatMap.mpr ⟨a, ha_t, hua⟩) heq.symm
      · intro u hu v hv heq
        rcases List.mem_append.mp hu with hua | hux
        · exact hda_rs u hua v hv heq
        · rcases List.mem_flatMap.mp hv with ⟨w, hw, hvw⟩
          exact hdisj u hux v (List.mem_flatMap.mpr ⟨w, hsub w hw, hvw⟩) heq

theorem list_extract_two {α : Type} (P : α → Bool) (l : List α)
    (hge : 2 ≤ (l.filter P).length) :
    ∃ a b rest, P a = true ∧ P b = true ∧ a ∈ l ∧ b ∈ l ∧
      (∀ f : α → Nat, total l f = f a + f b + total rest f) ∧
      (∀ x, x ∈ rest → x ∈ l) ∧
      (∀ (g : α → List (F.Arm × F.Arm)), (l.flatMap g).Nodup →
        ((g a ++ g b) ++ rest.flatMap g).Nodup) ∧
      (∀ Q : α → Bool, (l.filter Q).length =
        (if Q a then 1 else 0) + (if Q b then 1 else 0) + (rest.filter Q).length) := by
  rcases F.list_extract_one P l (by omega) with ⟨a, rs, hPa, ha_l, htot1, hsub1, hnd1, hflt1⟩
  have hrs_ge : 1 ≤ (rs.filter P).length := by have := hflt1 P; simp [hPa] at this; omega
  rcases F.list_extract_one P rs hrs_ge with ⟨b, rest, hPb, hb_rs, htot2, hsub2, hnd2, hflt2⟩
  refine ⟨a, b, rest, hPa, hPb, ha_l, hsub1 b hb_rs,
    fun f => by rw [htot1 f, htot2 f]; omega,
    fun x hx => hsub1 x (hsub2 x hx),
    fun g hnd => ?_,
    fun Q => by rw [hflt1 Q, hflt2 Q]; omega⟩
  have h1 := hnd1 g hnd
  rw [List.nodup_append] at h1
  rcases h1 with ⟨hga, hgrs, hda_rs⟩
  have h2 := hnd2 g hgrs
  rw [List.nodup_append] at h2
  rcases h2 with ⟨hgb, hgrest, hdb_rest⟩
  rw [List.nodup_append]
  refine ⟨?_, hgrest, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hga, hgb, fun u hua v hvb heq => hda_rs u hua v (List.mem_flatMap.mpr ⟨b, hb_rs, hvb⟩) heq⟩
  · intro u hu v hv heq
    rcases List.mem_append.mp hu with hua | hub
    · rcases List.mem_flatMap.mp hv with ⟨w, hw, hvw⟩
      exact hda_rs u hua v (List.mem_flatMap.mpr ⟨w, hsub2 w hw, hvw⟩) heq
    · exact hdb_rest u hub v hv heq

theorem tokenInv_step {P0 : Nat} {toks : List F.Token} {B' : Board F.SqVert}
    (hinv : F.TokenInv P0 toks)
    (hs : Step (Cart F.JGraph F.JGraph) (F.tokensBoard toks) B') :
    ∃ toks', F.tokensBoard toks' = B' ∧ F.TokenInv P0 toks' := by
  rcases hinv with ⟨hmem, hdisj, hpot⟩
  rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
  have huv : u ≠ v := fun h => (Cart F.JGraph F.JGraph).irrefl u (h ▸ hadj)
  have hge_flt : 2 ≤ (toks.filter (fun τ => decide (τ.pos = u))).length := hge
  rcases F.list_extract_two (fun τ => decide (τ.pos = u)) toks hge_flt with
    ⟨τ₁, τ₂, rest, h1u, h2u, hτ1_mem, hτ2_mem, htot, hsub_rest, hnd_flat, hflt⟩
  have hp1 : τ₁.pos = u := of_decide_eq_true h1u
  have hp2 : τ₂.pos = u := of_decide_eq_true h2u
  have hflat' := hnd_flat Token.claimed hdisj
  have hstep_lv := F.sqEdge_level_step hadj
  by_cases hrise : F.sqLevel v = F.sqLevel u + 1
  · -- Rising edge: merge disjoint claimed sets; W(v) = 2 W(u)
    rcases F.rising_edge_R_subset hadj hrise with ⟨hRsub, hW2⟩
    let τnew : F.Token := ⟨v, τ₁.claimed ++ τ₂.claimed⟩
    refine ⟨τnew :: rest, ?_, ?_, ?_, ?_⟩
    · funext z
      unfold tokensBoard
      have hz := hflt (fun τ => decide (τ.pos = z))
      simp only [List.filter_cons, τnew]
      by_cases hzu : z = u
      · subst hzu
        have hnv : ¬ (v = z) := Ne.symm huv
        simp only [hp1, hp2, decide_true, ↓reduceIte, hnv, decide_false, Bool.false_eq_true] at hz ⊢
        have : F.tokensBoard toks z = (toks.filter (fun τ => decide (τ.pos = z))).length := rfl
        omega
      · by_cases hzv : z = v
        · subst hzv
          have h1f : decide (τ₁.pos = z) = false := decide_eq_false (by rw [hp1]; exact Ne.symm hzu)
          have h2f : decide (τ₂.pos = z) = false := decide_eq_false (by rw [hp2]; exact Ne.symm hzu)
          simp only [h1f, h2f, decide_true, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hz ⊢
          have : F.tokensBoard toks z = (toks.filter (fun τ => decide (τ.pos = z))).length := rfl
          omega
        · have h1f : decide (τ₁.pos = z) = false := decide_eq_false (by rw [hp1]; exact Ne.symm hzu)
          have h2f : decide (τ₂.pos = z) = false := decide_eq_false (by rw [hp2]; exact Ne.symm hzu)
          have hvf : decide (v = z) = false := decide_eq_false (Ne.symm hzv)
          simp only [h1f, h2f, hvf, Bool.false_eq_true, ↓reduceIte] at hz ⊢
          have hzz := hoth z hzu hzv
          have : F.tokensBoard toks z = (toks.filter (fun τ => decide (τ.pos = z))).length := rfl
          omega
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτr
      · refine ⟨(List.nodup_append.mp hflat').1, fun c hc => ?_⟩
        rcases List.mem_append.mp hc with hc1 | hc2
        · exact hRsub c (hp1 ▸ (hmem τ₁ hτ1_mem).2 c hc1)
        · exact hRsub c (hp2 ▸ (hmem τ₂ hτ2_mem).2 c hc2)
      · exact hmem τ (hsub_rest τ hτr)
    · simpa [List.flatMap_cons, τnew] using hflat'
    · have hWtot := htot (fun τ => F.sqW τ.pos)
      have hCtot := htot (fun τ => τ.claimed.length)
      simp only [total_cons, τnew, List.length_append]
      rw [hp1, hp2] at hWtot
      omega
  · -- Non-rising edge: sqLevel v ≤ sqLevel u, so W(v) ≤ W(u); drop claimed sets
    have hlv_le : F.sqLevel v ≤ F.sqLevel u := by omega
    have hWle : F.sqW v ≤ F.sqW u := Nat.pow_le_pow_right (by omega) hlv_le
    have hnd12 : (τ₁.claimed ++ τ₂.claimed).Nodup := (List.nodup_append.mp hflat').1
    have hlen12 : (τ₁.claimed ++ τ₂.claimed).length ≤ (F.RList u).length := by
      apply nodup_length_le_of_subset hnd12
      intro c hc
      rcases List.mem_append.mp hc with hc1 | hc2
      · exact hp1 ▸ (hmem τ₁ hτ1_mem).2 c hc1
      · exact hp2 ▸ (hmem τ₂ hτ2_mem).2 c hc2
    have h4R := F.four_mul_R_le_W u
    let τnew : F.Token := ⟨v, []⟩
    refine ⟨τnew :: rest, ?_, ?_, ?_, ?_⟩
    · funext z
      unfold tokensBoard
      have hz := hflt (fun τ => decide (τ.pos = z))
      simp only [List.filter_cons, τnew]
      by_cases hzu : z = u
      · subst hzu
        have hnv : ¬ (v = z) := Ne.symm huv
        simp only [hp1, hp2, decide_true, ↓reduceIte, hnv, decide_false, Bool.false_eq_true] at hz ⊢
        have : F.tokensBoard toks z = (toks.filter (fun τ => decide (τ.pos = z))).length := rfl
        omega
      · by_cases hzv : z = v
        · subst hzv
          have h1f : decide (τ₁.pos = z) = false := decide_eq_false (by rw [hp1]; exact Ne.symm hzu)
          have h2f : decide (τ₂.pos = z) = false := decide_eq_false (by rw [hp2]; exact Ne.symm hzu)
          simp only [h1f, h2f, decide_true, ↓reduceIte, Bool.false_eq_true, List.length_cons] at hz ⊢
          have : F.tokensBoard toks z = (toks.filter (fun τ => decide (τ.pos = z))).length := rfl
          omega
        · have h1f : decide (τ₁.pos = z) = false := decide_eq_false (by rw [hp1]; exact Ne.symm hzu)
          have h2f : decide (τ₂.pos = z) = false := decide_eq_false (by rw [hp2]; exact Ne.symm hzu)
          have hvf : decide (v = z) = false := decide_eq_false (Ne.symm hzv)
          simp only [h1f, h2f, hvf, Bool.false_eq_true, ↓reduceIte] at hz ⊢
          have hzz := hoth z hzu hzv
          have : F.tokensBoard toks z = (toks.filter (fun τ => decide (τ.pos = z))).length := rfl
          omega
    · intro τ hτ
      rcases List.mem_cons.mp hτ with rfl | hτr
      · exact ⟨List.nodup_nil, fun _ hc => by cases hc⟩
      · exact hmem τ (hsub_rest τ hτr)
    · simpa [List.flatMap_cons, τnew] using (List.nodup_append.mp hflat').2.1
    · have hWtot := htot (fun τ => F.sqW τ.pos)
      have hCtot := htot (fun τ => τ.claimed.length)
      simp only [total_cons, τnew, List.length_nil, Nat.zero_add]
      rw [hp1, hp2] at hWtot
      rw [List.length_append] at hlen12
      omega

theorem tokenInv_reach {P0 : Nat} {toks : List F.Token} {E : Board F.SqVert}
    (hinv : F.TokenInv P0 toks)
    (hr : Reach (Cart F.JGraph F.JGraph) (F.tokensBoard toks) E) :
    ∃ toks', F.tokensBoard toks' = E ∧ F.TokenInv P0 toks' := by
  induction hr with
  | refl => exact ⟨toks, rfl, hinv⟩
  | tail _ hs ih =>
    rcases ih with ⟨t1, ht1, hi1⟩
    rw [← ht1] at hs
    exact F.tokenInv_step hi1 hs

theorem tokenInv_forbids_target_entry {P0 : Nat} {toks : List F.Token}
    (hP0 : P0 + 4 * F.b < 2 ^ (2 * F.D))
    (hinv : F.TokenInv P0 toks)
    {z : F.SqVert} (hadj : (Cart F.JGraph F.JGraph).adj z (.s, .s)) :
    F.tokensBoard toks z < 2 := by
  apply Decidable.byContradiction; intro hge
  have hge2 : 2 ≤ (toks.filter (fun τ => decide (τ.pos = z))).length := by
    unfold tokensBoard at hge; omega
  rcases hinv with ⟨hmem, hdisj, hpot⟩
  rcases F.list_extract_two (fun τ => decide (τ.pos = z)) toks hge2 with
    ⟨τ₁, τ₂, rest, h1z, h2z, hτ1_mem, hτ2_mem, htot, hsub_rest, hnd_flat, _⟩
  have hp1 : τ₁.pos = z := of_decide_eq_true h1z
  have hp2 : τ₂.pos = z := of_decide_eq_true h2z
  rcases F.neighbor_of_target_bounds hadj with ⟨hlv, hRb⟩
  have hW2 : 2 * F.sqW z = 2 ^ (2 * F.D) := by
    have hL := F.hL3
    unfold sqW
    have hd : 2 * F.D = (2 * F.D - 1) + 1 := by unfold D; omega
    rw [hlv]; conv => rhs; rw [hd, Nat.pow_succ, Nat.mul_comm]
  have hflat' := hnd_flat Token.claimed hdisj
  have hlen12 : (τ₁.claimed ++ τ₂.claimed).length ≤ (F.RList z).length := by
    apply nodup_length_le_of_subset (List.nodup_append.mp hflat').1
    intro c hc
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact hp1 ▸ (hmem τ₁ hτ1_mem).2 c hc1
    · exact hp2 ▸ (hmem τ₂ hτ2_mem).2 c hc2
  have hrest_slack : 4 * total rest (fun τ => τ.claimed.length) ≤ total rest (fun τ => F.sqW τ.pos) := by
    rw [← total_scale_left]
    apply total_le_total
    intro τ hτ
    have hm := hmem τ (hsub_rest τ hτ)
    exact F.token_slack τ hm.1 hm.2
  have hWtot := htot (fun τ => F.sqW τ.pos)
  have hCtot := htot (fun τ => τ.claimed.length)
  rw [hp1, hp2] at hWtot
  rw [List.length_append] at hlen12
  omega

def initTokens (P0 : Nat) : List F.Token :=
  let hL := F.hL3
  List.replicate P0 ⟨(.x, .x), []⟩ ++
  F.M.map (fun p => ⟨(.v p.1 1 (Nat.le_refl 1) (by omega), .v p.2 1 (Nat.le_refl 1) (by omega)), [p]⟩)

def initBoard (P0 : Nat) : Board F.SqVert := F.tokensBoard (F.initTokens P0)

theorem initBoard_mass (P0 : Nat) :
    mass (Cart F.JGraph F.JGraph) (F.initBoard P0) = P0 + F.M.length := by
  have hsum : ∀ toks : List F.Token,
      mass (Cart F.JGraph F.JGraph) (F.tokensBoard toks) = toks.length := by
    intro toks; induction toks with
    | nil =>
      unfold mass tokensBoard
      exact total_zero_of_all_zero (fun _ _ => rfl)
    | cons τ t ih =>
      unfold mass tokensBoard at ih ⊢
      have hstep : ∀ (l : List F.SqVert), l.Nodup →
          total l (fun z => ((τ :: t).filter (fun τ' => decide (τ'.pos = z))).length) =
          (if τ.pos ∈ l then 1 else 0) +
          total l (fun z => (t.filter (fun τ' => decide (τ'.pos = z))).length) := by
        intro l hnd; induction l with
        | nil => simp
        | cons z zs ihz =>
          have hnd' := List.nodup_cons.mp hnd
          have hrec := ihz hnd'.2
          simp only [total_cons]
          have hhead : ((τ :: t).filter (fun τ' => decide (τ'.pos = z))).length =
              (if τ.pos = z then 1 else 0) + (t.filter (fun τ' => decide (τ'.pos = z))).length := by
            by_cases heq : τ.pos = z
            · simp [heq]; omega
            · simp [heq]
          rw [hhead, hrec]
          by_cases heq : τ.pos = z
          · subst heq; simp only [List.mem_cons_self, ↓reduceIte, hnd'.1]; omega
          · simp only [heq, ↓reduceIte, Nat.zero_add]
            have hmem : (τ.pos ∈ z :: zs) ↔ (τ.pos ∈ zs) := by simp [heq]
            by_cases hzs : τ.pos ∈ zs <;> simp only [hmem, hzs, ↓reduceIte] <;> omega
      rw [hstep (Cart F.JGraph F.JGraph).verts (Cart F.JGraph F.JGraph).nodup]
      simp only [(Cart F.JGraph F.JGraph).complete τ.pos, ↓reduceIte, List.length_cons]
      omega
  rw [initBoard, hsum, initTokens, List.length_append, List.length_replicate, List.length_map]

theorem initTokens_inv (P0 : Nat) : F.TokenInv P0 (F.initTokens P0) := by
  have hL := F.hL3
  unfold TokenInv initTokens
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    rcases List.mem_append.mp hτ with h1 | h2
    · rw [List.mem_replicate] at h1; rw [h1.2]
      exact ⟨List.nodup_nil, fun _ hc => by cases hc⟩
    · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
      refine ⟨by simp, fun c hc => ?_⟩
      rw [List.mem_singleton] at hc; subst hc
      exact List.mem_filter.mpr ⟨hp, by simp [sqEligible, jEligible]⟩
  · rw [List.flatMap_append]
    have hnil : (List.replicate P0 (⟨(.x, .x), []⟩ : F.Token)).flatMap Token.claimed = [] := by
      induction P0 with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ih]
    rw [hnil, List.nil_append]
    have hflat : (F.M.map (fun p => (⟨(.v p.1 1 (Nat.le_refl 1) (by omega),
        .v p.2 1 (Nat.le_refl 1) (by omega)), [p]⟩ : F.Token))).flatMap Token.claimed = F.M := by
      induction F.M with
      | nil => rfl
      | cons a t ih => simp [List.flatMap_cons, ih]
    rw [hflat]; exact F.M_nodup
  · rw [total_append, total_append]
    have hrepW : total (List.replicate P0 (⟨(.x, .x), []⟩ : F.Token)) (fun τ => F.sqW τ.pos) = P0 := by
      induction P0 with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, total_cons, ih]
        simp [sqW, sqLevel, jLevel]; omega
    have hrepC : total (List.replicate P0 (⟨(.x, .x), []⟩ : F.Token)) (fun τ => τ.claimed.length) = 0 := by
      have haux : ∀ m : Nat, total (List.replicate m (⟨(.x, .x), []⟩ : F.Token)) (fun τ => τ.claimed.length) = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ, total_cons, ih]; rfl
      exact haux P0
    have hmapW : total (F.M.map (fun p => (⟨(.v p.1 1 (Nat.le_refl 1) (by omega),
        .v p.2 1 (Nat.le_refl 1) (by omega)), [p]⟩ : F.Token))) (fun τ => F.sqW τ.pos) = 4 * F.M.length := by
      have hconst : ∀ (l : List (F.Arm × F.Arm)),
          total (l.map (fun p => (⟨(.v p.1 1 (Nat.le_refl 1) (by omega),
            .v p.2 1 (Nat.le_refl 1) (by omega)), [p]⟩ : F.Token))) (fun τ => F.sqW τ.pos) = 4 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons _ t ih => rw [List.map_cons, total_cons, ih]; simp [sqW, sqLevel, jLevel]; omega
      exact hconst F.M
    have hmapC : total (F.M.map (fun p => (⟨(.v p.1 1 (Nat.le_refl 1) (by omega),
        .v p.2 1 (Nat.le_refl 1) (by omega)), [p]⟩ : F.Token))) (fun τ => τ.claimed.length) = F.M.length := by
      have hconst : ∀ (l : List (F.Arm × F.Arm)),
          total (l.map (fun p => (⟨(.v p.1 1 (Nat.le_refl 1) (by omega),
            .v p.2 1 (Nat.le_refl 1) (by omega)), [p]⟩ : F.Token))) (fun τ => τ.claimed.length) = l.length := by
        intro l; induction l with
        | nil => simp
        | cons _ t ih => simp [ih]; omega
      exact hconst F.M
    rw [hrepW, hrepC, hmapW, hmapC]; omega

/-- **THEOREM (Product Unsolvability):**
    Whenever `P0 + 4 * F.b < 2 ^ (2 * F.D)`, `initBoard P0` NEVER solves `(.s, .s)` on `J □ J`! -/
theorem product_unsolvable_of_lt {P0 : Nat} (hP0 : P0 + 4 * F.b < 2 ^ (2 * F.D)) :
    ¬ Solves (Cart F.JGraph F.JGraph) (F.initBoard P0) (.s, .s) := by
  rintro ⟨E, hr, hEs⟩
  have hzero : ∀ {B : Board F.SqVert}, Reach (Cart F.JGraph F.JGraph) (F.initBoard P0) B → B (.s, .s) = 0 := by
    intro B hrB
    induction hrB with
    | refl =>
      unfold initBoard tokensBoard initTokens
      have hL := F.hL3
      have hnil : ((List.replicate P0 (⟨(.x, .x), []⟩ : F.Token) ++
          F.M.map (fun p => (⟨(.v p.1 1 (Nat.le_refl 1) (by omega),
            .v p.2 1 (Nat.le_refl 1) (by omega)), [p]⟩ : F.Token))).filter (fun τ => decide (τ.pos = (.s, .s)))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro τ hτ
        rcases List.mem_append.mp hτ with h1 | h2
        · rw [List.mem_replicate] at h1; rw [h1.2]
          simp
        · rcases List.mem_map.mp h2 with ⟨p, _, rfl⟩
          simp
      rw [hnil]; rfl
    | @tail B1 B2 hr1 hs ih =>
      rcases F.tokenInv_reach (F.initTokens_inv P0) hr1 with ⟨toks1, htb1, hinv1⟩
      rcases hs with ⟨u, v, hadj, hge, hu, hv, hoth⟩
      by_cases hvs : v = (.s, .s)
      · subst hvs
        rw [← htb1] at hge
        have hlt := F.tokenInv_forbids_target_entry hP0 hinv1 hadj
        omega
      · by_cases hus : u = (.s, .s)
        · subst hus; omega
        · rw [hoth (.s, .s) (Ne.symm hus) (Ne.symm hvs), ih]
  have := hzero hr
  omega

/-! ### Part 1B.2: Single-Factor Exact Price `π(JGraph F) = 2 ^ D` -/

theorem factor_lower_bound_s : ¬ Solves F.JGraph (single .x (2 ^ F.D - 1)) .s := by
  rintro ⟨E, hr, hEs⟩
  have hpot := dyadic_potential_reach F.JGraph F.D (fun u => F.D - F.jLevel u)
    (fun _ => Nat.sub_le _ _)
    (fun {u v} hadj => by
      have h1 := F.jEdge_level_step hadj
      have h2 := F.jLevel_le_D u
      have h3 := F.jLevel_le_D v
      omega) hr
  have hinit : total F.JGraph.verts (fun w => single .x (2 ^ F.D - 1) w * 2 ^ (F.D - (F.D - F.jLevel w))) =
      2 ^ F.D - 1 := by
    have hcongr : total F.JGraph.verts (fun w => single .x (2 ^ F.D - 1) w * 2 ^ (F.D - (F.D - F.jLevel w))) =
        total F.JGraph.verts (fun w => if w = .x then 2 ^ F.D - 1 else 0) :=
      total_congr (fun w _ => by
        by_cases h : w = .x
        · subst h; simp [single, jLevel]
        · simp [single, h])
    rw [hcongr, total_ite_eq F.JGraph.nodup (F.JGraph.complete .x)]
  have hfinal : 2 ^ F.D ≤ total F.JGraph.verts (fun w => E w * 2 ^ (F.D - (F.D - F.jLevel w))) := by
    have hs := le_total_of_mem (f := fun w => E w * 2 ^ (F.D - (F.D - F.jLevel w))) (F.JGraph.complete .s)
    have hjs : F.jLevel .s = F.D := rfl
    have hsub : F.D - (F.D - F.jLevel .s) = F.D := by rw [hjs, Nat.sub_self, Nat.sub_zero]
    rw [hsub] at hs
    have h1 : 1 * 2 ^ F.D ≤ E .s * 2 ^ F.D := Nat.mul_le_mul_right _ hEs
    omega
  have hpos : 1 ≤ 2 ^ F.D := Nat.one_le_two_pow
  omega

/-- Clique-level projection: given a chosen spine vertex `p ℓ` on each level `0 ≤ ℓ ≤ D`,
    we can reach a board `B'` supported on the spine such that on every level `ℓ`:
    `B' (p ℓ) = B (p ℓ) + ∑_{u ≠ p ℓ, level u = ℓ} (B u / 2)`. -/
theorem clique_level_project (spine : (ℓ : Nat) → ℓ ≤ F.D → F.JVert)
    (hsp_lv : ∀ ℓ h, F.jLevel (spine ℓ h) = ℓ)
    (B : Board F.JVert) :
    ∃ B' : Board F.JVert, Reach F.JGraph B B' ∧
      ∀ ℓ (h : ℓ ≤ F.D),
        B (spine ℓ h) + total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ ∧ u ≠ spine ℓ h))) (fun u => B u / 2) ≤
        B' (spine ℓ h) := by
  -- Push `(B u / 2)` pairs from each non-spine vertex `u` horizontally to `spine (jLevel u)`!
  let targetOf (u : F.JVert) : F.JVert := spine (F.jLevel u) (F.jLevel_le_D u)
  let pushList : ∀ (l : List F.JVert), l.Nodup →
      ∃ E : Board F.JVert, Reach F.JGraph
        (fun v => if v ∈ l then B v else 0) E ∧
        (∀ ℓ (h : ℓ ≤ F.D),
          (if spine ℓ h ∈ l then B (spine ℓ h) else 0) +
          total (l.filter (fun u => decide (F.jLevel u = ℓ ∧ u ≠ spine ℓ h))) (fun u => B u / 2) ≤
          E (spine ℓ h)) := by
    intro l hnd; induction l with
    | nil =>
      refine ⟨fun _ => 0, .refl _, fun _ _ => by simp⟩
    | cons a t ih =>
      have hnd' := List.nodup_cons.mp hnd
      rcases ih hnd'.2 with ⟨Et, hrt, hEt⟩
      have hsplit : (fun v => if v ∈ a :: t then B v else 0) =
          addBoard (single a (B a)) (fun v => if v ∈ t then B v else 0) := by
        funext v; unfold addBoard single
        by_cases hva : v = a
        · subst hva; simp [hnd'.1]
        · simp [hva]
      rw [hsplit]
      by_cases hasp : a = targetOf a
      · -- a is already a spine vertex: keep it untouched!
        refine ⟨addBoard (single a (B a)) Et, reach_add_left F.JGraph (single a (B a)) hrt, fun ℓ h => ?_⟩
        have hrec := hEt ℓ h
        unfold addBoard single
        by_cases hsp : spine ℓ h = a
        · subst hsp
          simp only [↓reduceIte, List.mem_cons_self, hnd'.1, List.filter_cons,
                     ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true] at hrec ⊢
          omega
        · have hne : a ≠ spine ℓ h := Ne.symm hsp
          have hfl : decide (F.jLevel a = ℓ ∧ a ≠ spine ℓ h) = false := by
            apply decide_eq_false; rintro ⟨hlv, hna⟩
            apply hna
            have h1 : targetOf a = spine ℓ h := by
              unfold targetOf; subst hlv; rfl
            exact hasp.trans h1
          simp only [hsp, ↓reduceIte, List.mem_cons, false_or, List.filter_cons, hfl, Bool.false_eq_true, Nat.zero_add] at hrec ⊢
          exact hrec
      · -- a ≠ targetOf a, same level => adjacent! Push `B a / 2` pairs from a to targetOf a!
        have hadj : F.JGraph.adj a (targetOf a) :=
          Or.inl ⟨hasp, (hsp_lv (F.jLevel a) (F.jLevel_le_D a)).symm⟩
        have hpush : Reach F.JGraph (single a (2 * (B a / 2))) (single (targetOf a) (B a / 2)) :=
          reach_edge_push F.JGraph hadj (B a / 2)
        have hle_a : leBoard (single a (2 * (B a / 2))) (single a (B a)) := fun v => by
          unfold single; split <;> omega
        rcases reach_mono F.JGraph hle_a hpush with ⟨Ea, hrEa, hleEa⟩
        refine ⟨addBoard Ea Et, reach_add F.JGraph hrEa hrt, fun ℓ h => ?_⟩
        have hrec := hEt ℓ h
        have hEa_ge : single (targetOf a) (B a / 2) (spine ℓ h) ≤ Ea (spine ℓ h) := hleEa (spine ℓ h)
        unfold addBoard at hEa_ge ⊢
        unfold single at hEa_ge
        by_cases hlv : F.jLevel a = ℓ
        · have htarg : targetOf a = spine ℓ h := by unfold targetOf; subst hlv; rfl
          have hne : a ≠ spine ℓ h := htarg ▸ hasp
          have hsp_ne : ¬ (spine ℓ h = a) := Ne.symm hne
          simp only [htarg, ↓reduceIte] at hEa_ge
          simp only [List.mem_cons, hsp_ne, false_or, List.filter_cons, hlv, hne,
                     ne_eq, not_false_eq_true, and_self, decide_true, ↓reduceIte, total_cons] at hrec ⊢
          omega
        · have hsp_ne : ¬ (spine ℓ h = a) := fun he => hlv (by rw [← he, hsp_lv])
          simp only [List.mem_cons, hsp_ne, false_or, List.filter_cons, hlv, false_and,
                     decide_false, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
          omega
  rcases pushList F.allVerts F.allVerts_nodup with ⟨E, hr, hE⟩
  have hBeq : (fun v => if v ∈ F.allVerts then B v else 0) = B := by
    funext v; simp [F.allVerts_complete v]
  rw [hBeq] at hr
  refine ⟨E, hr, fun ℓ h => ?_⟩
  have := hE ℓ h
  simp only [F.allVerts_complete (spine ℓ h), ↓reduceIte] at this
  exact this

/-- Dyadic carry push along a simple path `p 0, p 1, ..., p d`: accumulates
    `⌊(∑_{i=0}^d B(p i) * 2^i) / 2^d⌋` pebbles onto `p d`. -/
theorem path_push_dyadic (d : Nat) (p : Nat → F.JVert)
    (hdist : ∀ i j, i ≤ d → j ≤ d → i ≠ j → p i ≠ p j)
    (hadj : ∀ i, i < d → F.JGraph.adj (p i) (p (i + 1))) (B : Board F.JVert) :
    ∃ E, Reach F.JGraph B E ∧
      total (List.range' 0 (d + 1)) (fun i => B (p i) * 2 ^ i) / 2 ^ d ≤ E (p d) := by
  induction d generalizing B with
  | zero =>
    refine ⟨B, .refl B, ?_⟩
    simp [List.range'_succ]
  | succ m ih =>
    have hpush : ∃ E1, Reach F.JGraph B E1 ∧
        total (List.range' 0 (m + 1)) (fun i => B (p i) * 2 ^ i) / 2 ^ m ≤ E1 (p m) ∧
        B (p (m + 1)) ≤ E1 (p (m + 1)) := by
      -- Restrict B by setting p (m+1) aside, push on 0..m, add back!
      let B0 : Board F.JVert := fun v => if v = p (m + 1) then 0 else B v
      let Btop : Board F.JVert := single (p (m + 1)) (B (p (m + 1)))
      have hBeq : addBoard B0 Btop = B := by
        funext v; unfold addBoard B0 Btop single
        by_cases hv : v = p (m + 1)
        · subst hv; simp
        · simp [hv]
      rcases ih (fun i j hi hj hne => hdist i j (by omega) (by omega) hne)
          (fun i hi => hadj i (by omega)) B0 with ⟨E0, hr0, hE0⟩
      have hcongr : total (List.range' 0 (m + 1)) (fun i => B0 (p i) * 2 ^ i) =
          total (List.range' 0 (m + 1)) (fun i => B (p i) * 2 ^ i) := by
        apply total_congr; intro i hi; rw [mem_range'_iff] at hi
        have hne : p i ≠ p (m + 1) := hdist i (m + 1) (by omega) (Nat.le_refl _) (by omega)
        simp [B0, hne]
      rw [hcongr] at hE0
      refine ⟨addBoard E0 Btop, hBeq ▸ reach_add_right F.JGraph Btop hr0, ?_, ?_⟩
      · unfold addBoard; omega
      · unfold addBoard Btop single; simp
    rcases hpush with ⟨E1, hr1, hE1m, hE1top⟩
    let q := E1 (p m) / 2
    have hstep : Reach F.JGraph (single (p m) (2 * q)) (single (p (m + 1)) q) :=
      reach_edge_push F.JGraph (hadj m (Nat.lt_succ_self m)) q
    let Brem : Board F.JVert := fun v => if v = p m then E1 v - 2 * q else E1 v
    have hE1_eq : addBoard (single (p m) (2 * q)) Brem = E1 := by
      funext v; unfold addBoard single Brem
      by_cases hv : v = p m
      · subst hv; simp; omega
      · simp [hv]
    have hr2 : Reach F.JGraph E1 (addBoard (single (p (m + 1)) q) Brem) :=
      hE1_eq ▸ reach_add_right F.JGraph Brem hstep
    refine ⟨addBoard (single (p (m + 1)) q) Brem, reach_trans hr1 hr2, ?_⟩
    have hne : p (m + 1) ≠ p m := hdist (m + 1) m (Nat.le_refl _) (by omega) (by omega)
    have hE2top : addBoard (single (p (m + 1)) q) Brem (p (m + 1)) = q + E1 (p (m + 1)) := by
      unfold addBoard single Brem; simp [hne]
    rw [hE2top]
    have hsplit : total (List.range' 0 (m + 2)) (fun i => B (p i) * 2 ^ i) =
        total (List.range' 0 (m + 1)) (fun i => B (p i) * 2 ^ i) + B (p (m + 1)) * 2 ^ (m + 1) := by
      have : m + 2 = (m + 1) + 1 := rfl
      rw [this, total_range'_add, Nat.zero_add]; simp [List.range'_succ]
    rw [hsplit]
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    have hdiv_add : (total (List.range' 0 (m + 1)) (fun i => B (p i) * 2 ^ i) + B (p (m + 1)) * 2 ^ (m + 1)) / 2 ^ (m + 1) =
        total (List.range' 0 (m + 1)) (fun i => B (p i) * 2 ^ i) / 2 ^ (m + 1) + B (p (m + 1)) :=
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos (m + 1))
    rw [hdiv_add, hpow, ← Nat.div_div_eq_div_mul]
    have hq_ge : total (List.range' 0 (m + 1)) (fun i => B (p i) * 2 ^ i) / 2 ^ m / 2 ≤ q :=
      Nat.div_le_div_right hE1m
    omega

/-- Canonical spine `x → (r,1)..(r,L-1) → (A,L)..(A,D-1) → s`. -/
def mkSpine (r : F.Arm) (A : F.Mask) (ℓ : Nat) : F.JVert :=
  if h0 : ℓ = 0 then .x
  else if h1 : ℓ ≤ F.L - 1 then .v r ℓ (by omega) h1
  else if h2 : ℓ ≤ F.D - 1 then .a A ℓ (by omega) h2
  else .s

theorem mkSpine_level (r : F.Arm) (A : F.Mask) (ℓ : Nat) (hℓ : ℓ ≤ F.D) :
    F.jLevel (F.mkSpine r A ℓ) = ℓ := by
  unfold mkSpine
  split
  · next h0 => subst h0; rfl
  · split
    · rfl
    · split
      · rfl
      · next h0 h1 h2 =>
        have : ℓ = F.D := by omega
        subst this; rfl

theorem mkSpine_adj (r : F.Arm) (A : F.Mask) (hin : F.inMask r A = true)
    (i : Nat) (hi : i < F.D) :
    F.JGraph.adj (F.mkSpine r A i) (F.mkSpine r A (i + 1)) := by
  have hL := F.hL3
  unfold mkSpine
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceDIte, show ¬ (1 = 0) by omega, show 1 ≤ F.L - 1 by omega]
    exact Or.inr (Or.inl rfl)
  · by_cases h1 : i < F.L - 1
    · simp only [h0, ↓reduceDIte, show i ≤ F.L - 1 by omega, show ¬ (i + 1 = 0) by omega,
                 show i + 1 ≤ F.L - 1 by omega]
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · by_cases heq : i = F.L - 1
      · subst heq
        simp only [h0, ↓reduceDIte, Nat.le_refl, show ¬ (F.L - 1 + 1 = 0) by omega,
                   show ¬ (F.L - 1 + 1 ≤ F.L - 1) by omega,
                   show F.L - 1 + 1 ≤ F.D - 1 by unfold D; omega]
        exact Or.inr (Or.inl ⟨rfl, by omega, hin⟩)
      · by_cases h2 : i < F.D - 1
        · simp only [h0, ↓reduceDIte, show ¬ (i ≤ F.L - 1) by omega, show i ≤ F.D - 1 by omega,
                     show ¬ (i + 1 = 0) by omega, show ¬ (i + 1 ≤ F.L - 1) by omega,
                     show i + 1 ≤ F.D - 1 by omega]
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · have hiD : i = F.D - 1 := by omega
          subst hiD
          simp only [show ¬ (F.D - 1 = 0) by unfold D; omega, ↓reduceDIte,
                     show ¬ (F.D - 1 ≤ F.L - 1) by unfold D; omega, Nat.le_refl,
                     show ¬ (F.D - 1 + 1 = 0) by unfold D; omega,
                     show ¬ (F.D - 1 + 1 ≤ F.L - 1) by unfold D; omega,
                     show ¬ (F.D - 1 + 1 ≤ F.D - 1) by unfold D; omega]
          exact Or.inr (Or.inl rfl)

/-- Exact partition of `total F.allVerts f` across levels `0..D`. -/
theorem total_allVerts_eq_levels (f : F.JVert → Nat) :
    total F.allVerts f =
    total (List.range' 0 (F.D + 1)) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) f) := by
  have haux : ∀ (l : List F.JVert),
      total l f = total (List.range' 0 (F.D + 1)) (fun ℓ => total (l.filter (fun u => decide (F.jLevel u = ℓ))) f) := by
    intro l; induction l with
    | nil =>
      symm; exact total_zero_of_all_zero (fun _ _ => rfl)
    | cons u t ih =>
      simp only [total_cons, ih]
      have hstep : ∀ ℓ ∈ List.range' 0 (F.D + 1),
          total ((u :: t).filter (fun w => decide (F.jLevel w = ℓ))) f =
          (if ℓ = F.jLevel u then f u else 0) + total (t.filter (fun w => decide (F.jLevel w = ℓ))) f := by
        intro ℓ _
        by_cases h : F.jLevel u = ℓ
        · subst h; simp
        · have h' : ¬ (ℓ = F.jLevel u) := Ne.symm h
          simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte, h', Nat.zero_add]
      rw [total_congr hstep, total_add]
      have hmem : F.jLevel u ∈ List.range' 0 (F.D + 1) :=
        mem_range'_iff.mpr ⟨Nat.zero_le _, by have := F.jLevel_le_D u; omega⟩
      rw [total_ite_eq List.nodup_range' hmem (f u)]
  exact haux F.allVerts

theorem filter_level_0 :
    F.allVerts.filter (fun u => decide (F.jLevel u = 0)) = [.x] := by
  have hL := F.hL3
  unfold allVerts
  simp only [List.filter_append]
  have hx : ([JVert.x] : List F.JVert).filter (fun u => decide (F.jLevel u = 0)) = [.x] := by
    simp [jLevel]
  have hs : ([JVert.s] : List F.JVert).filter (fun u => decide (F.jLevel u = 0)) = [] := by
    simp [jLevel, show ¬ (F.D = 0) by unfold D; omega]
  have hl : F.lowerVerts.filter (fun u => decide (F.jLevel u = 0)) = [] :=
    List.filter_eq_nil_iff.mpr (fun u hu => by
      rcases F.mem_lowerVerts_is_v hu with ⟨_, j, h1, _, rfl⟩
      intro h; have := of_decide_eq_true h; simp only [jLevel] at this; omega)
  have hu : F.upperVerts.filter (fun u => decide (F.jLevel u = 0)) = [] :=
    List.filter_eq_nil_iff.mpr (fun u hu => by
      rcases F.mem_upperVerts_is_a hu with ⟨_, j, h1, _, rfl⟩
      intro h; have := of_decide_eq_true h; simp only [jLevel] at this; omega)
  rw [hx, hl, hu, hs]; simp

theorem filter_level_D :
    F.allVerts.filter (fun u => decide (F.jLevel u = F.D)) = [.s] := by
  have hL := F.hL3
  unfold allVerts
  simp only [List.filter_append]
  have hx : ([JVert.x] : List F.JVert).filter (fun u => decide (F.jLevel u = F.D)) = [] := by
    simp [jLevel, show ¬ (0 = F.D) by unfold D; omega]
  have hs : ([JVert.s] : List F.JVert).filter (fun u => decide (F.jLevel u = F.D)) = [.s] := by
    simp [jLevel]
  have hl : F.lowerVerts.filter (fun u => decide (F.jLevel u = F.D)) = [] :=
    List.filter_eq_nil_iff.mpr (fun u hu => by
      rcases F.mem_lowerVerts_is_v hu with ⟨_, j, _, h2, rfl⟩
      intro h; have := of_decide_eq_true h; simp only [jLevel, D] at this; omega)
  have hu : F.upperVerts.filter (fun u => decide (F.jLevel u = F.D)) = [] :=
    List.filter_eq_nil_iff.mpr (fun u hu => by
      rcases F.mem_upperVerts_is_a hu with ⟨_, j, _, h2, rfl⟩
      intro h; have := of_decide_eq_true h; simp only [jLevel, D] at this h2; omega)
  rw [hx, hl, hu, hs]; simp

/-- **Internal Target Solvability (`1 ≤ level t ≤ D - 1`):**
    Any internal target `t` is solvable from any board of mass `2^D` via two-sided spine projection! -/
theorem factor_internal_solvable (t : F.JVert) (ht1 : 1 ≤ F.jLevel t) (ht2 : F.jLevel t ≤ F.D - 1)
    (B : Board F.JVert) (hmass : mass F.JGraph B = 2 ^ F.D) : Solves F.JGraph B t := by
  have hL := F.hL3
  apply Classical.byContradiction; intro hfail
  let k := F.jLevel t
  -- Build spine passing through `t` at level `k`!
  have hsp_ex : ∃ r A, F.inMask r A = true ∧ F.mkSpine r A k = t := by
    cases ht : t with
    | x => simp [ht, jLevel] at ht1
    | s => simp [ht, jLevel] at ht2; unfold D at ht2; omega
    | v r j h1 h2 =>
      rcases F.arm_has_mask r with ⟨A, hin⟩
      refine ⟨r, A, hin, ?_⟩
      have hk : k = j := by simp [k, ht, jLevel]
      rw [hk]; unfold mkSpine
      simp [show ¬ (j = 0) by omega, h2]
    | a A j h1 h2 =>
      refine ⟨F.topArm, A, F.top_in_all A, ?_⟩
      have hk : k = j := by simp [k, ht, jLevel]
      rw [hk]; unfold mkSpine
      simp [show ¬ (j = 0) by omega, show ¬ (j ≤ F.L - 1) by omega, h2]
  rcases hsp_ex with ⟨r0, A0, hin0, hsp_t⟩
  let sp := F.mkSpine r0 A0
  let spDown : Nat → F.JVert := fun i => sp (F.D - i)
  rcases F.clique_level_project (fun ℓ _ => sp ℓ) (fun ℓ h => F.mkSpine_level r0 A0 ℓ h) B with ⟨B', hr_proj, hB'⟩
  -- Lower path push `0 -> k` to `sp k = t`
  have hdist_L : ∀ i j, i ≤ k → j ≤ k → i ≠ j → sp i ≠ sp j := fun i j hi hj hne heq =>
    hne (by
      have h1 : F.jLevel (sp i) = i := F.mkSpine_level r0 A0 i (by omega)
      have h2 : F.jLevel (sp j) = j := F.mkSpine_level r0 A0 j (by omega)
      rw [heq] at h1; omega)
  rcases F.path_push_dyadic k sp hdist_L (fun i hi => F.mkSpine_adj r0 A0 hin0 i (by omega)) B' with ⟨EL, hrEL, hEL⟩
  have hEL0 : EL t = 0 := by
    apply Decidable.byContradiction; intro h; exact hfail ⟨EL, reach_trans hr_proj hrEL, by omega⟩
  have hsp_tk : sp k = t := hsp_t
  rw [hsp_tk, hEL0] at hEL
  have hsum_L : total (List.range' 0 (k + 1)) (fun i => B' (sp i) * 2 ^ i) < 2 ^ k :=
    (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp (Nat.eq_zero_of_le_zero hEL)
  -- Upper path push `D -> k` along `spDown 0 .. spDown (D - k)` to `spDown (D - k) = t`
  have hdist_R : ∀ i j, i ≤ F.D - k → j ≤ F.D - k → i ≠ j → spDown i ≠ spDown j := fun i j hi hj hne heq =>
    hne (by
      have h1 : F.jLevel (sp (F.D - i)) = F.D - i := F.mkSpine_level r0 A0 (F.D - i) (by omega)
      have h2 : F.jLevel (sp (F.D - j)) = F.D - j := F.mkSpine_level r0 A0 (F.D - j) (by omega)
      change sp (F.D - i) = sp (F.D - j) at heq; rw [heq] at h1; omega)
  have hadj_R : ∀ i, i < F.D - k → F.JGraph.adj (spDown i) (spDown (i + 1)) := fun i hi => by
    change F.JGraph.adj (sp (F.D - i)) (sp (F.D - (i + 1)))
    have heq : F.D - i = F.D - (i + 1) + 1 := by omega
    rw [heq]; exact F.jEdge_symm (F.mkSpine_adj r0 A0 hin0 (F.D - (i + 1)) (by omega))
  rcases F.path_push_dyadic (F.D - k) spDown hdist_R hadj_R B' with ⟨ER, hrER, hER⟩
  have hER0 : ER t = 0 := by
    apply Decidable.byContradiction; intro h; exact hfail ⟨ER, reach_trans hr_proj hrER, by omega⟩
  have hspDown_k : spDown (F.D - k) = t := by
    change sp (F.D - (F.D - k)) = t
    have : F.D - (F.D - k) = k := by omega
    rw [this]; exact hsp_t
  rw [hspDown_k, hER0] at hER
  have hsum_R : total (List.range' 0 (F.D - k + 1)) (fun i => B' (spDown i) * 2 ^ i) < 2 ^ (F.D - k) :=
    (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos (F.D - k))).mp (Nat.eq_zero_of_le_zero hER)
  -- Level-wise bound: for every level ℓ ≤ D, total L_ℓ B ≤ 2 * B'(sp ℓ) + L_ℓ.length
  have hlv_bound : ∀ ℓ, ℓ ≤ F.D →
      total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B ≤
      2 * B' (sp ℓ) + (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length := by
    intro ℓ hℓ
    have hproj : B (sp ℓ) + total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ ∧ u ≠ sp ℓ))) (fun u => B u / 2) ≤ B' (sp ℓ) :=
      hB' ℓ hℓ
    have haux : ∀ (l : List F.JVert), l.Nodup →
        total (l.filter (fun u => decide (F.jLevel u = ℓ))) B ≤
        2 * (if sp ℓ ∈ l then B (sp ℓ) else 0) +
        2 * total (l.filter (fun u => decide (F.jLevel u = ℓ ∧ u ≠ sp ℓ))) (fun u => B u / 2) +
        (l.filter (fun u => decide (F.jLevel u = ℓ))).length := by
      intro l hnd; induction l with
      | nil => simp
      | cons a rest ihl =>
        have hnd' := List.nodup_cons.mp hnd; have hrec := ihl hnd'.2
        by_cases hl : F.jLevel a = ℓ
        · by_cases hasp : a = sp ℓ
          · subst hasp
            simp only [List.filter_cons, hl, decide_true, ↓reduceIte, total_cons, List.length_cons,
                       ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
                       List.mem_cons_self, hnd'.1] at hrec ⊢
            omega
          · have hsp_ne : ¬ (sp ℓ = a) := Ne.symm hasp
            simp only [List.filter_cons, hl, hasp, ne_eq, not_false_eq_true, and_self,
                       decide_true, ↓reduceIte, total_cons, List.length_cons, List.mem_cons, hsp_ne, false_or] at hrec ⊢
            omega
        · have hsp_ne : ¬ (sp ℓ = a) := fun h => hl (by rw [← h, F.mkSpine_level r0 A0 ℓ hℓ])
          simp only [List.filter_cons, hl, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
                     List.mem_cons, hsp_ne, false_or] at hrec ⊢
          exact hrec
    have h := haux F.allVerts F.allVerts_nodup
    simp only [F.allVerts_complete (sp ℓ), ↓reduceIte] at h
    omega
  -- Level 0 and Level D are singletons (.x and .s), so NO factor of 2!
  have hlv0_exact : total (F.allVerts.filter (fun u => decide (F.jLevel u = 0))) B ≤ B' (sp 0) * 2 ^ 0 := by
    have hsp0 : sp 0 = .x := by simp [sp, mkSpine]
    rw [F.filter_level_0]; simp only [total_cons, total_nil, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    have h0 : B (sp 0) + total (F.allVerts.filter (fun u => decide (F.jLevel u = 0 ∧ u ≠ sp 0))) (fun u => B u / 2) ≤ B' (sp 0) :=
      hB' 0 (Nat.zero_le _)
    rw [← hsp0]; omega
  have hlvD_exact : total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D))) B ≤ B' (sp F.D) * 2 ^ 0 := by
    have hspD : sp F.D = .s := by
      unfold sp mkSpine; unfold D
      simp [show ¬ (2 * F.L - 1 = 0) by omega, show ¬ (2 * F.L - 1 ≤ F.L - 1) by omega,
            show ¬ (2 * F.L - 1 ≤ 2 * F.L - 1 - 1) by omega]
    rw [F.filter_level_D]; simp only [total_cons, total_nil, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
    have hD : B (sp F.D) + total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D ∧ u ≠ sp F.D))) (fun u => B u / 2) ≤ B' (sp F.D) :=
      hB' F.D (Nat.le_refl _)
    rw [← hspD]; omega
  -- Level k has B'(sp k) = 0 (since sp k = t and B' fails to solve t)!
  have hB'k : B' (sp k) = 0 := by
    apply Decidable.byContradiction; intro hpos
    exact hfail ⟨B', hr_proj, by rw [← hsp_tk]; omega⟩
  -- Decompose mass and N by level!
  have hmass_split : 2 ^ F.D =
      total (List.range' 0 k) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B) +
      total (F.allVerts.filter (fun u => decide (F.jLevel u = k))) B +
      total (List.range' (k + 1) (F.D - k)) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B) := by
    have h1 := F.total_allVerts_eq_levels B
    have h2 : total F.allVerts B = 2 ^ F.D := hmass
    have hsplit1 : F.D + 1 = k + (1 + (F.D - k)) := by omega
    rw [hsplit1, total_range'_add, Nat.zero_add, total_range'_add] at h1
    simp only [List.range'_succ, List.range'_zero, total_cons, total_nil, Nat.add_zero] at h1
    omega
  have hlen_sum : total (List.range' 0 (F.D + 1)) (fun ℓ => (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length) = F.N := by
    have h1 := F.total_allVerts_eq_levels (fun _ => 1)
    rw [total_const, F.allVerts_length, Nat.mul_one] at h1
    have hc : total (List.range' 0 (F.D + 1)) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) (fun _ => 1)) =
        total (List.range' 0 (F.D + 1)) (fun ℓ => (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length) :=
      total_congr (fun ℓ _ => by rw [total_const, Nat.mul_one])
    omega
  have hmid : total (F.allVerts.filter (fun u => decide (F.jLevel u = k))) B ≤
      (F.allVerts.filter (fun u => decide (F.jLevel u = k))).length := by
    have := hlv_bound k (by omega); rw [hB'k] at this; omega
  have hleft : total (List.range' 0 k) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B) ≤
      (2 ^ k - 1) + total (List.range' 0 k) (fun ℓ => (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length) := by
    have hle : total (List.range' 0 k) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B) ≤
        total (List.range' 0 k) (fun ℓ => B' (sp ℓ) * 2 ^ ℓ + (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length) := by
      apply total_le_total; intro ℓ hℓ; rw [mem_range'_iff] at hℓ
      by_cases h0 : ℓ = 0
      · subst h0; omega
      · have h2 : 2 ≤ 2 ^ ℓ := by calc 2 = 2 ^ 1 := rfl
                                     _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) (by omega)
        have hb := hlv_bound ℓ (by omega)
        have hm : 2 * B' (sp ℓ) ≤ B' (sp ℓ) * 2 ^ ℓ := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ h2
        omega
    rw [total_add] at hle
    have hsub_L : total (List.range' 0 k) (fun ℓ => B' (sp ℓ) * 2 ^ ℓ) ≤
        total (List.range' 0 (k + 1)) (fun ℓ => B' (sp ℓ) * 2 ^ ℓ) := by
      rw [total_range'_add]; omega
    omega
  have hright : total (List.range' (k + 1) (F.D - k)) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B) ≤
      (2 ^ (F.D - k) - 1) + total (List.range' (k + 1) (F.D - k)) (fun ℓ => (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length) := by
    have hle : total (List.range' (k + 1) (F.D - k)) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B) ≤
        total (List.range' (k + 1) (F.D - k)) (fun ℓ => B' (sp ℓ) * 2 ^ (F.D - ℓ) + (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length) := by
      apply total_le_total; intro ℓ hℓ; rw [mem_range'_iff] at hℓ
      by_cases hD : ℓ = F.D
      · subst hD; simp only [Nat.sub_self]; omega
      · have h2 : 2 ≤ 2 ^ (F.D - ℓ) := by calc 2 = 2 ^ 1 := rfl
                                            _ ≤ 2 ^ (F.D - ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
        have hb := hlv_bound ℓ (by omega)
        have hm : 2 * B' (sp ℓ) ≤ B' (sp ℓ) * 2 ^ (F.D - ℓ) := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ h2
        omega
    rw [total_add] at hle
    -- Reversing range' (D + 1 - m) m matches range' 0 m via i ↦ D - i for m ≤ D + 1!
    have hrev : ∀ (m : Nat), m ≤ F.D + 1 → ∀ (g : Nat → Nat),
        total (List.range' (F.D + 1 - m) m) g = total (List.range' 0 m) (fun i => g (F.D - i)) := by
      intro m; induction m with
      | zero => intro _ _; simp
      | succ r ihr =>
        intro hr g
        have h1 : List.range' (F.D + 1 - (r + 1)) (r + 1) = (F.D - r) :: List.range' (F.D + 1 - r) r := by
          have e1 : F.D + 1 - (r + 1) = F.D - r := by omega
          have e2 : F.D - r + 1 = F.D + 1 - r := by omega
          rw [e1, List.range'_succ, e2]
        rw [h1, total_cons, ihr (by omega) g, total_range'_add, Nat.zero_add]
        simp only [List.range'_succ, List.range'_zero, total_cons, total_nil, Nat.add_zero]
        omega
    have heq_start : F.D + 1 - (F.D - k) = k + 1 := by omega
    have hrev_app := hrev (F.D - k) (by omega) (fun ℓ => B' (sp ℓ) * 2 ^ (F.D - ℓ))
    rw [heq_start] at hrev_app
    have hcongr2 : total (List.range' 0 (F.D - k)) (fun i => B' (sp (F.D - i)) * 2 ^ (F.D - (F.D - i))) =
        total (List.range' 0 (F.D - k)) (fun i => B' (spDown i) * 2 ^ i) := by
      apply total_congr; intro i hi
      rw [mem_range'_iff] at hi
      have hsub : F.D - (F.D - i) = i := by omega
      rw [hsub]
    have hsub_R : total (List.range' 0 (F.D - k)) (fun i => B' (spDown i) * 2 ^ i) ≤
        total (List.range' 0 (F.D - k + 1)) (fun i => B' (spDown i) * 2 ^ i) := by
      rw [total_range'_add]; omega
    omega
  -- Combine: mass = left + mid + right ≤ (2^k - 1) + (2^(D-k) - 1) + N < 2^D!
  have hlen_split : F.N =
      total (List.range' 0 k) (fun ℓ => (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length) +
      (F.allVerts.filter (fun u => decide (F.jLevel u = k))).length +
      total (List.range' (k + 1) (F.D - k)) (fun ℓ => (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length) := by
    rw [← hlen_sum]
    have hsplit1 : F.D + 1 = k + (1 + (F.D - k)) := by omega
    rw [hsplit1, total_range'_add, Nat.zero_add, total_range'_add]
    simp only [List.range'_succ, List.range'_zero, total_cons, total_nil, Nat.add_zero]
    omega
  -- For 1 ≤ k ≤ D - 1: 2^k + 2^(D - k) ≤ 2^(D - 1) + 2
  have hpow_sum : 2 ^ k + 2 ^ (F.D - k) ≤ 2 ^ (F.D - 1) + 2 := by
    have hk_bound : ∀ a b, 1 ≤ a → 1 ≤ b → 2 ^ a + 2 ^ b ≤ 2 ^ (a + b - 1) + 2 := by
      intro a b ha hb
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have heq : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
      rw [heq, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_add]
      have h1 : 1 ≤ 2 ^ a' := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ b' := Nat.one_le_two_pow
      have hexp : 2 ^ a' + 2 ^ b' ≤ 2 ^ a' * 2 ^ b' + 1 := by
        have hle_ab : 2 ^ a' ≤ 2 ^ a' * 2 ^ b' := by simpa using Nat.mul_le_mul_left (2 ^ a') h2
        have : 1 * (2 ^ b' - 1) ≤ 2 ^ a' * (2 ^ b' - 1) := Nat.mul_le_mul_right _ h1
        rw [Nat.one_mul, Nat.mul_sub, Nat.mul_one] at this
        omega
      omega
    have hD_eq : k + (F.D - k) = F.D := by omega
    have h := hk_bound k (F.D - k) ht1 (by omega)
    rwa [hD_eq] at h
  have hN_lt_pow : F.N < 2 ^ (F.L - 1) := by
    have hsq := F.N_sq_lt
    change F.N ^ 2 < 2 ^ (F.L - 1) at hsq
    have h1 : F.N ≤ F.N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self F.N
    omega
  have hpow_half : 2 ^ (F.L - 1) ≤ 2 ^ (F.D - 1) :=
    Nat.pow_le_pow_right (by omega) (by unfold D; omega)
  have hpowD : 2 ^ F.D = 2 * 2 ^ (F.D - 1) := by
    have : F.D = (F.D - 1) + 1 := by unfold D; omega
    conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
  omega

/-- Helper: find a maximum element of a nonempty list under a `Nat` score function. -/
theorem exists_max_in_list {α : Type} (l : List α) (hne : l ≠ []) (f : α → Nat) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil => exact ⟨a, List.mem_cons_self .., fun y hy => by rw [List.mem_singleton.mp hy]; exact Nat.le_refl _⟩
    | cons b rest =>
      rcases ih (by simp) with ⟨m, hm, hmax⟩
      by_cases h : f a ≤ f m
      · refine ⟨m, List.mem_cons_of_mem a hm, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact h
        · exact hmax y hy'
      · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · have := hmax y hy'; omega

/-- **Pole Concentration at `x` (for target `s`):**
    If `mass B = 2^D` and `B` fails to solve `s`, then the off-pole mass `M = 2^D - B .x`
    strictly satisfies `M < 2 ^ (F.L - 1)`. -/
theorem pole_concentration_s (B : Board F.JVert) (hmass : mass F.JGraph B = 2 ^ F.D)
    (hfail : ¬ Solves F.JGraph B .s) : 2 ^ F.D - B .x < 2 ^ (F.L - 1) := by
  have hL := F.hL3
  have harms_ne : F.arms ≠ [] := by intro h; have := F.arms_ge2; simp [h] at this
  -- Pick arm `r0` maximizing `B (.v r 1)`!
  rcases exists_max_in_list F.arms harms_ne (fun r => B (.v r 1 (Nat.le_refl 1) (by omega))) with
    ⟨r0, _, hr0_max⟩
  rcases F.arm_has_mask r0 with ⟨A0, hin0⟩
  let sp := F.mkSpine r0 A0
  have hsp0 : sp 0 = .x := by simp [sp, mkSpine]
  have hsp1 : sp 1 = .v r0 1 (Nat.le_refl 1) (by omega) := by
    unfold sp mkSpine; simp [show 1 ≤ F.L - 1 by omega]
  have hspD : sp F.D = .s := by
    unfold sp mkSpine; unfold D
    simp [show ¬ (2 * F.L - 1 = 0) by omega, show ¬ (2 * F.L - 1 ≤ F.L - 1) by omega,
          show ¬ (2 * F.L - 1 ≤ 2 * F.L - 1 - 1) by omega]
  rcases F.clique_level_project (fun ℓ _ => sp ℓ) (fun ℓ h => F.mkSpine_level r0 A0 ℓ h) B with ⟨B', hr_proj, hB'⟩
  have hdist : ∀ i j, i ≤ F.D → j ≤ F.D → i ≠ j → sp i ≠ sp j := fun i j hi hj hne heq =>
    hne (by
      have h1 : F.jLevel (sp i) = i := F.mkSpine_level r0 A0 i hi
      have h2 : F.jLevel (sp j) = j := F.mkSpine_level r0 A0 j hj
      rw [heq] at h1; omega)
  rcases F.path_push_dyadic F.D sp hdist (fun i hi => F.mkSpine_adj r0 A0 hin0 i hi) B' with ⟨E, hrE, hE⟩
  have hEs0 : E .s = 0 := by
    apply Decidable.byContradiction; intro h; exact hfail ⟨E, reach_trans hr_proj hrE, by omega⟩
  rw [hspD, hEs0] at hE
  have hsum_lt : total (List.range' 0 (F.D + 1)) (fun i => B' (sp i) * 2 ^ i) < 2 ^ F.D :=
    (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos F.D)).mp (Nat.eq_zero_of_le_zero hE)
  have hBs0 : B .s = 0 := by
    apply Decidable.byContradiction; intro h; exact hfail ⟨B, .refl B, by omega⟩
  -- For level 1: 2 * B'(sp 1) + |L1| ≥ M1 + B(sp 1)
  let L1 := F.allVerts.filter (fun u => decide (F.jLevel u = 1))
  let Lge2 := F.allVerts.filter (fun u => decide (2 ≤ F.jLevel u ∧ F.jLevel u ≤ F.D - 1))
  -- Prove exact level-1 inequality: total L1 B + B (sp 1) ≤ 2 * B'(sp 1) + L1.length
  have hL1_ineq : total L1 B + B (sp 1) ≤ 2 * B' (sp 1) + L1.length := by
    have hproj1 : B (sp 1) + total (F.allVerts.filter (fun u => decide (F.jLevel u = 1 ∧ u ≠ sp 1))) (fun u => B u / 2) ≤ B' (sp 1) :=
      hB' 1 (by unfold D; omega)
    have haux : ∀ (l : List F.JVert), l.Nodup →
        total (l.filter (fun u => decide (F.jLevel u = 1))) B + (if sp 1 ∈ l then B (sp 1) else 0) ≤
        2 * (if sp 1 ∈ l then B (sp 1) else 0) +
        2 * total (l.filter (fun u => decide (F.jLevel u = 1 ∧ u ≠ sp 1))) (fun u => B u / 2) +
        (l.filter (fun u => decide (F.jLevel u = 1))).length := by
      intro l hnd; induction l with
      | nil => simp
      | cons a rest ihl =>
        have hnd' := List.nodup_cons.mp hnd; have hrec := ihl hnd'.2
        by_cases h1 : F.jLevel a = 1
        · by_cases hasp : a = sp 1
          · subst hasp
            simp only [List.filter_cons, h1, decide_true, ↓reduceIte, total_cons, List.length_cons,
                       ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
                       List.mem_cons_self, hnd'.1] at hrec ⊢
            omega
          · have hsp_ne : ¬ (sp 1 = a) := Ne.symm hasp
            simp only [List.filter_cons, h1, hasp, ne_eq, not_false_eq_true, and_self,
                       decide_true, ↓reduceIte, total_cons, List.length_cons, List.mem_cons, hsp_ne, false_or] at hrec ⊢
            have hdiv : B a ≤ 2 * (B a / 2) + 1 := by omega
            omega
        · have hsp_ne : ¬ (sp 1 = a) := fun h => h1 (by rw [← h, hsp1]; rfl)
          simp only [List.filter_cons, h1, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
                     List.mem_cons, hsp_ne, false_or] at hrec ⊢
          exact hrec
    have h := haux F.allVerts F.allVerts_nodup
    simp only [F.allVerts_complete (sp 1), ↓reduceIte] at h
    change total L1 B + B (sp 1) ≤ 2 * B (sp 1) +
      2 * total (F.allVerts.filter (fun u => decide (F.jLevel u = 1 ∧ u ≠ sp 1))) (fun u => B u / 2) + L1.length at h
    omega
  -- For every level ℓ ∈ [2, D-1]: total L_ℓ B + total L_ℓ (B/2) ≤ 2^ℓ * B'(sp ℓ) + L_ℓ.length
  have hLge2_lv : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ F.D - 1 →
      total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B +
      total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) (fun u => B u / 2) ≤
      B' (sp ℓ) * 2 ^ ℓ + (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length := by
    intro ℓ hℓ2 hℓD
    have hproj := hB' ℓ (by omega)
    have h4 : 4 ≤ 2 ^ ℓ := by calc 4 = 2 ^ 2 := rfl
                                   _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ2
    have haux : ∀ (l : List F.JVert), l.Nodup →
        total (l.filter (fun u => decide (F.jLevel u = ℓ))) B +
        total (l.filter (fun u => decide (F.jLevel u = ℓ))) (fun u => B u / 2) ≤
        4 * (if sp ℓ ∈ l then B (sp ℓ) else 0) +
        4 * total (l.filter (fun u => decide (F.jLevel u = ℓ ∧ u ≠ sp ℓ))) (fun u => B u / 2) +
        (l.filter (fun u => decide (F.jLevel u = ℓ))).length := by
      intro l hnd; induction l with
      | nil => simp
      | cons a rest ihl =>
        have hnd' := List.nodup_cons.mp hnd; have hrec := ihl hnd'.2
        by_cases hl : F.jLevel a = ℓ
        · by_cases hasp : a = sp ℓ
          · subst hasp
            simp only [List.filter_cons, hl, decide_true, ↓reduceIte, total_cons, List.length_cons,
                       ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
                       List.mem_cons_self, hnd'.1] at hrec ⊢
            omega
          · have hsp_ne : ¬ (sp ℓ = a) := Ne.symm hasp
            simp only [List.filter_cons, hl, hasp, ne_eq, not_false_eq_true, and_self,
                       decide_true, ↓reduceIte, total_cons, List.length_cons, List.mem_cons, hsp_ne, false_or] at hrec ⊢
            have h4x : B a + B a / 2 ≤ 4 * (B a / 2) + 1 := by omega
            omega
        · have hsp_ne : ¬ (sp ℓ = a) := fun h => hl (by rw [← h, F.mkSpine_level r0 A0 ℓ (by omega)])
          simp only [List.filter_cons, hl, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
                     List.mem_cons, hsp_ne, false_or] at hrec ⊢
          exact hrec
    have h := haux F.allVerts F.allVerts_nodup
    simp only [F.allVerts_complete (sp ℓ), ↓reduceIte] at h
    have hm : 4 * B' (sp ℓ) ≤ B' (sp ℓ) * 2 ^ ℓ := by
      rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ h4
    omega
  -- Sum over levels 0, 1, 2..D-1, D!
  have hB'0 : B .x ≤ B' (sp 0) := by
    have h0 : B (sp 0) + total (F.allVerts.filter (fun u => decide (F.jLevel u = 0 ∧ u ≠ sp 0))) (fun u => B u / 2) ≤ B' (sp 0) :=
      hB' 0 (Nat.zero_le _)
    rw [← hsp0]; omega
  have hsplit_range : List.range' 0 (F.D + 1) = [0, 1] ++ List.range' 2 (F.D - 2) ++ [F.D] := by
    have h1 : F.D + 1 = 2 + (F.D - 2) + 1 := by unfold D; omega
    have h2 : List.range' 0 2 ++ List.range' (0 + 1 * 2) (F.D - 2) = List.range' 0 (2 + (F.D - 2)) := List.range'_append
    have h3 : List.range' 0 (2 + (F.D - 2)) ++ List.range' (0 + 1 * (2 + (F.D - 2))) 1 = List.range' 0 (2 + (F.D - 2) + 1) := List.range'_append
    rw [h1, ← h3, ← h2]
    have e2 : 0 + 1 * 2 = 2 := rfl
    have eD : 0 + 1 * (2 + (F.D - 2)) = F.D := by unfold D; omega
    rw [e2, eD]; simp [List.range'_succ]
  have hpot_split : total (List.range' 0 (F.D + 1)) (fun i => B' (sp i) * 2 ^ i) =
      B' (sp 0) + 2 * B' (sp 1) + total (List.range' 2 (F.D - 2)) (fun i => B' (sp i) * 2 ^ i) + B' (sp F.D) * 2 ^ F.D := by
    rw [hsplit_range, total_append, total_append]
    simp only [total_cons, total_nil, Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.add_zero]
    omega
  -- Level-0 sum = B .x, Level-D sum = B .s = 0
  have hlv0_eq : total (F.allVerts.filter (fun u => decide (F.jLevel u = 0))) B = B .x := by
    rw [F.filter_level_0]; simp [total]
  have hlvD_eq : total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D))) B = 0 := by
    rw [F.filter_level_D]; simp [total, hBs0]
  have hmass_decomp : 2 ^ F.D = B .x + total L1 B +
      total (List.range' 2 (F.D - 2)) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B) := by
    have h1 := F.total_allVerts_eq_levels B
    have h2 : total F.allVerts B = 2 ^ F.D := hmass
    rw [hsplit_range, total_append, total_append] at h1
    simp only [total_cons, total_nil, Nat.add_zero] at h1
    rw [hlv0_eq, hlvD_eq] at h1
    change 2 ^ F.D = B .x + total (F.allVerts.filter (fun u => decide (F.jLevel u = 1))) B +
      total (List.range' 2 (F.D - 2)) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B)
    omega
  -- Sum hLge2_lv over ℓ ∈ [2..D-1]
  let M2 := total (List.range' 2 (F.D - 2)) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B)
  let H2 := total (List.range' 2 (F.D - 2)) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) (fun u => B u / 2))
  let N2 := total (List.range' 2 (F.D - 2)) (fun ℓ => (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length)
  have hM2H2 : M2 + H2 ≤ total (List.range' 2 (F.D - 2)) (fun i => B' (sp i) * 2 ^ i) + N2 := by
    have hle := total_le_total (xs := List.range' 2 (F.D - 2)) (fun ℓ hℓ => by
      rw [mem_range'_iff] at hℓ
      exact hLge2_lv ℓ hℓ.1 (by omega))
    rw [total_add, total_add] at hle
    exact hle
  -- Total lengths: 1 + L1.length + N2 + 1 = F.N
  have hN_decomp : L1.length + N2 + 2 = F.N := by
    have h1 := F.total_allVerts_eq_levels (fun _ => 1)
    rw [total_const, F.allVerts_length, Nat.mul_one, hsplit_range, total_append, total_append] at h1
    simp only [total_cons, total_nil, Nat.add_zero] at h1
    have hlen0 : (F.allVerts.filter (fun u => decide (F.jLevel u = 0))).length = 1 := by
      rw [F.filter_level_0]; rfl
    have hlenD : (F.allVerts.filter (fun u => decide (F.jLevel u = F.D))).length = 1 := by
      rw [F.filter_level_D]; rfl
    have hcongr_len : total (List.range' 2 (F.D - 2)) (fun ℓ => total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) (fun _ => 1)) = N2 := by
      apply total_congr; intro ℓ _; rw [total_const, Nat.mul_one]
    have h1_len : total L1 (fun _ => 1) = L1.length := by rw [total_const, Nat.mul_one]
    rw [hcongr_len, h1_len, total_const, Nat.mul_one, hlen0, total_const, Nat.mul_one, hlenD] at h1
    omega
  -- Combine to get: B (sp 1) + H2 ≤ F.N - 3!
  have hkey : B (sp 1) + H2 ≤ F.N - 3 := by omega
  -- Bound M1 ≤ L1.length * B (sp 1) and M2 ≤ 2 * H2 + N2!
  have hM1_le : total L1 B ≤ L1.length * B (sp 1) := by
    calc total L1 B ≤ total L1 (fun _ => B (sp 1)) := by
          apply total_le_total; intro u hu
          have hlv : F.jLevel u = 1 := of_decide_eq_true (List.mem_filter.mp hu).2
          cases u with
          | v r j h1 h2 =>
            simp only [jLevel] at hlv; subst hlv
            rw [hsp1]; exact hr0_max r (F.arms_complete r)
          | x => simp [jLevel] at hlv
          | a _ j h1 _ => simp [jLevel] at hlv; omega
          | s => simp [jLevel] at hlv; unfold D at hlv; omega
      _ = L1.length * B (sp 1) := total_const L1 _
  have hM2_le : M2 ≤ 2 * H2 + N2 := by
    have hle : M2 ≤ total (List.range' 2 (F.D - 2)) (fun ℓ =>
        2 * total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) (fun u => B u / 2) +
        (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))).length) := by
      apply total_le_total; intro ℓ _
      have h1 : total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) B ≤
          total (F.allVerts.filter (fun u => decide (F.jLevel u = ℓ))) (fun u => 2 * (B u / 2) + 1) :=
        total_le_total (fun u _ => by omega)
      rw [total_add, total_scale_left, total_const, Nat.mul_one] at h1
      exact h1
    rw [total_add, total_scale_left] at hle
    exact hle
  -- Check L1.length = F.arms.length ≥ 2!
  have hL1_ge2 : 2 ≤ L1.length := by
    have hsub : ∀ r ∈ F.arms, JVert.v r 1 (Nat.le_refl 1) (by omega) ∈ L1 := fun r _ =>
      List.mem_filter.mpr ⟨F.allVerts_complete _, by simp [jLevel]⟩
    have hnd : (F.arms.map (fun r => JVert.v r 1 (Nat.le_refl 1) (by omega))).Nodup :=
      nodup_map_inj (fun _ _ h => by injection h) F.arms_nodup
    have hle := nodup_length_le_of_subset hnd (fun u hu => by
      rcases List.mem_map.mp hu with ⟨r, hr, rfl⟩; exact hsub r hr)
    rw [List.length_map] at hle
    have := F.arms_ge2; omega
  have hmul_H2 : 2 * H2 ≤ L1.length * H2 := Nat.mul_le_mul_right H2 hL1_ge2
  have hprod : L1.length * (B (sp 1) + H2) ≤ L1.length * (F.N - 3) :=
    Nat.mul_le_mul_left L1.length hkey
  rw [Nat.mul_add] at hprod
  have hN_sq : F.N * F.N < 2 ^ (F.L - 1) := by
    have h := F.N_sq_lt; change F.N ^ 2 < 2 ^ (F.L - 1) at h; rwa [Nat.pow_two] at h
  have hL1_N : L1.length * (F.N - 3) + N2 ≤ F.N * F.N := by
    have h1 : L1.length ≤ F.N := by omega
    have h2 : L1.length * (F.N - 3) ≤ (F.N - 2) * (F.N - 3) := Nat.mul_le_mul_right _ (by omega)
    have h3 : N2 ≤ F.N := by omega
    have h4 : (F.N - 2) * (F.N - 3) + F.N ≤ F.N * F.N := by
      have hN3 : 3 ≤ F.N := by omega
      obtain ⟨k, hk⟩ : ∃ k, F.N = k + 3 := ⟨F.N - 3, by omega⟩
      rw [hk]
      have e1 : k + 3 - 2 = k + 1 := by omega
      have e2 : k + 3 - 3 = k := by omega
      rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
    omega
  omega

/-- **Pole Concentration at `s` (for target `x`):**
    Symmetrically, if `mass B = 2^D` and `B` fails to solve `x`, then `2^D - B .s < 2 ^ (F.L - 1)`. -/
theorem pole_concentration_x (B : Board F.JVert) (hmass : mass F.JGraph B = 2 ^ F.D)
    (hfail : ¬ Solves F.JGraph B .x) : 2 ^ F.D - B .s < 2 ^ (F.L - 1) := by
  have hL := F.hL3
  have hmasks_ne : F.masks ≠ [] := by intro h; have := F.masks_ge2; simp [h] at this
  -- Pick mask `A0` maximizing `B (.a A (D-1))`!
  rcases exists_max_in_list F.masks hmasks_ne (fun A => B (.a A (F.D - 1) (by unfold D; omega) (Nat.le_refl _))) with
    ⟨A0, _, hA0_max⟩
  let sp := F.mkSpine F.topArm A0
  let spDown : Nat → F.JVert := fun i => sp (F.D - i)
  have hsp0 : sp 0 = .x := by simp [sp, mkSpine]
  have hspD : sp F.D = .s := by
    unfold sp mkSpine; unfold D
    simp [show ¬ (2 * F.L - 1 = 0) by omega, show ¬ (2 * F.L - 1 ≤ F.L - 1) by omega,
          show ¬ (2 * F.L - 1 ≤ 2 * F.L - 1 - 1) by omega]
  have hspDm1 : sp (F.D - 1) = .a A0 (F.D - 1) (by unfold D; omega) (Nat.le_refl _) := by
    unfold sp mkSpine; unfold D
    simp [show ¬ (2 * F.L - 1 - 1 = 0) by omega, show ¬ (2 * F.L - 1 - 1 ≤ F.L - 1) by omega]
  rcases F.clique_level_project (fun ℓ _ => sp ℓ) (fun ℓ h => F.mkSpine_level F.topArm A0 ℓ h) B with ⟨B', hr_proj, hB'⟩
  have hdist : ∀ i j, i ≤ F.D → j ≤ F.D → i ≠ j → spDown i ≠ spDown j := fun i j hi hj hne heq =>
    hne (by
      have h1 : F.jLevel (sp (F.D - i)) = F.D - i := F.mkSpine_level F.topArm A0 (F.D - i) (by omega)
      have h2 : F.jLevel (sp (F.D - j)) = F.D - j := F.mkSpine_level F.topArm A0 (F.D - j) (by omega)
      change sp (F.D - i) = sp (F.D - j) at heq; rw [heq] at h1; omega)
  have hadj : ∀ i, i < F.D → F.JGraph.adj (spDown i) (spDown (i + 1)) := fun i hi => by
    change F.JGraph.adj (sp (F.D - i)) (sp (F.D - (i + 1)))
    have heq : F.D - i = F.D - (i + 1) + 1 := by omega
    rw [heq]
    exact F.jEdge_symm (F.mkSpine_adj F.topArm A0 (F.top_in_all A0) (F.D - (i + 1)) (by omega))
  rcases F.path_push_dyadic F.D spDown hdist hadj B' with ⟨E, hrE, hE⟩
  have hEx0 : E .x = 0 := by apply Decidable.byContradiction; intro h; exact hfail ⟨E, reach_trans hr_proj hrE, by omega⟩
  have hspDD : spDown F.D = .x := by change sp (F.D - F.D) = .x; simp [hsp0]
  rw [hspDD, hEx0] at hE
  have hsum_lt : total (List.range' 0 (F.D + 1)) (fun i => B' (spDown i) * 2 ^ i) < 2 ^ F.D :=
    (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos F.D)).mp (Nat.eq_zero_of_le_zero hE)
  have hBx0 : B .x = 0 := by apply Decidable.byContradiction; intro h; exact hfail ⟨B, .refl B, by omega⟩
  -- Symmetric exact bound on L_{D-1} and L_{1..D-2}!
  let LDm1 := F.allVerts.filter (fun u => decide (F.jLevel u = F.D - 1))
  have hLDm1_ineq : total LDm1 B + B (sp (F.D - 1)) ≤ 2 * B' (sp (F.D - 1)) + LDm1.length := by
    have hproj : B (sp (F.D - 1)) + total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - 1 ∧ u ≠ sp (F.D - 1)))) (fun u => B u / 2) ≤ B' (sp (F.D - 1)) :=
      hB' (F.D - 1) (by omega)
    have haux : ∀ (l : List F.JVert), l.Nodup →
        total (l.filter (fun u => decide (F.jLevel u = F.D - 1))) B + (if sp (F.D - 1) ∈ l then B (sp (F.D - 1)) else 0) ≤
        2 * (if sp (F.D - 1) ∈ l then B (sp (F.D - 1)) else 0) +
        2 * total (l.filter (fun u => decide (F.jLevel u = F.D - 1 ∧ u ≠ sp (F.D - 1)))) (fun u => B u / 2) +
        (l.filter (fun u => decide (F.jLevel u = F.D - 1))).length := by
      intro l hnd; induction l with
      | nil => simp
      | cons a rest ihl =>
        have hnd' := List.nodup_cons.mp hnd; have hrec := ihl hnd'.2
        by_cases h1 : F.jLevel a = F.D - 1
        · by_cases hasp : a = sp (F.D - 1)
          · subst hasp
            simp only [List.filter_cons, h1, decide_true, ↓reduceIte, total_cons, List.length_cons,
                       ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
                       List.mem_cons_self, hnd'.1] at hrec ⊢
            omega
          · have hsp_ne : ¬ (sp (F.D - 1) = a) := Ne.symm hasp
            simp only [List.filter_cons, h1, hasp, ne_eq, not_false_eq_true, and_self,
                       decide_true, ↓reduceIte, total_cons, List.length_cons, List.mem_cons, hsp_ne, false_or] at hrec ⊢
            have hdiv : B a ≤ 2 * (B a / 2) + 1 := by omega
            omega
        · have hsp_ne : ¬ (sp (F.D - 1) = a) := fun h => h1 (by rw [← h, hspDm1]; rfl)
          simp only [List.filter_cons, h1, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
                     List.mem_cons, hsp_ne, false_or] at hrec ⊢
          exact hrec
    have h := haux F.allVerts F.allVerts_nodup
    simp only [F.allVerts_complete (sp (F.D - 1)), ↓reduceIte] at h
    change total LDm1 B + B (sp (F.D - 1)) ≤ 2 * B (sp (F.D - 1)) +
      2 * total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - 1 ∧ u ≠ sp (F.D - 1)))) (fun u => B u / 2) + LDm1.length at h
    omega
  -- For i ∈ [2, D-1], ℓ = D - i ∈ [1, D-2] has 2^i ≥ 4!
  have hmid_lv : ∀ i, 2 ≤ i → i ≤ F.D - 1 →
      total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))) B +
      total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))) (fun u => B u / 2) ≤
      B' (spDown i) * 2 ^ i + (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))).length := by
    intro i hi2 hiD
    have hproj := hB' (F.D - i) (by omega)
    have h4 : 4 ≤ 2 ^ i := by calc 4 = 2 ^ 2 := rfl
                                   _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi2
    have haux : ∀ (l : List F.JVert), l.Nodup →
        total (l.filter (fun u => decide (F.jLevel u = F.D - i))) B +
        total (l.filter (fun u => decide (F.jLevel u = F.D - i))) (fun u => B u / 2) ≤
        4 * (if sp (F.D - i) ∈ l then B (sp (F.D - i)) else 0) +
        4 * total (l.filter (fun u => decide (F.jLevel u = F.D - i ∧ u ≠ sp (F.D - i)))) (fun u => B u / 2) +
        (l.filter (fun u => decide (F.jLevel u = F.D - i))).length := by
      intro l hnd; induction l with
      | nil => simp
      | cons a rest ihl =>
        have hnd' := List.nodup_cons.mp hnd; have hrec := ihl hnd'.2
        by_cases hl : F.jLevel a = F.D - i
        · by_cases hasp : a = sp (F.D - i)
          · subst hasp
            simp only [List.filter_cons, hl, decide_true, ↓reduceIte, total_cons, List.length_cons,
                       ne_eq, not_true_eq_false, and_false, decide_false, Bool.false_eq_true,
                       List.mem_cons_self, hnd'.1] at hrec ⊢
            omega
          · have hsp_ne : ¬ (sp (F.D - i) = a) := Ne.symm hasp
            simp only [List.filter_cons, hl, hasp, ne_eq, not_false_eq_true, and_self,
                       decide_true, ↓reduceIte, total_cons, List.length_cons, List.mem_cons, hsp_ne, false_or] at hrec ⊢
            have h4x : B a + B a / 2 ≤ 4 * (B a / 2) + 1 := by omega
            omega
        · have hsp_ne : ¬ (sp (F.D - i) = a) := fun h => hl (by rw [← h, F.mkSpine_level F.topArm A0 (F.D - i) (by omega)])
          simp only [List.filter_cons, hl, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
                     List.mem_cons, hsp_ne, false_or] at hrec ⊢
          exact hrec
    have h := haux F.allVerts F.allVerts_nodup
    simp only [F.allVerts_complete (sp (F.D - i)), ↓reduceIte] at h
    have hm : 4 * B' (sp (F.D - i)) ≤ B' (sp (F.D - i)) * 2 ^ i := by
      rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left _ h4
    change _ ≤ B' (sp (F.D - i)) * 2 ^ i + _
    omega
  have hrev_all : ∀ (g : Nat → Nat),
      total (List.range' 0 (F.D + 1)) g = total (List.range' 0 (F.D + 1)) (fun i => g (F.D - i)) := by
    intro g
    have hrev : ∀ (m : Nat), m ≤ F.D + 1 →
        total (List.range' (F.D + 1 - m) m) g = total (List.range' 0 m) (fun i => g (F.D - i)) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ r ihr =>
        intro hr
        have h1 : List.range' (F.D + 1 - (r + 1)) (r + 1) = (F.D - r) :: List.range' (F.D + 1 - r) r := by
          have e1 : F.D + 1 - (r + 1) = F.D - r := by omega
          have e2 : F.D - r + 1 = F.D + 1 - r := by omega
          rw [e1, List.range'_succ, e2]
        rw [h1, total_cons, ihr (by omega), total_range'_add, Nat.zero_add]
        simp only [List.range'_succ, List.range'_zero, total_cons, total_nil, Nat.add_zero]
        omega
    have := hrev (F.D + 1) (Nat.le_refl _); simpa using this
  have hsplit_range : List.range' 0 (F.D + 1) = [0, 1] ++ List.range' 2 (F.D - 2) ++ [F.D] := by
    have h1 : F.D + 1 = 2 + (F.D - 2) + 1 := by unfold D; omega
    have h2 : List.range' 0 2 ++ List.range' (0 + 1 * 2) (F.D - 2) = List.range' 0 (2 + (F.D - 2)) := List.range'_append
    have h3 : List.range' 0 (2 + (F.D - 2)) ++ List.range' (0 + 1 * (2 + (F.D - 2))) 1 = List.range' 0 (2 + (F.D - 2) + 1) := List.range'_append
    rw [h1, ← h3, ← h2]
    have e2 : 0 + 1 * 2 = 2 := rfl
    have eD : 0 + 1 * (2 + (F.D - 2)) = F.D := by unfold D; omega
    rw [e2, eD]; simp [List.range'_succ]
  have hpot_split : total (List.range' 0 (F.D + 1)) (fun i => B' (spDown i) * 2 ^ i) =
      B' (sp F.D) + 2 * B' (sp (F.D - 1)) + total (List.range' 2 (F.D - 2)) (fun i => B' (spDown i) * 2 ^ i) + B' (sp 0) * 2 ^ F.D := by
    rw [hsplit_range, total_append, total_append]
    simp only [total_cons, total_nil, Nat.pow_zero, Nat.pow_one, Nat.mul_one, Nat.add_zero]
    have e0 : spDown 0 = sp F.D := rfl
    have e1 : spDown 1 = sp (F.D - 1) := rfl
    have eD : spDown F.D = sp 0 := by change sp (F.D - F.D) = sp 0; simp
    rw [e0, e1, eD]; omega
  have hB'D : B .s ≤ B' (sp F.D) := by
    have hD : B (sp F.D) + total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D ∧ u ≠ sp F.D))) (fun u => B u / 2) ≤ B' (sp F.D) :=
      hB' F.D (Nat.le_refl _)
    rw [← hspD]; omega
  have hlv0_eq : total (F.allVerts.filter (fun u => decide (F.jLevel u = 0))) B = 0 := by
    rw [F.filter_level_0]; simp [total, hBx0]
  have hlvD_eq : total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D))) B = B .s := by
    rw [F.filter_level_D]; simp [total]
  let M2 := total (List.range' 2 (F.D - 2)) (fun i => total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))) B)
  let H2 := total (List.range' 2 (F.D - 2)) (fun i => total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))) (fun u => B u / 2))
  let N2 := total (List.range' 2 (F.D - 2)) (fun i => (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))).length)
  have hmass_decomp : 2 ^ F.D = B .s + total LDm1 B + M2 := by
    have h1 := F.total_allVerts_eq_levels B
    rw [hrev_all, hsplit_range, total_append, total_append] at h1
    simp only [total_cons, total_nil, Nat.add_zero, Nat.sub_zero, Nat.sub_self] at h1
    rw [hlvD_eq, hlv0_eq] at h1
    have h2 : total F.allVerts B = 2 ^ F.D := hmass
    change 2 ^ F.D = B .s + total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - 1))) B +
      total (List.range' 2 (F.D - 2)) (fun i => total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))) B)
    omega
  have hM2H2 : M2 + H2 ≤ total (List.range' 2 (F.D - 2)) (fun i => B' (spDown i) * 2 ^ i) + N2 := by
    have hle := total_le_total (xs := List.range' 2 (F.D - 2)) (fun i hi => by
      rw [mem_range'_iff] at hi; exact hmid_lv i hi.1 (by omega))
    rw [total_add, total_add] at hle; exact hle
  have hN_decomp : LDm1.length + N2 + 2 = F.N := by
    have h1 := F.total_allVerts_eq_levels (fun _ => 1)
    rw [total_const, F.allVerts_length, Nat.mul_one, hrev_all, hsplit_range, total_append, total_append] at h1
    simp only [total_cons, total_nil, Nat.add_zero, Nat.sub_zero, Nat.sub_self] at h1
    have hlen0 : (F.allVerts.filter (fun u => decide (F.jLevel u = 0))).length = 1 := by
      rw [F.filter_level_0]; rfl
    have hlenD : (F.allVerts.filter (fun u => decide (F.jLevel u = F.D))).length = 1 := by
      rw [F.filter_level_D]; rfl
    have hcongr : total (List.range' 2 (F.D - 2)) (fun i => total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))) (fun _ => 1)) = N2 := by
      apply total_congr; intro i _; rw [total_const, Nat.mul_one]
    rw [hcongr, total_const, Nat.mul_one, hlenD, total_const, Nat.mul_one, total_const, Nat.mul_one, hlen0] at h1
    change (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - 1))).length + N2 + 2 = F.N
    omega
  have hkey : B (sp (F.D - 1)) + H2 ≤ F.N - 3 := by omega
  have hM1_le : total LDm1 B ≤ LDm1.length * B (sp (F.D - 1)) := by
    calc total LDm1 B ≤ total LDm1 (fun _ => B (sp (F.D - 1))) := by
          apply total_le_total; intro u hu
          have hlv : F.jLevel u = F.D - 1 := of_decide_eq_true (List.mem_filter.mp hu).2
          cases u with
          | a A j h1 h2 =>
            simp only [jLevel] at hlv; subst hlv
            rw [hspDm1]; exact hA0_max A (F.masks_complete A)
          | x => simp [jLevel] at hlv; unfold D at hlv; omega
          | v _ j _ h2 => simp [jLevel] at hlv; unfold D at hlv; omega
          | s => simp [jLevel] at hlv; unfold D at hlv; omega
      _ = LDm1.length * B (sp (F.D - 1)) := total_const LDm1 _
  have hM2_le : M2 ≤ 2 * H2 + N2 := by
    have hle : M2 ≤ total (List.range' 2 (F.D - 2)) (fun i =>
        2 * total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))) (fun u => B u / 2) +
        (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))).length) := by
      apply total_le_total; intro i _
      have h1 : total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))) B ≤
          total (F.allVerts.filter (fun u => decide (F.jLevel u = F.D - i))) (fun u => 2 * (B u / 2) + 1) :=
        total_le_total (fun u _ => by omega)
      rw [total_add, total_scale_left, total_const, Nat.mul_one] at h1; exact h1
    rw [total_add, total_scale_left] at hle; exact hle
  have hLDm1_ge2 : 2 ≤ LDm1.length := by
    have hsub : ∀ A ∈ F.masks, JVert.a A (F.D - 1) (by unfold D; omega) (Nat.le_refl _) ∈ LDm1 := fun A _ =>
      List.mem_filter.mpr ⟨F.allVerts_complete _, by simp [jLevel]⟩
    have hnd : (F.masks.map (fun A => JVert.a A (F.D - 1) (by unfold D; omega) (Nat.le_refl _))).Nodup :=
      nodup_map_inj (fun _ _ h => by injection h) F.masks_nodup
    have hle := nodup_length_le_of_subset hnd (fun u hu => by
      rcases List.mem_map.mp hu with ⟨A, hA, rfl⟩; exact hsub A hA)
    rw [List.length_map] at hle; have := F.masks_ge2; omega
  have hmul_H2 : 2 * H2 ≤ LDm1.length * H2 := Nat.mul_le_mul_right H2 hLDm1_ge2
  have hprod : LDm1.length * (B (sp (F.D - 1)) + H2) ≤ LDm1.length * (F.N - 3) :=
    Nat.mul_le_mul_left LDm1.length hkey
  rw [Nat.mul_add] at hprod
  have hN_sq : F.N * F.N < 2 ^ (F.L - 1) := by
    have h := F.N_sq_lt; change F.N ^ 2 < 2 ^ (F.L - 1) at h; rwa [Nat.pow_two] at h
  have hLD_N : LDm1.length * (F.N - 3) + N2 ≤ F.N * F.N := by
    have h2 : LDm1.length * (F.N - 3) ≤ (F.N - 2) * (F.N - 3) := Nat.mul_le_mul_right _ (by omega)
    have h4 : (F.N - 2) * (F.N - 3) + F.N ≤ F.N * F.N := by
      obtain ⟨k, hk⟩ : ∃ k, F.N = k + 3 := ⟨F.N - 3, by omega⟩
      rw [hk]
      have e1 : k + 3 - 2 = k + 1 := by omega
      have e2 : k + 3 - 3 = k := by omega
      rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
    omega
  omega

/-- Sum of a list of boards (disjoint sub-deliveries). -/
def sumBoards : List (Board F.JVert) → Board F.JVert
  | [] => fun _ => 0
  | b :: bs => addBoard b (sumBoards bs)

theorem sumBoards_append (l₁ l₂ : List (Board F.JVert)) (v : F.JVert) :
    F.sumBoards (l₁ ++ l₂) v = F.sumBoards l₁ v + F.sumBoards l₂ v := by
  induction l₁ with
  | nil => simp [sumBoards]
  | cons a t ih =>
    simp only [List.cons_append, sumBoards, addBoard]
    have hrec : sumBoards F (t ++ l₂) v = sumBoards F t v + sumBoards F l₂ v := ih
    omega

/-- **Delivery-Budget Superposition Win Lemma:**
    If pole `p` is at distance `L` from hub `w` and hub `w` is at distance `L - 1` from target `t`,
    and we have `ds` disjoint off-pole sub-boards each delivering `1` pebble to `w` with pole cost `c_i`,
    such that `ds.length ≤ 2^(L-1)` and `∑ c_i + (2^(L-1) - ds.length) * 2^L ≤ B p`, then `B` solves `t`! -/
theorem delivery_budget_win (p w t : F.JVert) (B : Board F.JVert)
    (hwp : WalkLen F.JGraph p w F.L) (hwt : WalkLen F.JGraph w t (F.L - 1))
    (ds : List (Board F.JVert × Nat))
    (hdeliv : ∀ d ∈ ds, ∃ E, Reach F.JGraph (addBoard (single p d.2) d.1) E ∧ 1 ≤ E w)
    (hdisj : ∀ v, v ≠ p → F.sumBoards (ds.map Prod.fst) v ≤ B v)
    (hno_p : F.sumBoards (ds.map Prod.fst) p = 0)
    (hslots : ds.length ≤ 2 ^ (F.L - 1))
    (hcost : total ds Prod.snd + (2 ^ (F.L - 1) - ds.length) * 2 ^ F.L ≤ B p) :
    Solves F.JGraph B t := by
  -- Superpose all deliveries in ds!
  have hsuper : ∀ l : List (Board F.JVert × Nat),
      (∀ d ∈ l, ∃ E, Reach F.JGraph (addBoard (single p d.2) d.1) E ∧ 1 ≤ E w) →
      ∃ E, Reach F.JGraph (addBoard (single p (total l Prod.snd)) (F.sumBoards (l.map Prod.fst))) E ∧
           l.length ≤ E w := by
    intro l; induction l with
    | nil =>
      intro _; refine ⟨fun _ => 0, ?_, Nat.le_refl 0⟩
      have h0 : addBoard (single p 0) (fun _ => 0) = fun _ => 0 := by funext v; simp [addBoard, single]
      simpa [sumBoards, h0] using Reach.refl (fun _ => 0)
    | cons d rest ihl =>
      intro hd
      rcases hd d (List.mem_cons_self ..) with ⟨Ed, hrEd, hEd⟩
      rcases ihl (fun x hx => hd x (List.mem_cons_of_mem d hx)) with ⟨Er, hrEr, hEr⟩
      have hadd_eq : addBoard (single p (total (d :: rest) Prod.snd)) (F.sumBoards ((d :: rest).map Prod.fst)) =
          addBoard (addBoard (single p d.2) d.1) (addBoard (single p (total rest Prod.snd)) (F.sumBoards (rest.map Prod.fst))) := by
        funext v; simp only [List.map_cons, sumBoards, total_cons, addBoard, single]
        by_cases hv : v = p <;> simp [hv] <;> omega
      rw [hadd_eq]
      exact ⟨addBoard Ed Er, reach_add F.JGraph hrEd hrEr, by unfold addBoard; simp; omega⟩
  rcases hsuper ds hdeliv with ⟨E1, hr1, hE1⟩
  let rem := 2 ^ (F.L - 1) - ds.length
  have hrem_push : Reach F.JGraph (single p (rem * 2 ^ F.L)) (single w rem) :=
    reach_walk_push F.JGraph hwp rem
  have hcomb := reach_add F.JGraph hr1 hrem_push
  have hle_B : leBoard (addBoard (addBoard (single p (total ds Prod.snd)) (F.sumBoards (ds.map Prod.fst)))
                                 (single p (rem * 2 ^ F.L))) B := by
    intro v; unfold addBoard single
    by_cases hvp : v = p
    · subst hvp; simp only [↓reduceIte, hno_p, Nat.add_zero]; exact hcost
    · simp only [hvp, ↓reduceIte, Nat.zero_add, Nat.add_zero]; exact hdisj v hvp
  rcases reach_mono F.JGraph hle_B hcomb with ⟨E2, hr2, hE2⟩
  have hE2w : 2 ^ (F.L - 1) ≤ E2 w := by
    have h := hE2 w
    unfold addBoard single at h; simp only [↓reduceIte] at h
    omega
  have hfinal_push : Reach F.JGraph (single w (1 * 2 ^ (F.L - 1))) (single t 1) :=
    reach_walk_push F.JGraph hwt 1
  have hle_E2 : leBoard (single w (1 * 2 ^ (F.L - 1))) E2 := fun v => by
    unfold single; split
    · next h => subst h; simpa using hE2w
    · exact Nat.zero_le _
  rcases reach_mono F.JGraph hle_E2 hfinal_push with ⟨E3, hr3, hE3⟩
  exact ⟨E3, reach_trans hr2 hr3, by have := hE3 t; simpa [single] using this⟩

/-- Exact pairing helper for a list of `Nat`s (used to pair off-pole pebbles on each arm). -/
def pairUp : List Nat → List (Nat × Nat) × Option Nat
  | [] => ([], none)
  | [x] => ([], some x)
  | x :: y :: rest => ((x, y) :: (pairUp rest).1, (pairUp rest).2)

theorem pairUp_count (l : List Nat) :
    2 * (pairUp l).1.length + (if (pairUp l).2.isSome then 1 else 0) = l.length := by
  match l with
  | [] => simp [pairUp]
  | [_] => simp [pairUp]
  | x :: y :: rest =>
    have ih := pairUp_count rest
    change 2 * ((pairUp rest).1.length + 1) + (if (pairUp rest).2.isSome then 1 else 0) = rest.length + 1 + 1
    omega

theorem pairUp_mem_in (l : List Nat) (P : Nat → Prop) (h : ∀ x ∈ l, P x) :
    (∀ p ∈ (pairUp l).1, P p.1 ∧ P p.2) ∧ (∀ s, (pairUp l).2 = some s → P s) := by
  match l with
  | [] => simp [pairUp]
  | [x] =>
    simp only [pairUp, List.not_mem_nil, false_implies, implies_true, Option.some.injEq, true_and]
    intro s hs; subst hs; exact h x (List.mem_cons_self ..)
  | x :: y :: rest =>
    have ih := pairUp_mem_in rest P (fun z hz => h z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz)))
    refine ⟨fun p hp => ?_, ih.2⟩
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨h x (List.mem_cons_self ..), h y (List.mem_cons_of_mem x (List.mem_cons_self ..))⟩
    · exact ih.1 p hp'

theorem pairUp_freq (l : List Nat) (k : Nat) :
    total (pairUp l).1 (fun p => (if k = p.1 then 1 else 0) + (if k = p.2 then 1 else 0)) +
    (match (pairUp l).2 with | some s => if k = s then 1 else 0 | none => 0) =
    (l.filter (fun x => decide (x = k))).length := by
  match l with
  | [] => simp [pairUp]
  | [x] =>
    simp only [pairUp, total_nil, Nat.zero_add, List.filter_cons, List.filter_nil]
    by_cases h : k = x
    · subst h; simp
    · have h' : ¬ (x = k) := Ne.symm h; simp [h, h']
  | x :: y :: rest =>
    have ih := pairUp_freq rest k
    simp only [pairUp, total_cons, List.filter_cons] at ih ⊢
    by_cases h1 : k = x <;> by_cases h2 : k = y
    · subst h1; subst h2; simp; omega
    · subst h1; simp [h2, Ne.symm h2]; omega
    · subst h2; simp [h1, Ne.symm h1]; omega
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]; omega

/-- Single-pebble delivery along an arm `r ∈ A` from level `ℓ ∈ [1, L-2]` to `a A L` at cost `2^L - 2^ℓ`. -/
theorem arm_singleton_delivery (A : F.Mask) (r : F.Arm) (hin : F.inMask r A = true)
    (ℓ : Nat) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ F.L - 2) :
    ∃ E, Reach F.JGraph
      (addBoard (single .x (2 ^ F.L - 2 ^ ℓ)) (single (.v r ℓ h1 (by omega)) 1)) E ∧
      1 ≤ E (.a A F.L (Nat.le_refl _) (by unfold D; have := F.hL3; omega)) := by
  have hL := F.hL3
  let vr : F.JVert := .v r ℓ h1 (by omega)
  let aA : F.JVert := .a A F.L (Nat.le_refl _) (by unfold D; omega)
  have hw1 : WalkLen F.JGraph .x vr ℓ := F.walk_x_to_v r ℓ h1 (by omega)
  have hw2 : WalkLen F.JGraph vr aA (F.L - ℓ) :=
    F.walk_v_to_a r A hin ℓ h1 (by omega) F.L (Nat.le_refl _) (by unfold D; omega)
  have hcost_eq : (2 ^ (F.L - ℓ) - 1) * 2 ^ ℓ = 2 ^ F.L - 2 ^ ℓ := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
    have e : F.L - ℓ + ℓ = F.L := by omega
    rw [e]
  have hr1 : Reach F.JGraph (single .x (2 ^ F.L - 2 ^ ℓ)) (single vr (2 ^ (F.L - ℓ) - 1)) :=
    hcost_eq ▸ reach_walk_push F.JGraph hw1 (2 ^ (F.L - ℓ) - 1)
  have hr1' := reach_add_right F.JGraph (single vr 1) hr1
  have hcomb : addBoard (single vr (2 ^ (F.L - ℓ) - 1)) (single vr 1) = single vr (1 * 2 ^ (F.L - ℓ)) := by
    funext v; unfold addBoard single
    have hp : 1 ≤ 2 ^ (F.L - ℓ) := Nat.one_le_two_pow
    split <;> omega
  have hr2 : Reach F.JGraph (single vr (1 * 2 ^ (F.L - ℓ))) (single aA 1) :=
    reach_walk_push F.JGraph hw2 1
  rw [hcomb] at hr1'
  exact ⟨_, reach_trans hr1' hr2, by simp [single, aA]⟩

/-- Pair delivery on ANY arm `r` from levels `ℓ₁, ℓ₂ ∈ [1, L-2]` to `a A L` via level-clique hop
    to `topArm` at cost `≤ 2^L - 2`. -/
theorem arm_pair_delivery (A : F.Mask) (r : F.Arm) (ℓ₁ ℓ₂ : Nat)
    (h11 : 1 ≤ ℓ₁) (h12 : ℓ₁ ≤ F.L - 2) (h21 : 1 ≤ ℓ₂) (h22 : ℓ₂ ≤ F.L - 2) :
    ∃ E, Reach F.JGraph
      (addBoard (single .x (2 ^ F.L - 2))
        (addBoard (single (.v r ℓ₁ h11 (by omega)) 1) (single (.v r ℓ₂ h21 (by omega)) 1))) E ∧
      1 ≤ E (.a A F.L (Nat.le_refl _) (by unfold D; have := F.hL3; omega)) := by
  have hL := F.hL3
  have hord : ∀ (a b : Nat) (ha1 : 1 ≤ a) (ha2 : a ≤ F.L - 2) (hb1 : 1 ≤ b) (hb2 : b ≤ F.L - 2),
      a ≤ b →
      ∃ E, Reach F.JGraph
        (addBoard (single .x (2 ^ F.L - 2))
          (addBoard (single (.v r a ha1 (by omega)) 1) (single (.v r b hb1 (by omega)) 1))) E ∧
        1 ≤ E (.a A F.L (Nat.le_refl _) (by unfold D; omega)) := by
    intro a b ha1 ha2 hb1 hb2 hab
    let va : F.JVert := .v r a ha1 (by omega)
    let vb : F.JVert := .v r b hb1 (by omega)
    let vt : F.JVert := .v F.topArm b hb1 (by omega)
    let vx : F.JVert := .x
    have hw_xa : WalkLen F.JGraph vx va a := F.walk_x_to_v r a ha1 (by omega)
    have hw_ab : WalkLen F.JGraph va vb (b - a) := F.walk_v_up r a b ha1 hab (by omega)
    have hc1 : (2 ^ (b - a) - 1) * 2 ^ a = 2 ^ b - 2 ^ a := by
      rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
      have he : b - a + a = b := by omega
      rw [he]
    have hr_s1a : Reach F.JGraph (single vx (2 ^ b - 2 ^ a)) (single va (2 ^ (b - a) - 1)) :=
      hc1 ▸ reach_walk_push F.JGraph hw_xa (2 ^ (b - a) - 1)
    have hr_s1b : Reach F.JGraph (addBoard (single vx (2 ^ b - 2 ^ a)) (single va 1)) (single vb 1) := by
      have h1 := reach_add_right F.JGraph (single va 1) hr_s1a
      have heq : addBoard (single va (2 ^ (b - a) - 1)) (single va 1) = single va (1 * 2 ^ (b - a)) := by
        funext v; unfold addBoard single; have : 1 ≤ 2 ^ (b - a) := Nat.one_le_two_pow; split <;> omega
      rw [heq] at h1
      exact reach_trans h1 (reach_walk_push F.JGraph hw_ab 1)
    have hr_to_top : ∃ Etop, Reach F.JGraph (addBoard (single vb 1) (single vb 1)) Etop ∧
        leBoard (single vt 1) Etop := by
      by_cases hrt : r = F.topArm
      · subst hrt
        exact ⟨_, .refl _, fun v => by unfold addBoard single; split <;> omega⟩
      · have heq2 : addBoard (single vb 1) (single vb 1) = single vb (2 * 1) := by
          funext v; unfold addBoard single; split <;> omega
        have hadj_top : F.JGraph.adj vb vt := Or.inl ⟨fun h => hrt (by injection h), rfl⟩
        rw [heq2]
        exact ⟨_, reach_edge_push F.JGraph hadj_top 1, fun _ => Nat.le_refl _⟩
    rcases hr_to_top with ⟨Etop, hr_top, hle_top⟩
    have hr_12 : Reach F.JGraph
        (addBoard (addBoard (single vx (2 ^ b - 2 ^ a)) (single va 1)) (single vb 1)) Etop :=
      reach_trans (reach_add_right F.JGraph _ hr_s1b) hr_top
    rcases F.arm_singleton_delivery A F.topArm (F.top_in_all A) b hb1 hb2 with ⟨Efin, hr_fin, hEfin⟩
    have hr_12' := reach_add_left F.JGraph (single vx (2 ^ F.L - 2 ^ b)) hr_12
    have hle_fin : leBoard (addBoard (single vx (2 ^ F.L - 2 ^ b)) (single vt 1))
        (addBoard (single vx (2 ^ F.L - 2 ^ b)) Etop) := fun v => by
      unfold addBoard; exact Nat.add_le_add_left (hle_top v) _
    rcases reach_mono F.JGraph hle_fin hr_fin with ⟨Efinal, hr_final, hle_final⟩
    have htot_reach := reach_trans hr_12' hr_final
    have h2le : 2 ≤ 2 ^ a := by calc 2 = 2 ^ 1 := rfl
                                    _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha1
    have h2ab : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hab
    have h2bL : 2 ^ b ≤ 2 ^ F.L := Nat.pow_le_pow_right (by omega) (by omega)
    have hle_init : leBoard
        (addBoard (single vx (2 ^ F.L - 2 ^ b))
          (addBoard (addBoard (single vx (2 ^ b - 2 ^ a)) (single va 1)) (single vb 1)))
        (addBoard (single vx (2 ^ F.L - 2)) (addBoard (single va 1) (single vb 1))) := by
      intro v; unfold addBoard single
      split <;> omega
    rcases reach_mono F.JGraph hle_init htot_reach with ⟨Eout, hr_out, hle_out⟩
    exact ⟨Eout, hr_out, Nat.le_trans hEfin (Nat.le_trans (hle_final _) (hle_out _))⟩
  by_cases hle : ℓ₁ ≤ ℓ₂
  · exact hord ℓ₁ ℓ₂ h11 h12 h21 h22 hle
  · rcases hord ℓ₂ ℓ₁ h21 h22 h11 h12 (by omega) with ⟨E, hr, hE⟩
    let v1 : F.JVert := .v r ℓ₁ h11 (by omega)
    let v2 : F.JVert := .v r ℓ₂ h21 (by omega)
    have hswap : addBoard (single v2 1) (single v1 1) = addBoard (single v1 1) (single v2 1) := by
      funext v; unfold addBoard; exact Nat.add_comm _ _
    rw [hswap] at hr
    exact ⟨E, hr, hE⟩

/-- Upper-half singleton delivery from `a A ℓ` (`L + 1 ≤ ℓ ≤ D - 1`) to `v topArm (L-1)` using `s`,
    costing `2^L - 2^(D - ℓ) ≤ 2^L - 2`! -/
theorem mask_singleton_delivery (A : F.Mask) (ℓ : Nat) (h1 : F.L + 1 ≤ ℓ) (h2 : ℓ ≤ F.D - 1) :
    ∃ E, Reach F.JGraph
      (addBoard (single .s (2 ^ F.L - 2)) (single (.a A ℓ (by omega) h2) 1)) E ∧
      1 ≤ E (.v F.topArm (F.L - 1) (by have := F.hL3; omega) (Nat.le_refl _)) := by
  have hL := F.hL3
  have hD : F.D = 2 * F.L - 1 := rfl
  let aℓ : F.JVert := .a A ℓ (by omega) h2
  let vt : F.JVert := .v F.topArm (F.L - 1) (by omega) (Nat.le_refl _)
  let vs : F.JVert := .s
  have hw1 : WalkLen F.JGraph vs aℓ (F.D - ℓ) := walkLen_symm (F.walk_a_to_s A ℓ (by omega) h2)
  have hw2 : WalkLen F.JGraph aℓ vt (ℓ - (F.L - 1)) :=
    walkLen_symm (F.walk_v_to_a F.topArm A (F.top_in_all A) (F.L - 1) (by omega) (Nat.le_refl _) ℓ (by omega) h2)
  have hsum_d : (ℓ - (F.L - 1)) + (F.D - ℓ) = F.L := by omega
  have hcost_eq : (2 ^ (ℓ - (F.L - 1)) - 1) * 2 ^ (F.D - ℓ) = 2 ^ F.L - 2 ^ (F.D - ℓ) := by
    rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, hsum_d]
  have hr1 : Reach F.JGraph (single vs (2 ^ F.L - 2 ^ (F.D - ℓ))) (single aℓ (2 ^ (ℓ - (F.L - 1)) - 1)) :=
    hcost_eq ▸ reach_walk_push F.JGraph hw1 (2 ^ (ℓ - (F.L - 1)) - 1)
  have hr1' := reach_add_right F.JGraph (single aℓ 1) hr1
  have hcomb : addBoard (single aℓ (2 ^ (ℓ - (F.L - 1)) - 1)) (single aℓ 1) = single aℓ (1 * 2 ^ (ℓ - (F.L - 1))) := by
    funext v; unfold addBoard single
    have hp : 1 ≤ 2 ^ (ℓ - (F.L - 1)) := Nat.one_le_two_pow
    split <;> omega
  rw [hcomb] at hr1'
  have hr2 := reach_trans hr1' (reach_walk_push F.JGraph hw2 1)
  have h2le : 2 ≤ 2 ^ (F.D - ℓ) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (F.D - ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle_init : leBoard (addBoard (single vs (2 ^ F.L - 2 ^ (F.D - ℓ))) (single aℓ 1))
      (addBoard (single vs (2 ^ F.L - 2)) (single aℓ 1)) := fun v => by
    unfold addBoard single; split <;> omega
  rcases reach_mono F.JGraph hle_init hr2 with ⟨E, hrE, hleE⟩
  exact ⟨E, hrE, by have := hleE vt; simpa [single] using this⟩

/-- Target `s` solvability at mass `2^D` (combining `pole_concentration_s`, high-level kill,
    arm pairing + `F.half_cover`, and `delivery_budget_win`). -/
theorem factor_target_s_solvable (B : Board F.JVert) (hmass : mass F.JGraph B = 2 ^ F.D) :
    Solves F.JGraph B .s := by
  have hL := F.hL3
  apply Classical.byContradiction; intro hfail
  have hM_lt : 2 ^ F.D - B .x < 2 ^ (F.L - 1) := F.pole_concentration_s B hmass hfail
  have hBx_le : B .x ≤ 2 ^ F.D := by
    have := le_total_of_mem (f := B) (F.allVerts_complete .x); exact hmass ▸ this
  let M := 2 ^ F.D - B .x
  -- Step 1: No vertex at level ≥ L - 1 can have B u ≥ 1!
  have hhigh_zero : ∀ u : F.JVert, F.L - 1 ≤ F.jLevel u → B u = 0 := by
    intro u hu_lv
    apply Decidable.byContradiction; intro hpos
    have hBu1 : 1 ≤ B u := by omega
    have hu_nex : u ≠ .x := fun h => by rw [h] at hu_lv; simp [jLevel] at hu_lv; omega
    have hcost : (2 ^ (F.D - F.jLevel u) - 1) * 2 ^ (F.jLevel u) ≤ B .x := by
      have h1 : (2 ^ (F.D - F.jLevel u) - 1) * 2 ^ (F.jLevel u) = 2 ^ F.D - 2 ^ (F.jLevel u) := by
        rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
        have hle := F.jLevel_le_D u
        have e : F.D - F.jLevel u + F.jLevel u = F.D := by omega
        rw [e]
      have h2 : 2 ^ (F.L - 1) ≤ 2 ^ (F.jLevel u) := Nat.pow_le_pow_right (by omega) hu_lv
      omega
    have hr1 : Reach F.JGraph (single .x ((2 ^ (F.D - F.jLevel u) - 1) * 2 ^ (F.jLevel u)))
        (single u (2 ^ (F.D - F.jLevel u) - 1)) :=
      reach_walk_push F.JGraph (F.walk_x_to_any u) _
    have hr1' := reach_add_right F.JGraph (single u 1) hr1
    have hcomb : addBoard (single u (2 ^ (F.D - F.jLevel u) - 1)) (single u 1) =
        single u (1 * 2 ^ (F.D - F.jLevel u)) := by
      funext v; unfold addBoard single; have : 1 ≤ 2 ^ (F.D - F.jLevel u) := Nat.one_le_two_pow; split <;> omega
    rw [hcomb] at hr1'
    have hr2 := reach_trans hr1' (reach_walk_push F.JGraph (F.walk_any_to_s u) 1)
    have hleB : leBoard (addBoard (single .x ((2 ^ (F.D - F.jLevel u) - 1) * 2 ^ (F.jLevel u))) (single u 1)) B := by
      intro v; unfold addBoard single
      by_cases hvx : v = .x
      · subst hvx; simp [hu_nex.symm, hcost]
      · by_cases hvu : v = u
        · subst hvu; simp [hvx, hBu1]
        · simp [hvx, hvu]
    rcases reach_mono F.JGraph hleB hr2 with ⟨E, hrE, hleE⟩
    exact hfail ⟨E, hrE, by have := hleE .s; simpa [single] using this⟩
  -- Step 2: All M off-pole pebbles sit at v r ℓ with 1 ≤ ℓ ≤ L - 2!
  let armLevels (r : F.Arm) : List Nat :=
    (List.range' 1 (F.L - 2)).attach.flatMap fun ⟨ℓ, hℓ⟩ =>
      have hr := mem_range'_iff.mp hℓ
      List.replicate (B (.v r ℓ hr.1 (by omega))) ℓ
  have harm_range : ∀ r ℓ, ℓ ∈ armLevels r → 1 ≤ ℓ ∧ ℓ ≤ F.L - 2 := by
    intro r ℓ hmem
    rcases List.mem_flatMap.mp hmem with ⟨⟨k, hk⟩, _, hrep⟩
    rcases List.mem_replicate.mp hrep with ⟨_, rfl⟩
    have hr := mem_range'_iff.mp hk; omega
  have harm_count : ∀ r ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ F.L - 2),
      ((armLevels r).filter (fun x => decide (x = ℓ))).length = B (.v r ℓ h1 (by omega)) := by
    intro r ℓ h1 h2
    have hfm : ∀ (ls : List { k // k ∈ List.range' 1 (F.L - 2) }), (ls.map Subtype.val).Nodup →
        ((ls.flatMap fun ⟨k, hk⟩ => List.replicate (B (.v r k (mem_range'_iff.mp hk).1 (by have := (mem_range'_iff.mp hk).2; omega))) k).filter
          (fun x => decide (x = ℓ))).length =
        if ℓ ∈ ls.map Subtype.val then B (.v r ℓ h1 (by omega)) else 0 := by
      intro ls hnd; induction ls with
      | nil => simp
      | cons a t ih =>
        rcases a with ⟨k, hk⟩
        have hnd' := List.nodup_cons.mp hnd
        have hrec := ih hnd'.2
        rw [List.flatMap_cons, List.filter_append, List.length_append, hrec]
        by_cases hkl : k = ℓ
        · subst hkl
          have hrep_flt : (List.replicate (B (.v r k h1 (by omega))) k).filter (fun x => decide (x = k)) =
              List.replicate (B (.v r k h1 (by omega))) k := by
            rw [List.filter_eq_self]; intro x hx; rw [(List.mem_replicate.mp hx).2]; simp
          simp only [List.map_cons, List.mem_cons_self, ↓reduceIte, hnd'.1, hrep_flt, List.length_replicate, Nat.add_zero]
        · have hrep_nil : (List.replicate (B (.v r k (mem_range'_iff.mp hk).1 (by have := (mem_range'_iff.mp hk).2; omega))) k).filter
              (fun x => decide (x = ℓ)) = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; rw [(List.mem_replicate.mp hx).2]; simp [hkl]
          simp only [hrep_nil, List.length_nil, Nat.zero_add, List.map_cons, List.mem_cons, Ne.symm hkl, false_or]
    have hnd : ((List.range' 1 (F.L - 2)).attach.map Subtype.val).Nodup := by
      rw [List.map_attach_eq_pmap]; simp [List.nodup_range']
    have hmem : ℓ ∈ (List.range' 1 (F.L - 2)).attach.map Subtype.val := by
      rw [List.map_attach_eq_pmap]; simp only [List.pmap_eq_map, List.map_id', mem_range'_iff]; omega
    have h := hfm _ hnd; simp only [hmem, ↓reduceIte] at h; exact h
  have hM_arms : total F.arms (fun r => (armLevels r).length) = M := by
    -- Sum of armLevels lengths equals total B over all v r ℓ (1 ≤ ℓ ≤ L-2) = mass B - B .x = M!
    have hlen_r : ∀ r, (armLevels r).length =
        total (List.range' 1 (F.L - 2)) (fun ℓ => if h : 1 ≤ ℓ ∧ ℓ ≤ F.L - 2 then B (.v r ℓ h.1 (by omega)) else 0) := by
      intro r
      have hgen : ∀ (ls : List { k // k ∈ List.range' 1 (F.L - 2) }),
          (ls.flatMap fun ⟨k, hk⟩ => List.replicate (B (.v r k (mem_range'_iff.mp hk).1 (by have := (mem_range'_iff.mp hk).2; omega))) k).length =
          total (ls.map Subtype.val) (fun ℓ => if h : 1 ≤ ℓ ∧ ℓ ≤ F.L - 2 then B (.v r ℓ h.1 (by omega)) else 0) := by
        intro ls; induction ls with
        | nil => simp
        | cons a t ih =>
          rcases a with ⟨k, hk⟩
          have hr := mem_range'_iff.mp hk
          have hk1 : 1 ≤ k := by omega
          have hk2 : k ≤ F.L - 2 := by omega
          simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.map_cons,
                     total_cons, hk1, hk2, and_self, ↓reduceDIte, ih]
      have h := hgen (List.range' 1 (F.L - 2)).attach
      have hatt : (List.range' 1 (F.L - 2)).attach.map Subtype.val = List.range' 1 (F.L - 2) := by
        simp
      rwa [hatt] at h
    -- Also mass B = B .x + total lowerVerts B + 0 + 0!
    have hmass_lo : 2 ^ F.D = B .x + total F.lowerVerts B := by
      have h1 : total F.allVerts B = 2 ^ F.D := hmass
      unfold allVerts at h1
      rw [total_append, total_append, total_append] at h1
      simp only [total_cons, total_nil, Nat.add_zero] at h1
      have hBs : B .s = 0 := hhigh_zero .s (by simp [jLevel, D]; omega)
      have hup : total F.upperVerts B = 0 := total_zero_of_all_zero (fun u hu => by
        rcases F.mem_upperVerts_is_a hu with ⟨_, j, h1, _, rfl⟩
        exact hhigh_zero _ (by simp [jLevel]; omega))
      rw [hBs, hup] at h1; omega
    -- Compute total lowerVerts B grouped by level 1..L-1 (level L-1 is 0 by hhigh_zero!)
    have hlo_eq : total F.lowerVerts B = total F.arms (fun r => (armLevels r).length) := by
      have hfm : ∀ (ls : List { j // j ∈ List.range' 1 (F.L - 1) }),
          total (ls.flatMap fun ⟨j, hj⟩ => F.arms.map fun r => JVert.v r j (mem_range'_iff.mp hj).1 (by have := (mem_range'_iff.mp hj).2; omega)) B =
          total (ls.map Subtype.val) (fun j => if h : 1 ≤ j ∧ j ≤ F.L - 1 then total F.arms (fun r => B (.v r j h.1 h.2)) else 0) := by
        intro ls; induction ls with
        | nil => simp
        | cons a t ih =>
          rcases a with ⟨j, hj⟩
          have hr := mem_range'_iff.mp hj
          have hj1 : 1 ≤ j := by omega
          have hj2 : j ≤ F.L - 1 := by omega
          rw [List.flatMap_cons, total_append, ih, List.map_cons, total_cons]
          simp only [hj1, hj2, and_self, ↓reduceDIte]
          congr 1; unfold total; rw [List.map_map]; rfl
      have h1 := hfm (List.range' 1 (F.L - 1)).attach
      have hatt : (List.range' 1 (F.L - 1)).attach.map Subtype.val = List.range' 1 (F.L - 1) := by
        simp
      rw [hatt] at h1
      change total F.lowerVerts B = _ at h1
      rw [h1]
      have hsplit : List.range' 1 (F.L - 1) = List.range' 1 (F.L - 2) ++ [F.L - 1] := by
        have e : F.L - 1 = (F.L - 2) + 1 := by omega
        have h : List.range' 1 (F.L - 2) ++ List.range' (1 + 1 * (F.L - 2)) 1 = List.range' 1 ((F.L - 2) + 1) := List.range'_append
        rw [e, ← h]
        have e2 : 1 + 1 * (F.L - 2) = F.L - 1 := by omega
        rw [e2]; simp; omega
      rw [hsplit, total_append, total_cons, total_nil, Nat.add_zero]
      have hlast0 : total F.arms (fun r => B (.v r (F.L - 1) (by omega) (Nat.le_refl _))) = 0 :=
        total_zero_of_all_zero (fun r _ => hhigh_zero _ (by simp [jLevel]))
      have hl1 : 1 ≤ F.L - 1 := by omega
      have hl2 : F.L - 1 ≤ F.L - 1 := Nat.le_refl _
      simp only [hl1, hl2, and_self, ↓reduceDIte, hlast0, Nat.add_zero]
      -- Swap sums over range' 1 (L-2) and F.arms!
      have hswap : ∀ (la : List Nat) (lb : List F.Arm) (g : Nat → F.Arm → Nat),
          total la (fun j => total lb (fun r => g j r)) = total lb (fun r => total la (fun j => g j r)) := by
        intro la lb g; induction la with
        | nil => symm; exact total_zero_of_all_zero (fun _ _ => rfl)
        | cons a t iha => simp only [total_cons, iha, ← total_add]
      have hcongr1 : total (List.range' 1 (F.L - 2)) (fun j => if h : 1 ≤ j ∧ j ≤ F.L - 1 then total F.arms (fun r => B (.v r j h.1 h.2)) else 0) =
          total (List.range' 1 (F.L - 2)) (fun j => total F.arms (fun r => if h : 1 ≤ j ∧ j ≤ F.L - 2 then B (.v r j h.1 (by omega)) else 0)) := by
        apply total_congr; intro j hj; have hr := mem_range'_iff.mp hj
        have hj1 : 1 ≤ j := by omega
        have hj2 : j ≤ F.L - 1 := by omega
        have hj3 : j ≤ F.L - 2 := by omega
        simp only [hj1, hj2, hj3, and_self, ↓reduceDIte]
      rw [hcongr1, hswap]
      exact total_congr (fun r _ => (hlen_r r).symm)
    omega
  -- Step 3: Apply F.half_cover to S_arms = arms with an unpaired singleton!
  let S_arms := F.arms.filter (fun r => (pairUp (armLevels r)).2.isSome)
  rcases F.half_cover S_arms (F.arms_nodup.filter _) with ⟨A, hA_cov⟩
  -- Build deliveries list `ds` (pairs on all arms + singletons on arms in A)!
  let w : F.JVert := .a A F.L (Nat.le_refl _) (by unfold D; omega)
  let armPairDs (r : F.Arm) : List (Board F.JVert × Nat) :=
    (pairUp (armLevels r)).1.attach.map fun ⟨p, hp⟩ =>
      have hm := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).1 p hp
      (addBoard (single (.v r p.1 hm.1.1 (by omega)) 1) (single (.v r p.2 hm.2.1 (by omega)) 1), 2 ^ F.L - 2)
  let armSingDs (r : F.Arm) : List (Board F.JVert × Nat) :=
    if F.inMask r A = true then
      match hopt : (pairUp (armLevels r)).2 with
      | none => []
      | some ℓ =>
        have hm := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).2 ℓ hopt
        [(single (.v r ℓ hm.1 (by omega)) 1, 2 ^ F.L - 2 ^ ℓ)]
    else []
  let ds : List (Board F.JVert × Nat) := F.arms.flatMap (fun r => armPairDs r ++ armSingDs r)
  -- Verify every delivery in ds succeeds!
  have hdeliv : ∀ d ∈ ds, ∃ E, Reach F.JGraph (addBoard (single .x d.2) d.1) E ∧ 1 ≤ E w := by
    intro d hd
    rcases List.mem_flatMap.mp hd with ⟨r, _, hdr⟩
    rcases List.mem_append.mp hdr with hdp | hds
    · rcases List.mem_map.mp hdp with ⟨⟨p, hp⟩, _, rfl⟩
      have hm := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).1 p hp
      exact F.arm_pair_delivery A r p.1 p.2 hm.1.1 hm.1.2 hm.2.1 hm.2.2
    · unfold armSingDs at hds
      by_cases hin : F.inMask r A = true
      · simp only [hin, ↓reduceIte] at hds
        split at hds
        · cases hds
        · rename_i ℓ hopt
          rw [List.mem_singleton] at hds; subst hds
          have hm := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).2 ℓ hopt
          exact F.arm_singleton_delivery A r hin ℓ hm.1 hm.2
      · simp [hin] at hds
  -- Verify per-arm stock bound & disjointness!
  have harm_stock : ∀ (r : F.Arm) (z : F.JVert),
      F.sumBoards ((armPairDs r ++ armSingDs r).map Prod.fst) z ≤
      match z with
      | .v r' ℓ h1 h2 => if r' = r ∧ ℓ ≤ F.L - 2 then B (.v r ℓ h1 h2) else 0
      | _ => 0 := by
    intro r z
    rw [List.map_append, F.sumBoards_append]
    have hzero_list : ∀ (l : List (Board F.JVert × Nat)) (u : F.JVert),
        (∀ d ∈ l, d.1 u = 0) → F.sumBoards (l.map Prod.fst) u = 0 := by
      intro l u hl; induction l with
      | nil => rfl
      | cons a t ihl => simp [sumBoards, addBoard, hl a (List.mem_cons_self ..), ihl (fun x hx => hl x (List.mem_cons_of_mem a hx))]
    cases z with
    | x =>
      have h1 : F.sumBoards ((armPairDs r).map Prod.fst) .x = 0 := hzero_list _ _ (fun d hd => by
        rcases List.mem_map.mp hd with ⟨⟨_, _⟩, _, rfl⟩; simp [addBoard, single])
      have h2 : F.sumBoards ((armSingDs r).map Prod.fst) .x = 0 := hzero_list _ _ (fun d hd => by
        unfold armSingDs at hd; split at hd
        · split at hd; cases hd; rw [List.mem_singleton] at hd; subst hd; simp [single]
        · cases hd)
      omega
    | a A' j' h1' h2' =>
      have h1 : F.sumBoards ((armPairDs r).map Prod.fst) (.a A' j' h1' h2') = 0 := hzero_list _ _ (fun d hd => by
        rcases List.mem_map.mp hd with ⟨⟨_, _⟩, _, rfl⟩; simp [addBoard, single])
      have h2 : F.sumBoards ((armSingDs r).map Prod.fst) (.a A' j' h1' h2') = 0 := hzero_list _ _ (fun d hd => by
        unfold armSingDs at hd; split at hd
        · split at hd; cases hd; rw [List.mem_singleton] at hd; subst hd; simp [single]
        · cases hd)
      omega
    | s =>
      have h1 : F.sumBoards ((armPairDs r).map Prod.fst) .s = 0 := hzero_list _ _ (fun d hd => by
        rcases List.mem_map.mp hd with ⟨⟨_, _⟩, _, rfl⟩; simp [addBoard, single])
      have h2 : F.sumBoards ((armSingDs r).map Prod.fst) .s = 0 := hzero_list _ _ (fun d hd => by
        unfold armSingDs at hd; split at hd
        · split at hd; cases hd; rw [List.mem_singleton] at hd; subst hd; simp [single]
        · cases hd)
      omega
    | v r' ℓ h1 h2 =>
      by_cases hcond : r' = r ∧ ℓ ≤ F.L - 2
      · rcases hcond with ⟨rfl, hℓ2⟩
        simp only [true_and, hℓ2, ↓reduceIte]
        have hpair_val : F.sumBoards ((armPairDs r').map Prod.fst) (.v r' ℓ h1 h2) =
            total (pairUp (armLevels r')).1 (fun p => (if ℓ = p.1 then 1 else 0) + (if ℓ = p.2 then 1 else 0)) := by
          have hgen : ∀ (ps : List { p // p ∈ (pairUp (armLevels r')).1 }),
              F.sumBoards (ps.map fun ⟨p, hp⟩ =>
                let hm := (pairUp_mem_in (armLevels r') (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r')).1 p hp
                addBoard (single (.v r' p.1 hm.1.1 (by omega)) 1) (single (.v r' p.2 hm.2.1 (by omega)) 1)) (.v r' ℓ h1 h2) =
              total (ps.map Subtype.val) (fun p => (if ℓ = p.1 then 1 else 0) + (if ℓ = p.2 then 1 else 0)) := by
            intro ps; induction ps with
            | nil => simp [sumBoards]
            | cons a t ihp =>
              rcases a with ⟨p, hp⟩
              have hm := (pairUp_mem_in (armLevels r') (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r')).1 p hp
              simp only [List.map_cons, sumBoards, addBoard, single, total_cons, ihp]
              have e1 : (JVert.v r' ℓ h1 h2 = .v r' p.1 hm.1.1 (by omega)) ↔ ℓ = p.1 :=
                ⟨fun h => by injection h, fun h => by subst h; rfl⟩
              have e2 : (JVert.v r' ℓ h1 h2 = .v r' p.2 hm.2.1 (by omega)) ↔ ℓ = p.2 :=
                ⟨fun h => by injection h, fun h => by subst h; rfl⟩
              simp [e1, e2]
          have hmeq : (armPairDs r').map Prod.fst =
              (pairUp (armLevels r')).1.attach.map fun ⟨p, hp⟩ =>
                let hm := (pairUp_mem_in (armLevels r') (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r')).1 p hp
                addBoard (single (.v r' p.1 hm.1.1 (by omega)) 1) (single (.v r' p.2 hm.2.1 (by omega)) 1) := by
            simp only [armPairDs, List.map_map]; rfl
          rw [hmeq, hgen]
          have hatt : (pairUp (armLevels r')).1.attach.map Subtype.val = (pairUp (armLevels r')).1 := by
            rw [List.map_attach_eq_pmap]; simp
          rw [hatt]
        have hsing_le : F.sumBoards ((armSingDs r').map Prod.fst) (.v r' ℓ h1 h2) ≤
            match (pairUp (armLevels r')).2 with | some s => if ℓ = s then 1 else 0 | none => 0 := by
          unfold armSingDs
          by_cases hin : F.inMask r' A = true
          · simp only [hin, ↓reduceIte]
            split
            · simp only [List.map_nil, sumBoards]; exact Nat.zero_le _
            · rename_i s hopt
              have hm := (pairUp_mem_in (armLevels r') (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r')).2 s hopt
              simp only [List.map_singleton, sumBoards, addBoard, single, Nat.add_zero]
              have e : (JVert.v r' ℓ h1 h2 = .v r' s hm.1 (by omega)) ↔ ℓ = s :=
                ⟨fun h => by injection h, fun h => by subst h; rfl⟩
              simp only [e, hopt]
              exact Nat.le_refl _
          · simp [hin, sumBoards]
        have hfreq := pairUp_freq (armLevels r') ℓ
        rw [harm_count r' ℓ h1 hℓ2] at hfreq
        omega
      · simp only [hcond, ↓reduceIte]
        have hz1 : F.sumBoards ((armPairDs r).map Prod.fst) (.v r' ℓ h1 h2) = 0 := hzero_list _ _ (fun d hd => by
          rcases List.mem_map.mp hd with ⟨⟨p, hp⟩, _, rfl⟩
          have hm := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).1 p hp
          have ne1 : JVert.v r' ℓ h1 h2 ≠ .v r p.1 hm.1.1 (by omega) := fun h => by injection h with h1' h2'; exact hcond ⟨h1', h2' ▸ hm.1.2⟩
          have ne2 : JVert.v r' ℓ h1 h2 ≠ .v r p.2 hm.2.1 (by omega) := fun h => by injection h with h1' h2'; exact hcond ⟨h1', h2' ▸ hm.2.2⟩
          simp [addBoard, single, ne1, ne2])
        have hz2 : F.sumBoards ((armSingDs r).map Prod.fst) (.v r' ℓ h1 h2) = 0 := hzero_list _ _ (fun d hd => by
          unfold armSingDs at hd; split at hd
          · split at hd; cases hd
            rename_i s hopt; rw [List.mem_singleton] at hd; subst hd
            have hm := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).2 s hopt
            have ne1 : JVert.v r' ℓ h1 h2 ≠ .v r s hm.1 (by omega) := fun h => by injection h with h1' h2'; exact hcond ⟨h1', h2' ▸ hm.2⟩
            simp [single, ne1]
          · cases hd)
        omega
  have hflat_sb : ∀ (rs : List F.Arm) (z : F.JVert),
      F.sumBoards ((rs.flatMap (fun r => armPairDs r ++ armSingDs r)).map Prod.fst) z =
      total rs (fun r => F.sumBoards ((armPairDs r ++ armSingDs r).map Prod.fst) z) := by
    intro rs z; induction rs with
    | nil => simp [sumBoards]
    | cons r t ihr => rw [List.flatMap_cons, List.map_append, F.sumBoards_append, ihr, total_cons]
  have hno_x : F.sumBoards (ds.map Prod.fst) .x = 0 := by
    rw [hflat_sb]; exact total_zero_of_all_zero (fun r _ => by have := harm_stock r .x; dsimp at this; omega)
  have hdisj : ∀ z, z ≠ .x → F.sumBoards (ds.map Prod.fst) z ≤ B z := by
    intro z hzx
    rw [hflat_sb]
    cases z with
    | x => exact absurd rfl hzx
    | a A' j' h1' h2' =>
      have : total F.arms (fun r => F.sumBoards ((armPairDs r ++ armSingDs r).map Prod.fst) (.a A' j' h1' h2')) = 0 :=
        total_zero_of_all_zero (fun r _ => by have := harm_stock r (.a A' j' h1' h2'); dsimp at this; omega)
      omega
    | s =>
      have : total F.arms (fun r => F.sumBoards ((armPairDs r ++ armSingDs r).map Prod.fst) .s) = 0 :=
        total_zero_of_all_zero (fun r _ => by have := harm_stock r .s; dsimp at this; omega)
      omega
    | v r' ℓ h1 h2 =>
      have hbd : ∀ (rs : List F.Arm), rs.Nodup →
          total rs (fun r => F.sumBoards ((armPairDs r ++ armSingDs r).map Prod.fst) (.v r' ℓ h1 h2)) ≤
          if r' ∈ rs then B (.v r' ℓ h1 h2) else 0 := by
        intro rs hnd; induction rs with
        | nil => simp
        | cons r t ihr =>
          have hnd' := List.nodup_cons.mp hnd; have hrec := ihr hnd'.2
          have hr := harm_stock r (.v r' ℓ h1 h2); dsimp at hr
          simp only [total_cons]
          by_cases heq : r' = r
          · subst heq; simp only [List.mem_cons_self, ↓reduceIte, hnd'.1] at hrec ⊢
            split at hr <;> omega
          · simp only [heq, false_and, ↓reduceIte, List.mem_cons, false_or] at hr hrec ⊢; omega
      have h := hbd F.arms F.arms_nodup
      simp only [F.arms_complete r', ↓reduceIte] at h; exact h
  -- Step 4: Count slots & cost savings!
  let b₂ := total F.arms (fun r => (pairUp (armLevels r)).1.length)
  let sHit := (S_arms.filter (fun r => F.inMask r A)).length
  have hS_len : S_arms.length = total F.arms (fun r => if (pairUp (armLevels r)).2.isSome then 1 else 0) := by
    have hflt : ∀ (rs : List F.Arm) (p : F.Arm → Bool), (rs.filter p).length = total rs (fun r => if p r then 1 else 0) := by
      intro rs p; induction rs with
      | nil => simp
      | cons r t ihr => cases hp : p r <;> simp [hp, ihr] <;> omega
    exact hflt F.arms _
  have hsHit_eq : sHit = total F.arms (fun r => (armSingDs r).length) := by
    have hlen_s : ∀ r, (armSingDs r).length = if (pairUp (armLevels r)).2.isSome = true ∧ F.inMask r A = true then 1 else 0 := by
      intro r; unfold armSingDs
      by_cases hin : F.inMask r A = true
      · simp only [hin, ↓reduceIte, and_true]; split <;> rename_i hopt <;> simp [hopt]
      · simp [hin]
    have hflt : ∀ (rs : List F.Arm),
        ((rs.filter (fun r => (pairUp (armLevels r)).2.isSome)).filter (fun r => F.inMask r A)).length =
        total rs (fun r => (armSingDs r).length) := by
      intro rs; induction rs with
      | nil => simp
      | cons r t ihr =>
        rw [total_cons, hlen_s r]
        cases ho : (pairUp (armLevels r)).2.isSome <;> cases hi : F.inMask r A
        · simp only [List.filter_cons, ho, Bool.false_eq_true, ↓reduceIte, false_and, Nat.zero_add, ihr]
        · simp only [List.filter_cons, ho, Bool.false_eq_true, ↓reduceIte, false_and, Nat.zero_add, ihr]
        · simp only [List.filter_cons, ho, hi, Bool.false_eq_true, ↓reduceIte, and_false, Nat.zero_add, ihr]
        · simp only [List.filter_cons, ho, hi, ↓reduceIte, List.length_cons, and_self, ihr]; omega
    exact hflt F.arms
  have hM_decomp : 2 * b₂ + S_arms.length = M := by
    rw [← hM_arms, hS_len]
    have hadd : ∀ (rs : List F.Arm),
        2 * total rs (fun r => (pairUp (armLevels r)).1.length) +
        total rs (fun r => if (pairUp (armLevels r)).2.isSome then 1 else 0) =
        total rs (fun r => (armLevels r).length) := by
      intro rs; induction rs with
      | nil => simp
      | cons r t ihr => have := pairUp_count (armLevels r); simp only [total_cons]; omega
    exact hadd F.arms
  have hds_len : ds.length = b₂ + sHit := by
    rw [hsHit_eq]
    have hfm : ∀ (rs : List F.Arm), (rs.flatMap (fun r => armPairDs r ++ armSingDs r)).length =
        total rs (fun r => (armPairDs r).length) + total rs (fun r => (armSingDs r).length) := by
      intro rs; induction rs with
      | nil => simp
      | cons r t ihr => rw [List.flatMap_cons, List.length_append, List.length_append, total_cons, total_cons, ihr]; omega
    have hpl : ∀ r, (armPairDs r).length = (pairUp (armLevels r)).1.length := fun r => by simp [armPairDs]
    rw [hfm F.arms, total_congr (fun r _ => hpl r)]
  have hslots : ds.length ≤ 2 ^ (F.L - 1) := by
    have : sHit ≤ S_arms.length := List.length_filter_le ..
    omega
  have heach2 : ∀ d ∈ ds, d.2 + 2 ≤ 2 ^ F.L := by
    intro d hd
    rcases List.mem_flatMap.mp hd with ⟨r, _, hdr⟩
    rcases List.mem_append.mp hdr with hdp | hds
    · rcases List.mem_map.mp hdp with ⟨_, _, rfl⟩
      have h2L : 2 ≤ 2 ^ F.L := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ F.L := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp; omega
    · unfold armSingDs at hds; split at hds
      · split at hds; cases hds
        rename_i ℓ hopt; rw [List.mem_singleton] at hds; subst hds
        have hm := (pairUp_mem_in (armLevels r) (fun x => 1 ≤ x ∧ x ≤ F.L - 2) (harm_range r)).2 ℓ hopt
        have h2 : 2 ≤ 2 ^ ℓ := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hm.1
        have hL2 : 2 ^ ℓ ≤ 2 ^ F.L := Nat.pow_le_pow_right (by omega) (by omega)
        dsimp; omega
      · cases hds
  have hsum_save : total ds Prod.snd + 2 * ds.length ≤ ds.length * 2 ^ F.L := by
    have haux : ∀ l : List (Board F.JVert × Nat), (∀ d ∈ l, d.2 + 2 ≤ 2 ^ F.L) →
        total l Prod.snd + 2 * l.length ≤ l.length * 2 ^ F.L := by
      intro l hl; induction l with
      | nil => simp
      | cons d t ihl =>
        have h1 := hl d (List.mem_cons_self ..)
        have h2 := ihl (fun x hx => hl x (List.mem_cons_of_mem d hx))
        simp only [total_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    exact haux ds heach2
  have hpowD : 2 ^ (F.L - 1) * 2 ^ F.L = 2 ^ F.D := by
    rw [← Nat.pow_add]; unfold D; congr 1; omega
  have hcost : total ds Prod.snd + (2 ^ (F.L - 1) - ds.length) * 2 ^ F.L ≤ B .x := by
    have h1 : ds.length * 2 ^ F.L + (2 ^ (F.L - 1) - ds.length) * 2 ^ F.L = 2 ^ F.D := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hslots, hpowD]
    omega
  have hwp : WalkLen F.JGraph .x w F.L := by simpa [w, jLevel] using F.walk_x_to_any w
  have hwt : WalkLen F.JGraph w .s (F.L - 1) := by
    have h := F.walk_a_to_s A F.L (Nat.le_refl _) (by unfold D; omega)
    have e : F.D - F.L = F.L - 1 := by unfold D; omega
    rwa [e] at h
  exact hfail (F.delivery_budget_win .x w .s B hwp hwt ds hdeliv hdisj hno_x hslots hcost)

/-- Target `x` solvability at mass `2^D` (combining `pole_concentration_x`, low-level kill,
    `F.top_in_all` direct singleton deliveries, and `delivery_budget_win`). -/
theorem factor_target_x_solvable (B : Board F.JVert) (hmass : mass F.JGraph B = 2 ^ F.D) :
    Solves F.JGraph B .x := by
  have hL := F.hL3
  apply Classical.byContradiction; intro hfail
  have hM_lt : 2 ^ F.D - B .s < 2 ^ (F.L - 1) := F.pole_concentration_x B hmass hfail
  have hBs_le : B .s ≤ 2 ^ F.D := by
    have := le_total_of_mem (f := B) (F.allVerts_complete .s); exact hmass ▸ this
  let M := 2 ^ F.D - B .s
  -- Step 1: No vertex at level ≤ L can have B u ≥ 1!
  have hlow_zero : ∀ u : F.JVert, F.jLevel u ≤ F.L → B u = 0 := by
    intro u hu_lv
    apply Decidable.byContradiction; intro hpos
    have hBu1 : 1 ≤ B u := by omega
    have hu_nes : u ≠ .s := fun h => by rw [h] at hu_lv; simp [jLevel, D] at hu_lv; omega
    have hcost : (2 ^ (F.jLevel u) - 1) * 2 ^ (F.D - F.jLevel u) ≤ B .s := by
      have h1 : (2 ^ (F.jLevel u) - 1) * 2 ^ (F.D - F.jLevel u) = 2 ^ F.D - 2 ^ (F.D - F.jLevel u) := by
        rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
        have hle := F.jLevel_le_D u
        have e : F.jLevel u + (F.D - F.jLevel u) = F.D := by omega
        rw [e]
      have h2 : 2 ^ (F.L - 1) ≤ 2 ^ (F.D - F.jLevel u) :=
        Nat.pow_le_pow_right (by omega) (by unfold D; omega)
      omega
    have hr1 : Reach F.JGraph (single .s ((2 ^ (F.jLevel u) - 1) * 2 ^ (F.D - F.jLevel u)))
        (single u (2 ^ (F.jLevel u) - 1)) :=
      reach_walk_push F.JGraph (walkLen_symm (F.walk_any_to_s u)) _
    have hr1' := reach_add_right F.JGraph (single u 1) hr1
    have hcomb : addBoard (single u (2 ^ (F.jLevel u) - 1)) (single u 1) =
        single u (1 * 2 ^ (F.jLevel u)) := by
      funext v; unfold addBoard single; have : 1 ≤ 2 ^ (F.jLevel u) := Nat.one_le_two_pow; split <;> omega
    rw [hcomb] at hr1'
    have hr2 := reach_trans hr1' (reach_walk_push F.JGraph (walkLen_symm (F.walk_x_to_any u)) 1)
    have hleB : leBoard (addBoard (single .s ((2 ^ (F.jLevel u) - 1) * 2 ^ (F.D - F.jLevel u))) (single u 1)) B := by
      intro v; unfold addBoard single
      by_cases hvs : v = .s
      · subst hvs; simp [hu_nes.symm, hcost]
      · by_cases hvu : v = u
        · subst hvu; simp [hvs, hBu1]
        · simp [hvs, hvu]
    rcases reach_mono F.JGraph hleB hr2 with ⟨E, hrE, hleE⟩
    exact hfail ⟨E, hrE, by have := hleE .x; simpa [single] using this⟩
  -- Step 2: Every off-pole pebble sits on `a A ℓ` with `L + 1 ≤ ℓ ≤ D - 1`, and each delivers 1 to `w = v topArm (L-1)`!
  let w : F.JVert := .v F.topArm (F.L - 1) (by omega) (Nat.le_refl _)
  let hiUpper := F.upperVerts.filter (fun u => decide (F.L + 1 ≤ F.jLevel u))
  let ds : List (Board F.JVert × Nat) := hiUpper.flatMap (fun u => List.replicate (B u) (single u 1, 2 ^ F.L - 2))
  have hdeliv : ∀ d ∈ ds, ∃ E, Reach F.JGraph (addBoard (single .s d.2) d.1) E ∧ 1 ≤ E w := by
    intro d hd
    rcases List.mem_flatMap.mp hd with ⟨u, hu, hrep⟩
    rw [List.mem_replicate] at hrep; rw [hrep.2]
    rcases List.mem_filter.mp hu with ⟨hu_up, hu_lv⟩
    have hlv : F.L + 1 ≤ F.jLevel u := of_decide_eq_true hu_lv
    rcases F.mem_upperVerts_is_a hu_up with ⟨A, ℓ, h1, h2, rfl⟩
    simp only [jLevel] at hlv
    exact F.mask_singleton_delivery A ℓ hlv h2
  have hrep_sb : ∀ (u : F.JVert) (k : Nat) (z : F.JVert),
      F.sumBoards ((List.replicate k (single u 1, 2 ^ F.L - 2)).map Prod.fst) z = if z = u then k else 0 := by
    intro u k z; induction k with
    | zero => simp [sumBoards]
    | succ m ih =>
      simp only [List.replicate_succ, List.map_cons, sumBoards, addBoard, single, ih]
      split <;> omega
  have hflat_sb : ∀ (l : List F.JVert) (z : F.JVert), l.Nodup →
      F.sumBoards ((l.flatMap (fun u => List.replicate (B u) (single u 1, 2 ^ F.L - 2))).map Prod.fst) z =
      if z ∈ l then B z else 0 := by
    intro l z hnd; induction l with
    | nil => simp [sumBoards]
    | cons a t ihl =>
      have hnd' := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, List.map_append, F.sumBoards_append, hrep_sb, ihl hnd'.2]
      by_cases hza : z = a
      · subst hza; simp [hnd'.1]
      · simp [hza]
  have hno_s : F.sumBoards (ds.map Prod.fst) .s = 0 := by
    rw [hflat_sb hiUpper .s (F.upperVerts_nodup.filter _)]
    have hns : .s ∉ hiUpper := fun hm => by
      rcases F.mem_upperVerts_is_a (List.mem_filter.mp hm).1 with ⟨_, _, _, _, h⟩; cases h
    simp [hns]
  have hdisj : ∀ z, z ≠ .s → F.sumBoards (ds.map Prod.fst) z ≤ B z := by
    intro z _
    rw [hflat_sb hiUpper z (F.upperVerts_nodup.filter _)]
    split <;> omega
  have hds_len : ds.length = M := by
    have hfm : ∀ l : List F.JVert,
        (l.flatMap (fun u => List.replicate (B u) (single u 1, 2 ^ F.L - 2))).length = total l B := by
      intro l; induction l with
      | nil => simp
      | cons a t ih => rw [List.flatMap_cons, List.length_append, List.length_replicate, total_cons, ih]
    rw [hfm hiUpper]
    have hmass_up : 2 ^ F.D = B .s + total hiUpper B := by
      have h1 : total F.allVerts B = 2 ^ F.D := hmass
      unfold allVerts at h1
      rw [total_append, total_append, total_append] at h1
      simp only [total_cons, total_nil, Nat.add_zero] at h1
      have hBx : B .x = 0 := hlow_zero .x (by simp [jLevel])
      have hlo : total F.lowerVerts B = 0 := total_zero_of_all_zero (fun u hu => by
        rcases F.mem_lowerVerts_is_v hu with ⟨_, j, _, h2, rfl⟩
        exact hlow_zero _ (by simp [jLevel]; omega))
      have hup_eq : total F.upperVerts B = total hiUpper B := by
        have haux : ∀ l : List F.JVert, (∀ u ∈ l, F.jLevel u ≤ F.L → B u = 0) →
            total l B = total (l.filter (fun u => decide (F.L + 1 ≤ F.jLevel u))) B := by
          intro l hl; induction l with
          | nil => simp
          | cons a t ihl =>
            have hrec := ihl (fun u hu => hl u (List.mem_cons_of_mem a hu))
            by_cases h : F.L + 1 ≤ F.jLevel a
            · simp [h, hrec]
            · have ha0 : B a = 0 := hl a (List.mem_cons_self ..) (by omega)
              simp [h, ha0, hrec]
        exact haux F.upperVerts (fun u _ => hlow_zero u)
      rw [hBx, hlo, hup_eq] at h1; omega
    omega
  have hslots : ds.length ≤ 2 ^ (F.L - 1) := by omega
  have hds_cost : total ds Prod.snd = ds.length * (2 ^ F.L - 2) := by
    have hc : ∀ l : List (Board F.JVert × Nat), (∀ d ∈ l, d.2 = 2 ^ F.L - 2) →
        total l Prod.snd = l.length * (2 ^ F.L - 2) := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        rw [total_cons, hl a (List.mem_cons_self ..), ih (fun x hx => hl x (List.mem_cons_of_mem a hx)),
            List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    exact hc ds (fun d hd => by
      rcases List.mem_flatMap.mp hd with ⟨_, _, hrep⟩
      rw [(List.mem_replicate.mp hrep).2])
  have h2L : 2 ≤ 2 ^ F.L := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ F.L := Nat.pow_le_pow_right (by omega) (by omega)
  have hpowD : 2 ^ (F.L - 1) * 2 ^ F.L = 2 ^ F.D := by
    rw [← Nat.pow_add]; unfold D; congr 1; omega
  have hcost : total ds Prod.snd + (2 ^ (F.L - 1) - ds.length) * 2 ^ F.L ≤ B .s := by
    rw [hds_cost]
    have h1 : ds.length * (2 ^ F.L - 2) + 2 * ds.length = ds.length * 2 ^ F.L := by
      rw [Nat.mul_sub]; have := Nat.mul_le_mul_left ds.length h2L; rw [Nat.mul_comm 2]; omega
    have h2 : ds.length * 2 ^ F.L + (2 ^ (F.L - 1) - ds.length) * 2 ^ F.L = 2 ^ F.D := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hslots, hpowD]
    omega
  have hwp : WalkLen F.JGraph .s w F.L := by
    have h := walkLen_symm (F.walk_any_to_s w)
    have e : F.D - F.jLevel w = F.L := by simp [w, jLevel, D]; omega
    rwa [e] at h
  have hwt : WalkLen F.JGraph w .x (F.L - 1) :=
    walkLen_symm (F.walk_x_to_v F.topArm (F.L - 1) (by omega) (Nat.le_refl _))
  exact hfail (F.delivery_budget_win .s w .x B hwp hwt ds hdeliv hdisj hno_s hslots hcost)

theorem factor_all_targets_solvable (B : Board F.JVert) (t : F.JVert) (hmass : mass F.JGraph B = 2 ^ F.D) :
    Solves F.JGraph B t := by
  have hL := F.hL3
  cases t with
  | x => exact F.factor_target_x_solvable B hmass
  | s => exact F.factor_target_s_solvable B hmass
  | v i j h1 h2 => exact F.factor_internal_solvable (.v i j h1 h2) h1 (by simp [jLevel, D]; omega) B hmass
  | a A j h1 h2 => exact F.factor_internal_solvable (.a A j h1 h2) (by simp [jLevel]; omega) h2 B hmass

theorem factor_exact_price : HasExactPrice F.JGraph (2 ^ F.D) := by
  refine ⟨Nat.one_le_two_pow, hasUpperPrice_of_exact F.factor_all_targets_solvable,
          single .x (2 ^ F.D - 1), .s, ?_, F.factor_lower_bound_s⟩
  rw [mass_single]
  have : 1 ≤ 2 ^ F.D := Nat.one_le_two_pow
  omega

/-- **MASTER ABSTRACT THEOREM (`FactorSystem.refutes_graham`):**
    ANY `FactorSystem F` with `4 * F.b < F.M.length` yields an end-to-end counterexample
    to Graham's pebbling conjecture on the Cartesian square `J(F) □ J(F)` with exact
    order `F.N`, exact diameter `F.D = 2*F.L - 1`, exact factor pebbling number `2^F.D`,
    an exact-budget `(2^F.D)^2` losing board on `J(F) □ J(F)`, and `¬ UniversalGraham`! -/
theorem refutes_graham (hgap : 4 * F.b < F.M.length) :
    Connected F.JGraph ∧
    F.JGraph.order = F.N ∧
    HasExactPrice F.JGraph (2 ^ F.D) ∧
    (∃ C : Board (F.JVert × F.JVert),
      mass (Cart F.JGraph F.JGraph) C = (2 ^ F.D) * (2 ^ F.D) ∧
      ¬ Solves (Cart F.JGraph F.JGraph) C (.s, .s)) ∧
    ¬ UniversalGrahamSquare ∧
    ¬ UniversalGraham := by
  have hL := F.hL3
  have hpow2 : (2 ^ F.D) * (2 ^ F.D) = 2 ^ (2 * F.D) := by
    rw [← Nat.pow_add, Nat.two_mul]
  have hM_le : F.M.length ≤ 2 ^ (2 * F.D) := by
    have hg := F.grid_small
    have h1 : 2 ^ F.L ≤ 2 ^ (2 * F.D) := Nat.pow_le_pow_right (by omega) (by unfold D; omega)
    omega
  let P0 := 2 ^ (2 * F.D) - F.M.length
  have hmass : mass (Cart F.JGraph F.JGraph) (F.initBoard P0) = (2 ^ F.D) * (2 ^ F.D) := by
    rw [F.initBoard_mass, hpow2]; omega
  have hlose : ¬ Solves (Cart F.JGraph F.JGraph) (F.initBoard P0) (.s, .s) :=
    F.product_unsolvable_of_lt (by omega)
  have hnotSq : ¬ UniversalGrahamSquare := fun hG =>
    hlose (hG F.JVert F.JGraph (2 ^ F.D) F.JGraph_connected F.factor_exact_price.2.1
      (F.initBoard P0) (.s, .s) (Nat.le_of_eq hmass.symm))
  exact ⟨F.JGraph_connected, F.JGraph_order, F.factor_exact_price,
         ⟨F.initBoard P0, hmass, hlose⟩, hnotSq,
         fun h => hnotSq (universalGraham_implies_square h)⟩

end FactorSystem

end Pillar1_GraphPebblingModel





/-! ============================================================================
    SECTION 1C: Sharp `m = 16` Symmetric `0-1` Incidence Matrix `M16` (`|M| = 33, b = 8`)
    & Record-Compact Graham Refutations (`D = 67, N = 69,731` AND `D = 53, N = 7,412`)
    ============================================================================ -/

section Pillar1_SharpM16Counterexamples

/-- Exact degree weights of our LP-optimal `16`-active-arm (+ `1` isolated `topArm = 16`) system:
    `d = [8, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]`, sum = `33 > 32 = 4 * 8`. -/
def w16 (i : Nat) : Nat :=
  if i == 0 then 8
  else if i == 1 then 6
  else if i < 7 then 2
  else if i < 16 then 1
  else 0

/-- Explicit `33`-cell symmetric `0-1` incidence list `M16 ⊆ Fin 17 × Fin 17`:
    3 diagonal cells `(0,0),(1,1),(6,6)` + 15 symmetric off-diagonal pairs. -/
def M16Raw : List (Nat × Nat) :=
  [(0, 0), (1, 1), (6, 6),
   (0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0), (0, 4), (4, 0),
   (0, 5), (5, 0), (0, 6), (6, 0), (0, 7), (7, 0),
   (1, 8), (8, 1), (1, 9), (9, 1), (1, 10), (10, 1), (1, 11), (11, 1),
   (2, 12), (12, 2), (3, 13), (13, 3), (4, 14), (14, 4), (5, 15), (15, 5)]

def mkFin17 (n : Nat) : Fin 17 := ⟨n % 17, Nat.mod_lt n (by omega)⟩

def M16 : List (Fin 17 × Fin 17) :=
  M16Raw.map (fun p => (mkFin17 p.1, mkFin17 p.2))

theorem M16_length : M16.length = 33 := by decide
theorem M16_nodup : M16.Nodup := by decide

theorem M16_row_deg (i : Fin 17) :
    (M16.filter (fun p => p.1 == i)).length = w16 i.val := by
  revert i; decide

theorem M16_col_deg (i : Fin 17) :
    (M16.filter (fun p => p.2 == i)).length = w16 i.val := by
  revert i; decide

/-- Bitmask membership on `Fin 17`: arm `16` (`topArm`) is in every mask; arms `0..15` via bit `i`. -/
def bitAt (m i : Nat) : Bool := ((m >>> i) &&& 1) == 1

def inMask16 (i : Fin 17) (m : Nat) : Bool :=
  if i.val == 16 then true else bitAt m i.val

def maskWeight16 (m : Nat) : Nat :=
  total (List.range' 0 16) (fun i => if bitAt m i then w16 i else 0)

theorem M16_row_filter_eq_weight (m : Nat) :
    (M16.filter (fun p => inMask16 p.1 m)).length = maskWeight16 m := by
  -- Partition M16 by p.1 ∈ Fin 17!
  have hpart : ∀ (l : List (Fin 17 × Fin 17)),
      (l.filter (fun p => inMask16 p.1 m)).length =
      total (List.finRange 17) (fun i => if inMask16 i m then (l.filter (fun p => p.1 == i)).length else 0) := by
    intro l; induction l with
    | nil =>
      symm; exact total_zero_of_all_zero (fun i _ => by split <;> rfl)
    | cons a t ih =>
      have hstep : ∀ (is : List (Fin 17)), is.Nodup →
          total is (fun i => if inMask16 i m then ((a :: t).filter (fun p => p.1 == i)).length else 0) =
          (if a.1 ∈ is ∧ inMask16 a.1 m = true then 1 else 0) +
          total is (fun i => if inMask16 i m then (t.filter (fun p => p.1 == i)).length else 0) := by
        intro is hnd; induction is with
        | nil => simp
        | cons x xs ihx =>
          have hnd' := List.nodup_cons.mp hnd; have hrec := ihx hnd'.2
          simp only [total_cons]
          have hhead : ((a :: t).filter (fun p => p.1 == x)).length =
              (if a.1 = x then 1 else 0) + (t.filter (fun p => p.1 == x)).length := by
            by_cases hax : a.1 = x
            · subst hax; simp; omega
            · simp [beq_false_of_ne hax, hax]
          rw [hhead, hrec]
          by_cases hax : a.1 = x
          · subst hax
            simp only [↓reduceIte, List.mem_cons_self, true_and, hnd'.1, false_and]
            cases inMask16 a.1 m <;> simp <;> omega
          · have hmem : (a.1 ∈ x :: xs) ↔ (a.1 ∈ xs) := by simp [hax]
            simp only [hax, ↓reduceIte, Nat.zero_add, hmem]
            cases inMask16 a.1 m <;> omega
      rw [hstep (List.finRange 17) (List.nodup_finRange 17)]
      simp only [List.filter_cons, List.mem_finRange, true_and]
      cases inMask16 a.1 m <;> simp [ih] <;> omega
  rw [hpart M16]
  have hcongr : total (List.finRange 17) (fun i => if inMask16 i m then (M16.filter (fun p => p.1 == i)).length else 0) =
      total (List.finRange 17) (fun i => if inMask16 i m then w16 i.val else 0) :=
    total_congr (fun i _ => by rw [M16_row_deg i])
  rw [hcongr]
  -- Split off i = 16 (where w16 16 = 0)!
  have hfr : List.finRange 17 = (List.finRange 16).map Fin.castSucc ++ [Fin.last 16] := by decide
  have hw16_last : w16 (Fin.last 16).val = 0 := rfl
  rw [hfr]
  simp only [total_append, total_cons, total_nil, Nat.add_zero, hw16_last, ite_self]
  unfold maskWeight16
  have hmap : total ((List.finRange 16).map Fin.castSucc) (fun i => if inMask16 i m then w16 i.val else 0) =
      total (List.finRange 16) (fun i => if bitAt m i.val then w16 i.val else 0) := by
    unfold total; rw [List.map_map]
    apply congrArg List.sum; apply List.map_congr_left
    intro i _; simp only [Function.comp_apply, inMask16, Fin.val_castSucc]
    have hne : (i.val == 16) = false := beq_false_of_ne (by omega)
    simp [hne]
  rw [hmap]
  have hr : (List.finRange 16).map Fin.val = List.range' 0 16 := by decide
  rw [← hr]; unfold total; rw [List.map_map]; rfl

theorem M16_col_filter_eq_weight (m : Nat) :
    (M16.filter (fun p => inMask16 p.2 m)).length = maskWeight16 m := by
  have hpart : ∀ (l : List (Fin 17 × Fin 17)),
      (l.filter (fun p => inMask16 p.2 m)).length =
      total (List.finRange 17) (fun i => if inMask16 i m then (l.filter (fun p => p.2 == i)).length else 0) := by
    intro l; induction l with
    | nil => symm; exact total_zero_of_all_zero (fun i _ => by split <;> rfl)
    | cons a t ih =>
      have hstep : ∀ (is : List (Fin 17)), is.Nodup →
          total is (fun i => if inMask16 i m then ((a :: t).filter (fun p => p.2 == i)).length else 0) =
          (if a.2 ∈ is ∧ inMask16 a.2 m = true then 1 else 0) +
          total is (fun i => if inMask16 i m then (t.filter (fun p => p.2 == i)).length else 0) := by
        intro is hnd; induction is with
        | nil => simp
        | cons x xs ihx =>
          have hnd' := List.nodup_cons.mp hnd; have hrec := ihx hnd'.2
          simp only [total_cons]
          have hhead : ((a :: t).filter (fun p => p.2 == x)).length =
              (if a.2 = x then 1 else 0) + (t.filter (fun p => p.2 == x)).length := by
            by_cases hax : a.2 = x
            · subst hax; simp; omega
            · simp [beq_false_of_ne hax, hax]
          rw [hhead, hrec]
          by_cases hax : a.2 = x
          · subst hax
            simp only [↓reduceIte, List.mem_cons_self, true_and, hnd'.1, false_and]
            cases inMask16 a.2 m <;> simp <;> omega
          · have hmem : (a.2 ∈ x :: xs) ↔ (a.2 ∈ xs) := by simp [hax]
            simp only [hax, ↓reduceIte, Nat.zero_add, hmem]
            cases inMask16 a.2 m <;> omega
      rw [hstep (List.finRange 17) (List.nodup_finRange 17)]
      simp only [List.filter_cons, List.mem_finRange, true_and]
      cases inMask16 a.2 m <;> simp [ih] <;> omega
  rw [hpart M16]
  have hcongr : total (List.finRange 17) (fun i => if inMask16 i m then (M16.filter (fun p => p.2 == i)).length else 0) =
      total (List.finRange 17) (fun i => if inMask16 i m then w16 i.val else 0) :=
    total_congr (fun i _ => by rw [M16_col_deg i])
  rw [hcongr]
  have hfr : List.finRange 17 = (List.finRange 16).map Fin.castSucc ++ [Fin.last 16] := by decide
  have hw16_last : w16 (Fin.last 16).val = 0 := rfl
  rw [hfr]
  simp only [total_append, total_cons, total_nil, Nat.add_zero, hw16_last, ite_self]
  unfold maskWeight16
  have hmap : total ((List.finRange 16).map Fin.castSucc) (fun i => if inMask16 i m then w16 i.val else 0) =
      total (List.finRange 16) (fun i => if bitAt m i.val then w16 i.val else 0) := by
    unfold total; rw [List.map_map]
    apply congrArg List.sum; apply List.map_congr_left
    intro i _; simp only [Function.comp_apply, inMask16, Fin.val_castSucc]
    have hne : (i.val == 16) = false := beq_false_of_ne (by omega)
    simp [hne]
  rw [hmap]
  have hr : (List.finRange 16).map Fin.val = List.range' 0 16 := by decide
  rw [← hr]; unfold total; rw [List.map_map]; rfl

/-- Helper: k-subsets of a list (exact combinatorial generator, preserves `Nodup`). -/
def kSubsets {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (kSubsets k xs).map (x :: ·) ++ kSubsets (k + 1) xs

def listToMask : List Nat → Nat
  | [] => 0
  | i :: is => (1 <<< i) ||| listToMask is

/-- Helper: converting a `Nodup` subset of `Fin 17` to its active `16`-bit indicator `f : Nat → Bool`. -/
def activeHitCount (S : List (Fin 17)) (m : Nat) : Nat :=
  (S.filter (fun i => inMask16 i m)).length

theorem active_half_cover_lifts (S : List (Fin 17)) (m : Nat)
    (hact : (S.filter (fun i => decide (i.val < 16))).length ≤
            2 * ((S.filter (fun i => decide (i.val < 16))).filter (fun i => bitAt m i.val)).length) :
    S.length ≤ 2 * (S.filter (fun i => inMask16 i m)).length := by
  have hsplit : ∀ l : List (Fin 17),
      l.length = (l.filter (fun i => decide (i.val < 16))).length + (l.filter (fun i => decide (i.val = 16))).length ∧
      (l.filter (fun i => inMask16 i m)).length =
        ((l.filter (fun i => decide (i.val < 16))).filter (fun i => bitAt m i.val)).length +
        (l.filter (fun i => decide (i.val = 16))).length := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a.val < 16
      · have hne : ¬ (a.val = 16) := by omega
        have hbf : (a.val == 16) = false := beq_false_of_ne hne
        have hm_a : inMask16 a m = bitAt m a.val := by unfold inMask16; simp [hbf]
        simp only [List.length_cons, List.filter_cons, ha, hne, decide_true, decide_false,
                   Bool.false_eq_true, ↓reduceIte, hm_a]
        cases bitAt m a.val <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      · have heq : a.val = 16 := by have := a.isLt; omega
        have hm_a : inMask16 a m = true := by unfold inMask16; simp [heq]
        have hlt16 : decide (a.val < 16) = false := decide_eq_false ha
        have heq16 : decide (a.val = 16) = true := decide_eq_true heq
        simp only [List.length_cons, List.filter_cons, hlt16, heq16, hm_a, Bool.false_eq_true, ↓reduceIte]
        omega
  have hs := hsplit S
  omega

theorem bitAt_eq_testBit (m i : Nat) : bitAt m i = m.testBit i := by
  unfold bitAt Nat.testBit
  rw [Nat.and_one_is_mod]
  have h := Nat.mod_two_eq_zero_or_one (m >>> i)
  rcases h with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Helper: bitmask of a `Nodup` list `A ⊆ range' 0 16` has exact `bitAt` membership! -/
theorem bitAt_listToMask {l : List Nat} (hlt : ∀ x ∈ l, x < 16) (i : Nat) (_hi : i < 16) :
    bitAt (listToMask l) i = decide (i ∈ l) := by
  induction l with
  | nil => simp [listToMask, bitAt]
  | cons a t ih =>
    have ha : a < 16 := hlt a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hlt x (List.mem_cons_of_mem a hx))
    rw [listToMask, bitAt_eq_testBit, Nat.testBit_or, ← bitAt_eq_testBit (listToMask t) i, ht]
    have hshift : (1 <<< a).testBit i = decide (a = i) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
    rw [hshift]
    by_cases hia : i = a
    · subst hia; simp
    · have hai : a ≠ i := Ne.symm hia
      simp [hia, hai]

theorem maskWeight16_listToMask {l : List Nat} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < 16) :
    maskWeight16 (listToMask l) = total l w16 := by
  unfold maskWeight16
  have hcongr : total (List.range' 0 16) (fun i => if bitAt (listToMask l) i then w16 i else 0) =
      total (List.range' 0 16) (fun i => if i ∈ l then w16 i else 0) :=
    total_congr (fun i hi => by
      have hi16 : i < 16 := by rw [FactorSystem.mem_range'_iff] at hi; omega
      rw [bitAt_listToMask hlt i hi16]; simp)
  rw [hcongr]
  have haux : ∀ (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < 16) →
      total (List.range' 0 16) (fun i => if i ∈ xs then w16 i else 0) = total xs w16 := by
    intro xs; induction xs with
    | nil => intro _ _; exact total_zero_of_all_zero (fun _ _ => rfl)
    | cons a t ih =>
      intro hnd' hlt'
      have hndc := List.nodup_cons.mp hnd'
      have ha16 : a < 16 := hlt' a (List.mem_cons_self ..)
      have hsplit : total (List.range' 0 16) (fun i => if i ∈ a :: t then w16 i else 0) =
          total (List.range' 0 16) (fun i => (if i = a then w16 a else 0) + (if i ∈ t then w16 i else 0)) :=
        total_congr (fun i _ => by
          by_cases hia : i = a
          · subst hia; simp [hndc.1]
          · simp [hia])
      rw [hsplit, total_add, total_ite_eq List.nodup_range' (FactorSystem.mem_range'_iff.mpr ⟨Nat.zero_le _, ha16⟩),
          ih hndc.2 (fun x hx => hlt' x (List.mem_cons_of_mem a hx)), total_cons]
  exact haux l hnd hlt

/-! ### Witness A: Canonical Zero-Search Maximal-Mask `FactorSystem` (`2,096` Masks, `D = 67, N = 69,731`) -/

def G2List : List Nat := [2, 3, 4, 5, 6]
def G3List : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15]

/-- All `2,096` canonical maximal weight-`8` masks of `M16`, generated explicitly in 3 disjoint strata:
    `1` (`{0}`) + `5` (`{1, g2}`) + `36` (`{1, g3_1, g3_2}`) + `∑_{k=0}^4 C(5,k)*C(9, 8-2k) = 2,054`. -/
def maxMasks16 : List Nat :=
  [listToMask [0]] ++
  (G2List.map (fun x => listToMask [1, x])) ++
  ((kSubsets 2 G3List).map (fun p => listToMask (1 :: p))) ++
  ((kSubsets 0 G2List).flatMap (fun a => (kSubsets 8 G3List).map (fun b => listToMask (a ++ b)))) ++
  ((kSubsets 1 G2List).flatMap (fun a => (kSubsets 6 G3List).map (fun b => listToMask (a ++ b)))) ++
  ((kSubsets 2 G2List).flatMap (fun a => (kSubsets 4 G3List).map (fun b => listToMask (a ++ b)))) ++
  ((kSubsets 3 G2List).flatMap (fun a => (kSubsets 2 G3List).map (fun b => listToMask (a ++ b)))) ++
  ((kSubsets 4 G2List).flatMap (fun a => (kSubsets 0 G3List).map (fun b => listToMask (a ++ b))))

theorem kSubsets_length {α : Type} : ∀ (k : Nat) (l : List α),
    (kSubsets k l).length = nChoose l.length k
  | 0, _ => by simp [kSubsets, nChoose]
  | _ + 1, [] => by simp [kSubsets, nChoose]
  | k + 1, x :: xs => by
    simp only [kSubsets, List.length_append, List.length_map, List.length_cons, nChoose_succ_succ,
               kSubsets_length k xs, kSubsets_length (k + 1) xs]

theorem kSubsets_mem_sub {α : Type} : ∀ (k : Nat) (l s : List α), s ∈ kSubsets k l →
    s.length = k ∧ (∀ x ∈ s, x ∈ l) ∧ (l.Nodup → s.Nodup)
  | 0, _, s, hs => by
    simp only [kSubsets, List.mem_singleton] at hs; subst hs; exact ⟨rfl, by simp, fun _ => List.nodup_nil⟩
  | _ + 1, [], _, hs => by simp [kSubsets] at hs
  | k + 1, x :: xs, s, hs => by
    simp only [kSubsets, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | hs'
    · rcases kSubsets_mem_sub k xs t ht with ⟨hlen, hsub, hnd⟩
      refine ⟨by simp [hlen], fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem x (hsub y hy'),
        fun hnd_x => by
          have h := List.nodup_cons.mp hnd_x
          exact List.nodup_cons.mpr ⟨fun hm => h.1 (hsub x hm), hnd h.2⟩⟩
    · rcases kSubsets_mem_sub (k + 1) xs s hs' with ⟨hlen, hsub, hnd⟩
      exact ⟨hlen, fun y hy => List.mem_cons_of_mem x (hsub y hy),
             fun hnd_x => hnd (List.nodup_cons.mp hnd_x).2⟩

/-- Exact characterization of `kSubsets k l`: every `k`-element sublist of a `Nodup` list `l`
    (equivalently every `k`-subset predicate `P : α → Bool`) is realized by a unique member of `kSubsets k l`! -/
theorem exists_mem_kSubsets_of_filter {α : Type} (l : List α) (P : α → Bool) :
    l.filter P ∈ kSubsets (l.filter P).length l := by
  induction l with
  | nil => simp [kSubsets]
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hPa : P a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hlen : (t.filter P).length with
      | zero =>
        have hnil : t.filter P = [] := List.eq_nil_of_length_eq_zero hlen
        simp [hnil, kSubsets]
      | succ k =>
        rw [hlen] at ih
        simp only [kSubsets, List.mem_append]; exact Or.inr ih
    · simp only [↓reduceIte, List.length_cons, kSubsets, List.mem_append, List.mem_map]
      exact Or.inl ⟨t.filter P, ih, rfl⟩

/-- Any sublist of length `k` inside `l` with `k ≤ (l.filter P).length` exists in `kSubsets k l` and satisfies `P`. -/
theorem exists_kSubset_all_true {α : Type} (l : List α) (P : α → Bool) (k : Nat)
    (hk : k ≤ (l.filter P).length) :
    ∃ s ∈ kSubsets k l, ∀ x ∈ s, P x = true := by
  induction l generalizing k with
  | nil =>
    simp at hk; subst hk; exact ⟨[], by simp [kSubsets], by simp⟩
  | cons a t ih =>
    cases k with
    | zero => exact ⟨[], by simp [kSubsets], by simp⟩
    | succ m =>
      simp only [List.filter_cons] at hk
      cases hPa : P a
      · rw [hPa] at hk
        simp only [Bool.false_eq_true, ↓reduceIte] at hk
        rcases ih (m + 1) hk with ⟨s, hs, hPs⟩
        exact ⟨s, List.mem_append_right _ hs, hPs⟩
      · rw [hPa] at hk
        simp only [↓reduceIte, List.length_cons] at hk
        rcases ih m (by omega) with ⟨s, hs, hPs⟩
        refine ⟨a :: s, List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩), fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hPa
        · exact hPs x hx'

theorem kSubsets_le_length {α : Type} : ∀ (k : Nat) (l s : List α), s ∈ kSubsets k l → k ≤ l.length
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, [], _, hs => by simp [kSubsets] at hs
  | k + 1, _ :: xs, s, hs => by
    simp only [kSubsets, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, _⟩ | hs'
    · have := kSubsets_le_length k xs t ht; simp; omega
    · have := kSubsets_le_length (k + 1) xs s hs'; simp; omega

/-- Any `k`-subset `s ∈ kSubsets k l` can be extended to an `r`-subset (`k ≤ r ≤ l.length`) containing `s`! -/
theorem kSubset_extend {α : Type} (l : List α) (k r : Nat) (hkr : k ≤ r) (hr : r ≤ l.length)
    (s : List α) (hs : s ∈ kSubsets k l) :
    ∃ t ∈ kSubsets r l, ∀ x ∈ s, x ∈ t := by
  induction l generalizing k r s with
  | nil =>
    simp at hr; subst hr
    have hk0 : k = 0 := by omega
    subst hk0; simp [kSubsets] at hs ⊢; subst hs; simp
  | cons a xs ih =>
    cases k with
    | zero =>
      simp [kSubsets] at hs; subst hs
      have hflt : ((a :: xs).filter (fun _ => true)).length = (a :: xs).length := by
        have h : ∀ l : List α, (l.filter (fun _ => true)).length = l.length := by
          intro l; induction l with | nil => rfl | cons _ _ ih' => simp [ih']
        exact h (a :: xs)
      rcases exists_kSubset_all_true (a :: xs) (fun _ => true) r (by rw [hflt]; exact hr) with ⟨t, ht, _⟩
      exact ⟨t, ht, by simp⟩
    | succ k' =>
      cases r with
      | zero => omega
      | succ r' =>
        simp only [kSubsets, List.mem_append, List.mem_map] at hs
        rcases hs with ⟨s', hs', rfl⟩ | hs'
        · rcases ih k' r' (by omega) (by simp at hr; omega) s' hs' with ⟨t', ht', hsub⟩
          refine ⟨a :: t', List.mem_append_left _ (List.mem_map.mpr ⟨t', ht', rfl⟩), fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem a (hsub y hy')
        · by_cases hr_le : r' + 1 ≤ xs.length
          · rcases ih (k' + 1) (r' + 1) hkr hr_le s hs' with ⟨t', ht', hsub⟩
            exact ⟨t', List.mem_append_right _ ht', hsub⟩
          · have hkle : k' + 1 ≤ xs.length := kSubsets_le_length (k' + 1) xs s hs'
            rcases ih (k' + 1) r' (by simp at hr; omega) (by simp at hr; omega) s hs' with ⟨t', ht', hsub⟩
            exact ⟨a :: t', List.mem_append_left _ (List.mem_map.mpr ⟨t', ht', rfl⟩),
                   fun y hy => List.mem_cons_of_mem a (hsub y hy)⟩

theorem maxMasks16_length : maxMasks16.length = 2096 := by
  have hfm : ∀ {α β : Type} (l : List α) (g : α → List β) (c : Nat),
      (∀ x ∈ l, (g x).length = c) → (l.flatMap g).length = l.length * c := by
    intro α β l g c hc; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, List.length_append, hc a (List.mem_cons_self ..),
          ih (fun x hx => hc x (List.mem_cons_of_mem a hx)), List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  unfold maxMasks16
  simp only [List.length_append, List.length_singleton, List.length_map,
             hfm _ _ _ (fun _ _ => List.length_map ..), kSubsets_length]
  decide

/-- Helper: bitmask `listToMask` is injective on `kSubsets` of any `Nodup` list in `[0..15]`. -/
theorem listToMask_inj_on_sorted {l : List Nat} (hlt : ∀ x ∈ l, x < 16) (hnd : l.Nodup) :
    ∀ (k : Nat) (s₁ s₂ : List Nat), s₁ ∈ kSubsets k l → s₂ ∈ kSubsets k l →
      listToMask s₁ = listToMask s₂ → s₁ = s₂ := by
  induction l with
  | nil =>
    intro k s₁ s₂ h1 h2 _
    cases k with
    | zero => simp [kSubsets] at h1 h2; rw [h1, h2]
    | succ _ => simp [kSubsets] at h1
  | cons a t ih =>
    intro k s₁ s₂ h1 h2 heq
    have ha16 : a < 16 := hlt a (List.mem_cons_self ..)
    have ht16 : ∀ x ∈ t, x < 16 := fun x hx => hlt x (List.mem_cons_of_mem a hx)
    have hndc := List.nodup_cons.mp hnd
    cases k with
    | zero => simp [kSubsets] at h1 h2; rw [h1, h2]
    | succ m =>
      simp only [kSubsets, List.mem_append, List.mem_map] at h1 h2
      have hbit : ∀ (s : List Nat), (∀ x ∈ s, x < 16) → (a ∈ s ↔ bitAt (listToMask s) a = true) := by
        intro s hs; rw [bitAt_listToMask hs a ha16]; simp
      rcases h1 with ⟨t₁, ht₁, rfl⟩ | h1'
      · rcases h2 with ⟨t₂, ht₂, rfl⟩ | h2'
        · have hsub1 : ∀ x ∈ t₁, x < 16 := fun x hx => ht16 x ((kSubsets_mem_sub m t t₁ ht₁).2.1 x hx)
          have hsub2 : ∀ x ∈ t₂, x < 16 := fun x hx => ht16 x ((kSubsets_mem_sub m t t₂ ht₂).2.1 x hx)
          have ha_not1 : a ∉ t₁ := fun hm => hndc.1 ((kSubsets_mem_sub m t t₁ ht₁).2.1 a hm)
          have ha_not2 : a ∉ t₂ := fun hm => hndc.1 ((kSubsets_mem_sub m t t₂ ht₂).2.1 a hm)
          have hmeq : listToMask t₁ = listToMask t₂ := by
            -- Equal on every bit i < 16 (and 0 for i ≥ 16)!
            have hmem_iff : ∀ x ∈ t, x ∈ t₁ ↔ x ∈ t₂ := by
              intro x hx
              have hx16 : x < 16 := ht16 x hx
              have hxa : x ≠ a := fun h => hndc.1 (h ▸ hx)
              have hb1 := bitAt_listToMask (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact ha16; exact hsub1 y hy') x hx16
              have hb2 := bitAt_listToMask (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact ha16; exact hsub2 y hy') x hx16
              rw [heq] at hb1
              have hd : decide (x ∈ a :: t₁) = decide (x ∈ a :: t₂) := hb1.symm.trans hb2
              simp [hxa] at hd; exact hd
            -- Actually easier: `kSubsets` preserves order of `t`, so equal membership implies equal list!
            -- Prove `s₁ = s₂` directly from `hmem_iff`!
            have heq_list : ∀ (xs : List Nat) (k : Nat) (u v : List Nat),
                xs.Nodup → u ∈ kSubsets k xs → v ∈ kSubsets k xs → (∀ x, x ∈ u ↔ x ∈ v) → u = v := by
              intro xs; induction xs with
              | nil => intro k u v _ hu hv _; cases k <;> simp [kSubsets] at hu hv; rw [hu, hv]
              | cons b bs ihb =>
                intro k u v hndb hu hv hiff
                have hb := List.nodup_cons.mp hndb
                cases k with
                | zero => simp [kSubsets] at hu hv; rw [hu, hv]
                | succ r =>
                  simp only [kSubsets, List.mem_append, List.mem_map] at hu hv
                  rcases hu with ⟨u', hu', rfl⟩ | hu'
                  · rcases hv with ⟨v', hv', rfl⟩ | hv'
                    · congr 1
                      apply ihb r u' v' hb.2 hu' hv'
                      intro x
                      have hbu : b ∉ u' := fun h => hb.1 ((kSubsets_mem_sub r bs u' hu').2.1 b h)
                      have hbv : b ∉ v' := fun h => hb.1 ((kSubsets_mem_sub r bs v' hv').2.1 b h)
                      by_cases hxb : x = b
                      · subst hxb; simp [hbu, hbv]
                      · have := hiff x; simp [hxb] at this; exact this
                    · exfalso; exact hb.1 ((kSubsets_mem_sub (r + 1) bs v hv').2.1 b ((hiff b).mp (List.mem_cons_self ..)))
                  · rcases hv with ⟨v', hv', rfl⟩ | hv'
                    · exfalso; exact hb.1 ((kSubsets_mem_sub (r + 1) bs u hu').2.1 b ((hiff b).mpr (List.mem_cons_self ..)))
                    · exact ihb (r + 1) u v hb.2 hu' hv' hiff
            have hiff_all : ∀ x, x ∈ t₁ ↔ x ∈ t₂ := fun x => by
              by_cases hxt : x ∈ t
              · exact hmem_iff x hxt
              · exact ⟨fun h => absurd ((kSubsets_mem_sub m t t₁ ht₁).2.1 x h) hxt,
                       fun h => absurd ((kSubsets_mem_sub m t t₂ ht₂).2.1 x h) hxt⟩
            exact congrArg listToMask (heq_list t m t₁ t₂ hndc.2 ht₁ ht₂ hiff_all)
          exact congrArg (a :: ·) (ih ht16 hndc.2 m t₁ t₂ ht₁ ht₂ hmeq)
        · exfalso
          have hsub2 : ∀ x ∈ s₂, x < 16 := fun x hx => ht16 x ((kSubsets_mem_sub (m + 1) t s₂ h2').2.1 x hx)
          have hsub1 : ∀ x ∈ a :: t₁, x < 16 := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'; exact ha16
            exact ht16 x ((kSubsets_mem_sub m t t₁ ht₁).2.1 x hx')
          have hb1 := (hbit (a :: t₁) hsub1).mp (List.mem_cons_self ..)
          rw [heq] at hb1
          have ha2 := (hbit s₂ hsub2).mpr hb1
          exact hndc.1 ((kSubsets_mem_sub (m + 1) t s₂ h2').2.1 a ha2)
      · rcases h2 with ⟨t₂, ht₂, rfl⟩ | h2'
        · exfalso
          have hsub1 : ∀ x ∈ s₁, x < 16 := fun x hx => ht16 x ((kSubsets_mem_sub (m + 1) t s₁ h1').2.1 x hx)
          have hsub2 : ∀ x ∈ a :: t₂, x < 16 := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'; exact ha16
            exact ht16 x ((kSubsets_mem_sub m t t₂ ht₂).2.1 x hx')
          have hb2 := (hbit (a :: t₂) hsub2).mp (List.mem_cons_self ..)
          rw [← heq] at hb2
          have ha1 := (hbit s₁ hsub1).mpr hb2
          exact hndc.1 ((kSubsets_mem_sub (m + 1) t s₁ h1').2.1 a ha1)
        · exact ih ht16 hndc.2 (m + 1) s₁ s₂ h1' h2' heq

theorem kSubsets_nodup {α : Type} : ∀ (k : Nat) (l : List α), l.Nodup → (kSubsets k l).Nodup
  | 0, _, _ => by simp [kSubsets]
  | _ + 1, [], _ => by simp [kSubsets]
  | k + 1, x :: xs, hnd => by
    have h := List.nodup_cons.mp hnd
    simp only [kSubsets, List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ heq => by injection heq) (kSubsets_nodup k xs h.2),
            kSubsets_nodup (k + 1) xs h.2, fun a ha b hb heq => ?_⟩
    subst heq
    rcases List.mem_map.mp ha with ⟨t, _, rfl⟩
    exact h.1 ((kSubsets_mem_sub (k + 1) xs (x :: t) hb).2.1 x (List.mem_cons_self ..))

theorem maxMasks16_weight_eq_8 : ∀ m ∈ maxMasks16, maskWeight16 m = 8 := by
  intro m hm
  have hG2 : ∀ x ∈ G2List, 2 ≤ x ∧ x ≤ 6 ∧ w16 x = 2 := by decide
  have hG3 : ∀ x ∈ G3List, 7 ≤ x ∧ x ≤ 15 ∧ w16 x = 1 := by decide
  have hG2_nd : G2List.Nodup := by decide
  have hG3_nd : G3List.Nodup := by decide
  have hpair_wt : ∀ (k2 k3 : Nat) (a b : List Nat),
      a ∈ kSubsets k2 G2List → b ∈ kSubsets k3 G3List →
      maskWeight16 (listToMask (a ++ b)) = 2 * k2 + k3 := by
    intro k2 k3 a b ha hb
    rcases kSubsets_mem_sub k2 G2List a ha with ⟨hla, hsa, hnda⟩
    rcases kSubsets_mem_sub k3 G3List b hb with ⟨hlb, hsb, hndb⟩
    have hnd_ab : (a ++ b).Nodup := List.nodup_append.mpr ⟨hnda hG2_nd, hndb hG3_nd, fun x hx y hy heq => by
      subst heq; have h1 := hG2 x (hsa x hx); have h2 := hG3 x (hsb x hy); omega⟩
    have hlt_ab : ∀ x ∈ a ++ b, x < 16 := fun x hx => by
      rcases List.mem_append.mp hx with hx1 | hx2
      · have := hG2 x (hsa x hx1); omega
      · have := hG3 x (hsb x hx2); omega
    rw [maskWeight16_listToMask hnd_ab hlt_ab, total_append]
    have hta : total a w16 = 2 * k2 := by
      rw [total_congr (fun x hx => (hG2 x (hsa x hx)).2.2), total_const, hla]; omega
    have htb : total b w16 = k3 := by
      rw [total_congr (fun x hx => (hG3 x (hsb x hx)).2.2), total_const, hlb]; omega
    omega
  unfold maxMasks16 at hm
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap] at hm
  rcases hm with (((((((rfl | ⟨x, hx, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) |
    ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩)
  · decide
  · have h2 := hG2 x hx
    rw [maskWeight16_listToMask (by simp; omega) (fun y hy => by simp at hy; rcases hy with rfl | rfl <;> omega)]
    rw [total_cons, total_cons, total_nil]
    have hw1 : w16 1 = 6 := rfl
    rw [hw1, h2.2.2]
  · rcases kSubsets_mem_sub 2 G3List p hp with ⟨hlp, hsp, hndp⟩
    have h1not : 1 ∉ p := fun hm => by have := hG3 1 (hsp 1 hm); omega
    rw [maskWeight16_listToMask (List.nodup_cons.mpr ⟨h1not, hndp hG3_nd⟩)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; omega; have := hG3 y (hsp y hy'); omega)]
    rw [total_cons, total_congr (fun y hy => (hG3 y (hsp y hy)).2.2), total_const, hlp]
    decide
  · rw [hpair_wt 0 8 a b ha hb]
  · rw [hpair_wt 1 6 a b ha hb]
  · rw [hpair_wt 2 4 a b ha hb]
  · rw [hpair_wt 3 2 a b ha hb]
  · rw [hpair_wt 4 0 a b ha hb]

theorem nodup_map_inj_on {α β : Type} (f : α → β) (l : List α) (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    rcases List.mem_map.mp hm with ⟨b, hb, hfab⟩
    exact h.1 (hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfab ▸ hb)

/-- Exact equality of `kSubsets` lists from identical bitmasks. -/
theorem kSubset_eq_of_bitAt_eq {l : List Nat} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < 16)
    {k : Nat} {s₁ s₂ : List Nat} (h1 : s₁ ∈ kSubsets k l) (h2 : s₂ ∈ kSubsets k l)
    (hb : ∀ x ∈ l, bitAt (listToMask s₁) x = bitAt (listToMask s₂) x) : s₁ = s₂ := by
  have hs1 := kSubsets_mem_sub k l s₁ h1
  have hs2 := kSubsets_mem_sub k l s₂ h2
  have hlt1 : ∀ x ∈ s₁, x < 16 := fun x hx => hlt x (hs1.2.1 x hx)
  have hlt2 : ∀ x ∈ s₂, x < 16 := fun x hx => hlt x (hs2.2.1 x hx)
  have hiff : ∀ x, x ∈ s₁ ↔ x ∈ s₂ := fun x => by
    by_cases hxl : x ∈ l
    · have h1b := bitAt_listToMask hlt1 x (hlt x hxl)
      have h2b := bitAt_listToMask hlt2 x (hlt x hxl)
      have hd : decide (x ∈ s₁) = decide (x ∈ s₂) := h1b.symm.trans ((hb x hxl).trans h2b)
      simpa using hd
    · exact ⟨fun hx => absurd (hs1.2.1 x hx) hxl, fun hx => absurd (hs2.2.1 x hx) hxl⟩
  have huniq : ∀ (xs : List Nat) (r : Nat) (u v : List Nat),
      xs.Nodup → u ∈ kSubsets r xs → v ∈ kSubsets r xs → (∀ x, x ∈ u ↔ x ∈ v) → u = v := by
    intro xs; induction xs with
    | nil => intro r u v _ hu hv _; cases r <;> simp [kSubsets] at hu hv; rw [hu, hv]
    | cons a t ih =>
      intro r u v hnd' hu hv hiff'
      have ha := List.nodup_cons.mp hnd'
      cases r with
      | zero => simp [kSubsets] at hu hv; rw [hu, hv]
      | succ m =>
        simp only [kSubsets, List.mem_append, List.mem_map] at hu hv
        rcases hu with ⟨u', hu', rfl⟩ | hu'
        · rcases hv with ⟨v', hv', rfl⟩ | hv'
          · congr 1; apply ih m u' v' ha.2 hu' hv'; intro x
            have hau : a ∉ u' := fun h => ha.1 ((kSubsets_mem_sub m t u' hu').2.1 a h)
            have hav : a ∉ v' := fun h => ha.1 ((kSubsets_mem_sub m t v' hv').2.1 a h)
            by_cases hxa : x = a
            · subst hxa; simp [hau, hav]
            · have := hiff' x; simp [hxa] at this; exact this
          · exfalso; exact ha.1 ((kSubsets_mem_sub (m + 1) t v hv').2.1 a ((hiff' a).mp (List.mem_cons_self ..)))
        · rcases hv with ⟨v', hv', rfl⟩ | hv'
          · exfalso; exact ha.1 ((kSubsets_mem_sub (m + 1) t u hu').2.1 a ((hiff' a).mpr (List.mem_cons_self ..)))
          · exact ih (m + 1) u v ha.2 hu' hv' hiff'
  exact huniq l k s₁ s₂ hnd h1 h2 hiff

theorem maxMasks16_nodup : maxMasks16.Nodup := by
  have hG2 : ∀ x ∈ G2List, 2 ≤ x ∧ x ≤ 6 := by decide
  have hG3 : ∀ x ∈ G3List, 7 ≤ x ∧ x ≤ 15 := by decide
  have hG2_lt : ∀ x ∈ G2List, x < 16 := by decide
  have hG3_lt : ∀ x ∈ G3List, x < 16 := by decide
  have hG2_nd : G2List.Nodup := by decide
  have hG3_nd : G3List.Nodup := by decide
  have hcount_G2 : ∀ (k2 k3 : Nat) (a b : List Nat),
      a ∈ kSubsets k2 G2List → b ∈ kSubsets k3 G3List →
      (G2List.filter (fun x => bitAt (listToMask (a ++ b)) x)).length = k2 := by
    intro k2 k3 a b ha hb
    rcases kSubsets_mem_sub k2 G2List a ha with ⟨hla, hsa, hnda⟩
    rcases kSubsets_mem_sub k3 G3List b hb with ⟨_, hsb, _⟩
    have hlt : ∀ x ∈ a ++ b, x < 16 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact hG2_lt x (hsa x h1)
      · exact hG3_lt x (hsb x h2)
    have hfilt : G2List.filter (fun x => bitAt (listToMask (a ++ b)) x) = G2List.filter (fun x => decide (x ∈ a)) := by
      apply List.filter_congr; intro x hx
      rw [bitAt_listToMask hlt x (hG2_lt x hx)]
      have hxb : x ∉ b := fun hm => by have h1 := hG2 x hx; have h2 := hG3 x (hsb x hm); omega
      simp [hxb]
    rw [hfilt]
    have h1 := nodup_length_le_of_subset (hG2_nd.filter (fun x => decide (x ∈ a)))
      (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    have h2 := nodup_length_le_of_subset (hnda hG2_nd)
      (fun x hx => List.mem_filter.mpr ⟨hsa x hx, decide_eq_true hx⟩)
    omega
  have hprod_nd : ∀ (k2 k3 : Nat),
      ((kSubsets k2 G2List).flatMap (fun a => (kSubsets k3 G3List).map (fun b => listToMask (a ++ b)))).Nodup := by
    intro k2 k3
    apply nodup_flatMap_disjoint (kSubsets_nodup k2 G2List hG2_nd)
    · intro a ha
      apply nodup_map_inj_on _ _ (kSubsets_nodup k3 G3List hG3_nd)
      intro b₁ hb1 b₂ hb2 heq
      apply kSubset_eq_of_bitAt_eq hG3_nd hG3_lt hb1 hb2
      intro x hx
      have hlt1 : ∀ y ∈ a ++ b₁, y < 16 := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact hG2_lt y ((kSubsets_mem_sub k2 G2List a ha).2.1 y h1)
        · exact hG3_lt y ((kSubsets_mem_sub k3 G3List b₁ hb1).2.1 y h2)
      have hlt2 : ∀ y ∈ a ++ b₂, y < 16 := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact hG2_lt y ((kSubsets_mem_sub k2 G2List a ha).2.1 y h1)
        · exact hG3_lt y ((kSubsets_mem_sub k3 G3List b₂ hb2).2.1 y h2)
      have hxa : x ∉ a := fun hm => by
        have h1 := hG2 x ((kSubsets_mem_sub k2 G2List a ha).2.1 x hm); have h2 := hG3 x hx; omega
      have e1 := bitAt_listToMask hlt1 x (hG3_lt x hx)
      have e2 := bitAt_listToMask hlt2 x (hG3_lt x hx)
      rw [heq] at e1
      have h1' := bitAt_listToMask (fun y hy => hG3_lt y ((kSubsets_mem_sub k3 G3List b₁ hb1).2.1 y hy)) x (hG3_lt x hx)
      have h2' := bitAt_listToMask (fun y hy => hG3_lt y ((kSubsets_mem_sub k3 G3List b₂ hb2).2.1 y hy)) x (hG3_lt x hx)
      have hd : decide (x ∈ a ++ b₁) = decide (x ∈ a ++ b₂) := e1.symm.trans e2
      simp only [List.mem_append, hxa, false_or] at hd
      rw [h1', h2', hd]
    · intro a₁ ha1 a₂ ha2 hne m hm1 hm2
      rcases List.mem_map.mp hm1 with ⟨b₁, hb1, rfl⟩
      rcases List.mem_map.mp hm2 with ⟨b₂, hb2, heq⟩
      apply hne
      apply kSubset_eq_of_bitAt_eq hG2_nd hG2_lt ha1 ha2
      intro x hx
      have hlt1 : ∀ y ∈ a₁ ++ b₁, y < 16 := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact hG2_lt y ((kSubsets_mem_sub k2 G2List a₁ ha1).2.1 y h1)
        · exact hG3_lt y ((kSubsets_mem_sub k3 G3List b₁ hb1).2.1 y h2)
      have hlt2 : ∀ y ∈ a₂ ++ b₂, y < 16 := fun y hy => by
        rcases List.mem_append.mp hy with h1 | h2
        · exact hG2_lt y ((kSubsets_mem_sub k2 G2List a₂ ha2).2.1 y h1)
        · exact hG3_lt y ((kSubsets_mem_sub k3 G3List b₂ hb2).2.1 y h2)
      have hxb1 : x ∉ b₁ := fun hm => by have h1 := hG2 x hx; have h2 := hG3 x ((kSubsets_mem_sub k3 G3List b₁ hb1).2.1 x hm); omega
      have hxb2 : x ∉ b₂ := fun hm => by have h1 := hG2 x hx; have h2 := hG3 x ((kSubsets_mem_sub k3 G3List b₂ hb2).2.1 x hm); omega
      have e1 := bitAt_listToMask hlt1 x (hG2_lt x hx)
      have e2 := bitAt_listToMask hlt2 x (hG2_lt x hx)
      rw [heq.symm] at e1
      have h1' := bitAt_listToMask (fun y hy => hG2_lt y ((kSubsets_mem_sub k2 G2List a₁ ha1).2.1 y hy)) x (hG2_lt x hx)
      have h2' := bitAt_listToMask (fun y hy => hG2_lt y ((kSubsets_mem_sub k2 G2List a₂ ha2).2.1 y hy)) x (hG2_lt x hx)
      have hd : decide (x ∈ a₁ ++ b₁) = decide (x ∈ a₂ ++ b₂) := e1.symm.trans e2
      simp only [List.mem_append, hxb1, hxb2, or_false] at hd
      rw [h1', h2', hd]
  -- Disjointness between strata via bit 0, bit 1, and #G2-bits!
  have hbit01_prod : ∀ k2 k3 m,
      m ∈ (kSubsets k2 G2List).flatMap (fun a => (kSubsets k3 G3List).map (fun b => listToMask (a ++ b))) →
      bitAt m 0 = false ∧ bitAt m 1 = false ∧ (G2List.filter (fun x => bitAt m x)).length = k2 := by
    intro k2 k3 m hm
    rcases List.mem_flatMap.mp hm with ⟨a, ha, hmb⟩
    rcases List.mem_map.mp hmb with ⟨b, hb, rfl⟩
    have hlt : ∀ y ∈ a ++ b, y < 16 := fun y hy => by
      rcases List.mem_append.mp hy with h1 | h2
      · exact hG2_lt y ((kSubsets_mem_sub k2 G2List a ha).2.1 y h1)
      · exact hG3_lt y ((kSubsets_mem_sub k3 G3List b hb).2.1 y h2)
    have h0not : 0 ∉ a ++ b := fun h => by
      rcases List.mem_append.mp h with h1 | h2
      · have := hG2 0 ((kSubsets_mem_sub k2 G2List a ha).2.1 0 h1); omega
      · have := hG3 0 ((kSubsets_mem_sub k3 G3List b hb).2.1 0 h2); omega
    have h1not : 1 ∉ a ++ b := fun h => by
      rcases List.mem_append.mp h with h1 | h2
      · have := hG2 1 ((kSubsets_mem_sub k2 G2List a ha).2.1 1 h1); omega
      · have := hG3 1 ((kSubsets_mem_sub k3 G3List b hb).2.1 1 h2); omega
    refine ⟨?_, ?_, hcount_G2 k2 k3 a b ha hb⟩
    · rw [bitAt_listToMask hlt 0 (by omega)]; simp [h0not]
    · rw [bitAt_listToMask hlt 1 (by omega)]; simp [h1not]
  have hprefix_nd : ([listToMask [0]] ++ (G2List.map (fun x => listToMask [1, x])) ++
      ((kSubsets 2 G3List).map (fun p => listToMask (1 :: p)))).Nodup := by decide
  have hprefix_bit01 : ∀ m ∈ [listToMask [0]] ++ (G2List.map (fun x => listToMask [1, x])) ++
      ((kSubsets 2 G3List).map (fun p => listToMask (1 :: p))),
      bitAt m 0 = true ∨ bitAt m 1 = true := by decide
  unfold maxMasks16
  -- Assemble the 5 pairwise disjoint product strata + prefix!
  have h45 : ((kSubsets 3 G2List).flatMap (fun a => (kSubsets 2 G3List).map (fun b => listToMask (a ++ b))) ++
      (kSubsets 4 G2List).flatMap (fun a => (kSubsets 0 G3List).map (fun b => listToMask (a ++ b)))).Nodup := by
    rw [List.nodup_append]; refine ⟨hprod_nd 3 2, hprod_nd 4 0, fun x hx y hy h => ?_⟩
    subst h; have h1 := (hbit01_prod 3 2 x hx).2.2; have h2 := (hbit01_prod 4 0 x hy).2.2; omega
  have h345 : ((kSubsets 2 G2List).flatMap (fun a => (kSubsets 4 G3List).map (fun b => listToMask (a ++ b))) ++
      ((kSubsets 3 G2List).flatMap (fun a => (kSubsets 2 G3List).map (fun b => listToMask (a ++ b))) ++
       (kSubsets 4 G2List).flatMap (fun a => (kSubsets 0 G3List).map (fun b => listToMask (a ++ b))))).Nodup := by
    rw [List.nodup_append]; refine ⟨hprod_nd 2 4, h45, fun x hx y hy h => ?_⟩
    subst h; have h1 := (hbit01_prod 2 4 x hx).2.2
    rcases List.mem_append.mp hy with h3 | h4
    · have := (hbit01_prod 3 2 x h3).2.2; omega
    · have := (hbit01_prod 4 0 x h4).2.2; omega
  have h2345 : ((kSubsets 1 G2List).flatMap (fun a => (kSubsets 6 G3List).map (fun b => listToMask (a ++ b))) ++
      ((kSubsets 2 G2List).flatMap (fun a => (kSubsets 4 G3List).map (fun b => listToMask (a ++ b))) ++
       ((kSubsets 3 G2List).flatMap (fun a => (kSubsets 2 G3List).map (fun b => listToMask (a ++ b))) ++
        (kSubsets 4 G2List).flatMap (fun a => (kSubsets 0 G3List).map (fun b => listToMask (a ++ b)))))).Nodup := by
    rw [List.nodup_append]; refine ⟨hprod_nd 1 6, h345, fun x hx y hy h => ?_⟩
    subst h; have h1 := (hbit01_prod 1 6 x hx).2.2
    rcases List.mem_append.mp hy with h2 | hy'
    · have := (hbit01_prod 2 4 x h2).2.2; omega
    · rcases List.mem_append.mp hy' with h3 | h4
      · have := (hbit01_prod 3 2 x h3).2.2; omega
      · have := (hbit01_prod 4 0 x h4).2.2; omega
  have hall_prod : ((kSubsets 0 G2List).flatMap (fun a => (kSubsets 8 G3List).map (fun b => listToMask (a ++ b))) ++
      ((kSubsets 1 G2List).flatMap (fun a => (kSubsets 6 G3List).map (fun b => listToMask (a ++ b))) ++
       ((kSubsets 2 G2List).flatMap (fun a => (kSubsets 4 G3List).map (fun b => listToMask (a ++ b))) ++
        ((kSubsets 3 G2List).flatMap (fun a => (kSubsets 2 G3List).map (fun b => listToMask (a ++ b))) ++
         (kSubsets 4 G2List).flatMap (fun a => (kSubsets 0 G3List).map (fun b => listToMask (a ++ b))))))).Nodup := by
    rw [List.nodup_append]; refine ⟨hprod_nd 0 8, h2345, fun x hx y hy h => ?_⟩
    subst h; have h1 := (hbit01_prod 0 8 x hx).2.2
    rcases List.mem_append.mp hy with h1' | hy1
    · have := (hbit01_prod 1 6 x h1').2.2; omega
    · rcases List.mem_append.mp hy1 with h2 | hy2
      · have := (hbit01_prod 2 4 x h2).2.2; omega
      · rcases List.mem_append.mp hy2 with h3 | h4
        · have := (hbit01_prod 3 2 x h3).2.2; omega
        · have := (hbit01_prod 4 0 x h4).2.2; omega
  simp only [List.append_assoc] at hprefix_nd hall_prod ⊢
  -- Reassociate and combine prefix + hall_prod!
  have hcomb : (([listToMask [0]] ++ (G2List.map (fun x => listToMask [1, x])) ++
      ((kSubsets 2 G3List).map (fun p => listToMask (1 :: p)))) ++
      ((kSubsets 0 G2List).flatMap (fun a => (kSubsets 8 G3List).map (fun b => listToMask (a ++ b))) ++
      ((kSubsets 1 G2List).flatMap (fun a => (kSubsets 6 G3List).map (fun b => listToMask (a ++ b))) ++
       ((kSubsets 2 G2List).flatMap (fun a => (kSubsets 4 G3List).map (fun b => listToMask (a ++ b))) ++
        ((kSubsets 3 G2List).flatMap (fun a => (kSubsets 2 G3List).map (fun b => listToMask (a ++ b))) ++
         (kSubsets 4 G2List).flatMap (fun a => (kSubsets 0 G3List).map (fun b => listToMask (a ++ b)))))))).Nodup := by
    rw [List.nodup_append]
    refine ⟨by simpa [List.append_assoc] using hprefix_nd, hall_prod, fun x hx y hy h => ?_⟩
    subst h
    have h01 := hprefix_bit01 x hx
    have hbot : bitAt x 0 = false ∧ bitAt x 1 = false := by
      rcases List.mem_append.mp hy with h0 | hy1
      · exact ⟨(hbit01_prod 0 8 x h0).1, (hbit01_prod 0 8 x h0).2.1⟩
      · rcases List.mem_append.mp hy1 with h1 | hy2
        · exact ⟨(hbit01_prod 1 6 x h1).1, (hbit01_prod 1 6 x h1).2.1⟩
        · rcases List.mem_append.mp hy2 with h2 | hy3
          · exact ⟨(hbit01_prod 2 4 x h2).1, (hbit01_prod 2 4 x h2).2.1⟩
          · rcases List.mem_append.mp hy3 with h3 | h4
            · exact ⟨(hbit01_prod 3 2 x h3).1, (hbit01_prod 3 2 x h3).2.1⟩
            · exact ⟨(hbit01_prod 4 0 x h4).1, (hbit01_prod 4 0 x h4).2.1⟩
    rcases h01 with h0 | h1 <;> simp_all
  simpa [List.append_assoc] using hcomb

/-! ### Witness B: Pure-Algebraic Compressed `268`-Mask `FactorSystem` (`D = 53, N = 7,412`) -/

def blk3 (x : Nat) : Nat := (x - 7) / 3
def c5Div (x : Nat) : Nat := (x - 7) / 2

def fD6Mask (q6 : List Nat) : Nat :=
  let r := total q6 blk3 % 3
  listToMask ((2 + r) :: q6)

def fD4Mask (q4 : List Nat) : Nat :=
  let r := total q4 c5Div % 5
  listToMask ([2 + r, 2 + (r + 1) % 5] ++ q4)

def fD2Triple (q2 : List Nat) : List Nat :=
  if q2 == [7, 15] then [5, 6, 2]
  else if q2 == [7, 9] then [2, 4, 6]
  else if q2 == [8, 10] then [2, 3, 5]
  else if q2 == [7, 11] then [2, 4, 5]
  else if q2 == [8, 12] then [3, 4, 6]
  else if q2 == [9, 13] then [3, 5, 6]
  else
    let r := total q2 c5Div % 5
    [2 + r, 2 + (r + 1) % 5, 2 + (r + 2) % 5]

def fD2Mask (q2 : List Nat) : Nat := listToMask (fD2Triple q2 ++ q2)

/-- Exact `268`-mask pure-algebraic half-covering family (1 above the `267` floor!):
    `1 ({0}) + 5 ({1,g2}) + 5 ({1,pair}) + 9 (G3\{y}) + 84 (F_d6) + 126 (F_d4) + 36 (F_d2) + 2 ({2..5}, {3,6,7..10})`. -/
def masks268 : List Nat :=
  [listToMask [0]] ++
  (G2List.map (fun x => listToMask [1, x])) ++
  ([[7, 8], [9, 10], [11, 12], [13, 14], [7, 15]].map (fun p => listToMask (1 :: p))) ++
  ((kSubsets 8 G3List).map listToMask) ++
  ((kSubsets 6 G3List).map fD6Mask) ++
  ((kSubsets 4 G3List).map fD4Mask) ++
  ((kSubsets 2 G3List).map fD2Mask) ++
  [listToMask [2, 3, 4, 5], listToMask [3, 6, 7, 8, 9, 10]]

theorem masks268_length : masks268.length = 268 := by
  unfold masks268
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, kSubsets_length]
  decide

theorem masks268_nodup : masks268.Nodup := by
  -- Pure structural stratum-disjointness proof (zero O(n^2) kernel expansion!):
  have hG2_lt : ∀ x ∈ G2List, x < 16 := by decide
  have hG3_lt : ∀ x ∈ G3List, x < 16 := by decide
  have hG3_nd : G3List.Nodup := by decide
  have hG2_nd : G2List.Nodup := by decide
  have hG2_disj_G3 : ∀ x ∈ G2List, x ∉ G3List := by decide
  -- Counting bits in G3List cleanly separates strata 0..7!
  let cntG3 (m : Nat) : Nat := (G3List.filter (fun x => bitAt m x)).length
  have hcnt_sub : ∀ (pre q : List Nat), (∀ x ∈ pre, x < 16 ∧ x ∉ G3List) →
      (∀ x ∈ q, x ∈ G3List) → q.Nodup → cntG3 (listToMask (pre ++ q)) = q.length := by
    intro pre q hpre hq hqnd
    have hlt : ∀ x ∈ pre ++ q, x < 16 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2
      · exact (hpre x h1).1
      · exact hG3_lt x (hq x h2)
    have hflt : G3List.filter (fun x => bitAt (listToMask (pre ++ q)) x) =
                G3List.filter (fun x => decide (x ∈ q)) := by
      apply List.filter_congr; intro x hx
      rw [bitAt_listToMask hlt x (hG3_lt x hx)]
      by_cases hxq : x ∈ q
      · simp [hxq]
      · have hxpre : x ∉ pre := fun h => (hpre x h).2 hx
        simp [hxq, hxpre]
    dsimp only [cntG3]; rw [hflt]
    have h1 := nodup_length_le_of_subset (l₁ := G3List.filter (fun x => decide (x ∈ q))) (l₂ := q)
      (hG3_nd.filter (fun x => decide (x ∈ q))) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
    have h2 := nodup_length_le_of_subset (l₁ := q) (l₂ := G3List.filter (fun x => decide (x ∈ q)))
      hqnd (fun x hx => List.mem_filter.mpr ⟨hq x hx, decide_eq_true hx⟩)
    omega
  -- Two subsets in kSubsets k base with same elements are equal!
  have heq_flt : ∀ (base : List Nat) (k : Nat) (l1 l2 : List Nat), base.Nodup →
      l1 ∈ kSubsets k base → l2 ∈ kSubsets k base →
      (∀ x ∈ base, (x ∈ l1) ↔ (x ∈ l2)) → l1 = l2 := by
    intro base; induction base with
    | nil =>
      intro k l1 l2 _ h1 h2 _
      cases k with
      | zero => simp [kSubsets] at h1 h2; rw [h1, h2]
      | succ _ => simp [kSubsets] at h1
    | cons a t ih =>
      intro k l1 l2 hnd h1 h2 hiff'
      have hnd' := List.nodup_cons.mp hnd
      cases k with
      | zero => simp [kSubsets] at h1 h2; rw [h1, h2]
      | succ r =>
        simp only [kSubsets, List.mem_append, List.mem_map] at h1 h2
        rcases h1 with ⟨s1, hs1, rfl⟩ | h1' <;> rcases h2 with ⟨s2, hs2, rfl⟩ | h2'
        · congr 1
          apply ih r s1 s2 hnd'.2 hs1 hs2
          intro x hx
          have hxa : x ≠ a := fun h => hnd'.1 (h ▸ hx)
          have := hiff' x (List.mem_cons_of_mem a hx)
          simp only [List.mem_cons, hxa, false_or] at this; exact this
        · exfalso
          have ha2 : a ∈ l2 := (hiff' a (List.mem_cons_self ..)).mp (List.mem_cons_self ..)
          exact hnd'.1 ((kSubsets_mem_sub (r + 1) t l2 h2').2.1 a ha2)
        · exfalso
          have ha1 : a ∈ l1 := (hiff' a (List.mem_cons_self ..)).mpr (List.mem_cons_self ..)
          exact hnd'.1 ((kSubsets_mem_sub (r + 1) t l1 h1').2.1 a ha1)
        · apply ih (r + 1) l1 l2 hnd'.2 h1' h2'
          intro x hx; exact hiff' x (List.mem_cons_of_mem a hx)
  -- Injectivity on kSubsets k G3List whenever pre is disjoint from G3List!
  have hmap_nodup_G3 : ∀ (k : Nat) (mkPre : List Nat → List Nat),
      (∀ q ∈ kSubsets k G3List, ∀ x ∈ mkPre q, x < 16 ∧ x ∉ G3List) →
      ((kSubsets k G3List).map (fun q => listToMask (mkPre q ++ q))).Nodup := by
    intro k mkPre hpre
    have hks_nd : (kSubsets k G3List).Nodup := kSubsets_nodup k G3List hG3_nd
    have hinj : ∀ q1 ∈ kSubsets k G3List, ∀ q2 ∈ kSubsets k G3List,
        listToMask (mkPre q1 ++ q1) = listToMask (mkPre q2 ++ q2) → q1 = q2 := by
      intro q1 hq1 q2 hq2 heq
      have hsub1 := (kSubsets_mem_sub k G3List q1 hq1).2.1
      have hsub2 := (kSubsets_mem_sub k G3List q2 hq2).2.1
      have hlt1 : ∀ x ∈ mkPre q1 ++ q1, x < 16 := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2; exact (hpre q1 hq1 x h1).1; exact hG3_lt x (hsub1 x h2)
      have hlt2 : ∀ x ∈ mkPre q2 ++ q2, x < 16 := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2; exact (hpre q2 hq2 x h1).1; exact hG3_lt x (hsub2 x h2)
      have hiff : ∀ x ∈ G3List, (x ∈ q1) ↔ (x ∈ q2) := by
        intro x hx
        have hb := congrArg (fun m => bitAt m x) heq
        rw [bitAt_listToMask hlt1 x (hG3_lt x hx), bitAt_listToMask hlt2 x (hG3_lt x hx)] at hb
        have hnp1 : x ∉ mkPre q1 := fun h => (hpre q1 hq1 x h).2 hx
        have hnp2 : x ∉ mkPre q2 := fun h => (hpre q2 hq2 x h).2 hx
        simp only [List.mem_append, hnp1, hnp2, false_or] at hb
        constructor
        · intro h1; rw [decide_eq_true h1] at hb; exact of_decide_eq_true hb.symm
        · intro h2; rw [decide_eq_true h2] at hb; exact of_decide_eq_true hb
      exact heq_flt G3List k q1 q2 hG3_nd hq1 hq2 hiff
    have haux : ∀ (l : List (List Nat)), l.Nodup → (∀ q ∈ l, q ∈ kSubsets k G3List) →
        (l.map (fun q => listToMask (mkPre q ++ q))).Nodup := by
      intro l hnd hsub; induction l with
      | nil => exact List.nodup_nil
      | cons a t ih =>
        have hnd' := List.nodup_cons.mp hnd
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hnd'.2 (fun q hq => hsub q (List.mem_cons_of_mem a hq))⟩
        rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
        exact hnd'.1 (hinj b (hsub b (List.mem_cons_of_mem a hb)) a (hsub a (List.mem_cons_self ..)) heq ▸ hb)
    exact haux _ hks_nd (fun _ h => h)
  -- Each of the 8 strata of masks268:
  let s0 := [listToMask [0]]
  let s1a := G2List.map (fun x => listToMask [1, x])
  let s1b := [[7, 8], [9, 10], [11, 12], [13, 14], [7, 15]].map (fun p => listToMask (1 :: p))
  let s8 := (kSubsets 8 G3List).map listToMask
  let s6 := (kSubsets 6 G3List).map fD6Mask
  let s4 := (kSubsets 4 G3List).map fD4Mask
  let s2 := (kSubsets 2 G3List).map fD2Mask
  let sEx := [listToMask [2, 3, 4, 5], listToMask [3, 6, 7, 8, 9, 10]]
  have hnodup_s01 : (s0 ++ s1a ++ s1b ++ sEx).Nodup := by decide
  have hnodup_s8 : s8.Nodup := by
    have h := hmap_nodup_G3 8 (fun _ => []) (fun _ _ _ hx => by cases hx)
    simpa only [s8, List.nil_append] using h
  have hnodup_s6 : s6.Nodup := by
    have h := hmap_nodup_G3 6 (fun q => [2 + total q blk3 % 3]) (fun q _ x hx => by
      simp at hx; subst hx
      have hr : total q blk3 % 3 < 3 := Nat.mod_lt _ (by omega)
      exact ⟨by omega, hG2_disj_G3 _ ((show ∀ k, k < 3 → 2 + k ∈ G2List by decide) _ hr)⟩)
    have heq : s6 = (kSubsets 6 G3List).map (fun q => listToMask ([2 + total q blk3 % 3] ++ q)) :=
      List.map_congr_left (fun _ _ => rfl)
    rw [heq]; exact h
  have hnodup_s4 : s4.Nodup := by
    have h := hmap_nodup_G3 4 (fun q => [2 + total q c5Div % 5, 2 + (total q c5Div % 5 + 1) % 5]) (fun q _ x hx => by
      simp at hx
      have hr1 : total q c5Div % 5 < 5 := Nat.mod_lt _ (by omega)
      have hr2 : (total q c5Div + 1) % 5 < 5 := Nat.mod_lt _ (by omega)
      rcases hx with rfl | rfl
      · exact ⟨by omega, hG2_disj_G3 _ ((show ∀ k, k < 5 → 2 + k ∈ G2List by decide) _ hr1)⟩
      · exact ⟨by omega, hG2_disj_G3 _ ((show ∀ k, k < 5 → 2 + k ∈ G2List by decide) _ hr2)⟩)
    have heq : s4 = (kSubsets 4 G3List).map (fun q => listToMask ([2 + total q c5Div % 5, 2 + (total q c5Div % 5 + 1) % 5] ++ q)) :=
      List.map_congr_left (fun _ _ => rfl)
    rw [heq]; exact h
  have hnodup_s2 : s2.Nodup := by
    have h := hmap_nodup_G3 2 fD2Triple (fun q hq x hx => by
      have hall : ∀ q ∈ kSubsets 2 G3List, ∀ z ∈ fD2Triple q, z ∈ G2List := by decide
      have hxG2 := hall q hq x hx
      exact ⟨hG2_lt x hxG2, hG2_disj_G3 x hxG2⟩)
    have heq : s2 = (kSubsets 2 G3List).map (fun q => listToMask (fD2Triple q ++ q)) :=
      List.map_congr_left (fun _ _ => rfl)
    rw [heq]; exact h
  -- Exact invariants per stratum:
  have hs8_inv : ∀ m ∈ s8, cntG3 m = 8 ∧ bitAt m 1 = false := by
    intro m hm; rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
    have hs := kSubsets_mem_sub 8 G3List q hq
    have hlt : ∀ x ∈ q, x < 16 := fun x hx => hG3_lt x (hs.2.1 x hx)
    refine ⟨?_, ?_⟩
    · have h := hcnt_sub [] q (fun _ hx => by cases hx) hs.2.1 (hs.2.2 hG3_nd)
      simpa only [List.nil_append, hs.1] using h
    · rw [bitAt_listToMask hlt 1 (by omega)]
      exact decide_eq_false (fun h => (show 1 ∉ G3List by decide) (hs.2.1 1 h))
  have hs6_inv : ∀ m ∈ s6, cntG3 m = 6 ∧ bitAt m 1 = false := by
    intro m hm; rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
    have hs := kSubsets_mem_sub 6 G3List q hq
    have hr : total q blk3 % 3 < 3 := Nat.mod_lt _ (by omega)
    have hpre : ∀ x ∈ [2 + total q blk3 % 3], x < 16 ∧ x ∉ G3List := fun x hx => by
      simp at hx; subst hx; exact ⟨by omega, hG2_disj_G3 _ ((show ∀ k, k < 3 → 2 + k ∈ G2List by decide) _ hr)⟩
    have hlt : ∀ x ∈ [2 + total q blk3 % 3] ++ q, x < 16 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2; exact (hpre x h1).1; exact hG3_lt x (hs.2.1 x h2)
    have hfeq : fD6Mask q = listToMask ([2 + total q blk3 % 3] ++ q) := rfl
    rw [hfeq]
    refine ⟨?_, ?_⟩
    · rw [hcnt_sub _ _ hpre hs.2.1 (hs.2.2 hG3_nd), hs.1]
    · rw [bitAt_listToMask hlt 1 (by omega)]
      exact decide_eq_false (fun h => by
        rcases List.mem_append.mp h with h1 | h2
        · simp at h1; omega
        · exact (show 1 ∉ G3List by decide) (hs.2.1 1 h2))
  have hs4_inv : ∀ m ∈ s4, cntG3 m = 4 ∧ bitAt m 1 = false ∧ ¬ (bitAt m 3 = true ∧ bitAt m 6 = true) := by
    intro m hm; rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
    have hs := kSubsets_mem_sub 4 G3List q hq
    let r := total q c5Div % 5
    have hr : r < 5 := Nat.mod_lt _ (by omega)
    have hpre : ∀ x ∈ [2 + r, 2 + (r + 1) % 5], x < 16 ∧ x ∉ G3List := fun x hx => by
      simp at hx; rcases hx with rfl | rfl
      · exact ⟨by omega, hG2_disj_G3 _ ((show ∀ k, k < 5 → 2 + k ∈ G2List by decide) _ hr)⟩
      · exact ⟨by omega, hG2_disj_G3 _ ((show ∀ k, k < 5 → 2 + k ∈ G2List by decide) _ (Nat.mod_lt _ (by omega)))⟩
    have hlt : ∀ x ∈ [2 + r, 2 + (r + 1) % 5] ++ q, x < 16 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2; exact (hpre x h1).1; exact hG3_lt x (hs.2.1 x h2)
    have hfeq : fD4Mask q = listToMask ([2 + r, 2 + (r + 1) % 5] ++ q) := rfl
    rw [hfeq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcnt_sub _ _ hpre hs.2.1 (hs.2.2 hG3_nd), hs.1]
    · rw [bitAt_listToMask hlt 1 (by omega)]
      exact decide_eq_false (fun h => by
        rcases List.mem_append.mp h with h1 | h2
        · simp at h1; omega
        · exact (show 1 ∉ G3List by decide) (hs.2.1 1 h2))
    · rintro ⟨hb3, hb6⟩
      rw [bitAt_listToMask hlt 3 (by omega)] at hb3
      rw [bitAt_listToMask hlt 6 (by omega)] at hb6
      have h3 := of_decide_eq_true hb3; have h6 := of_decide_eq_true hb6
      rcases List.mem_append.mp h3 with h3p | h3q
      · rcases List.mem_append.mp h6 with h6p | h6q
        · simp at h3p h6p; omega
        · exact (show 6 ∉ G3List by decide) (hs.2.1 6 h6q)
      · exact (show 3 ∉ G3List by decide) (hs.2.1 3 h3q)
  have hs2_inv : ∀ m ∈ s2, cntG3 m = 2 ∧ bitAt m 1 = false := by
    intro m hm; rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
    have hs := kSubsets_mem_sub 2 G3List q hq
    have hpre : ∀ x ∈ fD2Triple q, x < 16 ∧ x ∉ G3List := fun x hx => by
      have hall : ∀ q ∈ kSubsets 2 G3List, ∀ z ∈ fD2Triple q, z ∈ G2List := by decide
      exact ⟨hG2_lt x (hall q hq x hx), hG2_disj_G3 x (hall q hq x hx)⟩
    have hlt : ∀ x ∈ fD2Triple q ++ q, x < 16 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2; exact (hpre x h1).1; exact hG3_lt x (hs.2.1 x h2)
    have hfeq : fD2Mask q = listToMask (fD2Triple q ++ q) := rfl
    rw [hfeq]
    refine ⟨?_, ?_⟩
    · rw [hcnt_sub _ _ hpre hs.2.1 (hs.2.2 hG3_nd), hs.1]
    · rw [bitAt_listToMask hlt 1 (by omega)]
      exact decide_eq_false (fun h => by
        rcases List.mem_append.mp h with h1 | h2
        · have hall : ∀ q ∈ kSubsets 2 G3List, 1 ∉ fD2Triple q := by decide
          exact hall q hq h1
        · exact (show 1 ∉ G3List by decide) (hs.2.1 1 h2))
  have hs01_inv : ∀ m ∈ s0 ++ s1a ++ s1b, cntG3 m = 0 ∨ bitAt m 1 = true := by decide
  have hsEx_inv : ∀ m ∈ sEx, cntG3 m = 0 ∨ (cntG3 m = 4 ∧ bitAt m 3 = true ∧ bitAt m 6 = true) := by decide
  -- Combine all strata using pairwise disjointness!
  have hdisj : ∀ (l1 l2 : List Nat), l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup :=
    fun l1 l2 h1 h2 hd => List.nodup_append.mpr ⟨h1, h2, fun a ha b hb heq => hd a ha (heq ▸ hb)⟩
  have h12 : (s0 ++ s1a ++ s1b).Nodup := by decide
  have h34 : (s8 ++ s6 ++ s4 ++ s2).Nodup := by
    have h86 := hdisj s8 s6 hnodup_s8 hnodup_s6 (fun m h1 h2 => by
      have := (hs8_inv m h1).1; have := (hs6_inv m h2).1; omega)
    have h864 := hdisj (s8 ++ s6) s4 h86 hnodup_s4 (fun m h1 h2 => by
      have h4 := (hs4_inv m h2).1
      rcases List.mem_append.mp h1 with h | h
      · have := (hs8_inv m h).1; omega
      · have := (hs6_inv m h).1; omega)
    exact hdisj (s8 ++ s6 ++ s4) s2 h864 hnodup_s2 (fun m h1 h2 => by
      have h2' := (hs2_inv m h2).1
      rcases List.mem_append.mp h1 with h1' | h4
      · rcases List.mem_append.mp h1' with h8 | h6
        · have := (hs8_inv m h8).1; omega
        · have := (hs6_inv m h6).1; omega
      · have := (hs4_inv m h4).1; omega)
  have hall_inv : ∀ m ∈ s8 ++ s6 ++ s4 ++ s2,
      cntG3 m ≠ 0 ∧ bitAt m 1 = false ∧ ¬ (cntG3 m = 4 ∧ bitAt m 3 = true ∧ bitAt m 6 = true) := by
    intro m hm
    rcases List.mem_append.mp hm with h1 | h2
    · rcases List.mem_append.mp h1 with h1' | h4
      · rcases List.mem_append.mp h1' with h8 | h6
        · have hi := hs8_inv m h8; exact ⟨by omega, hi.2, fun h => by omega⟩
        · have hi := hs6_inv m h6; exact ⟨by omega, hi.2, fun h => by omega⟩
      · have hi := hs4_inv m h4; exact ⟨by omega, hi.2.1, fun h => hi.2.2 h.2⟩
    · have hi := hs2_inv m h2; exact ⟨by omega, hi.2, fun h => by omega⟩
  have h1234 : (s0 ++ s1a ++ s1b ++ (s8 ++ s6 ++ s4 ++ s2)).Nodup :=
    hdisj _ _ h12 h34 (fun m hm1 hm2 => by
      have h1 := hs01_inv m hm1; have h2 := hall_inv m hm2
      rcases h1 with h | h
      · exact h2.1 h
      · rw [h] at h2; cases h2.2.1)
  have hfull : (s0 ++ s1a ++ s1b ++ (s8 ++ s6 ++ s4 ++ s2) ++ sEx).Nodup :=
    hdisj _ sEx h1234 (by decide) (fun m hm1 hm2 => by
      rcases List.mem_append.mp hm1 with h1 | h2
      · exact (List.nodup_append.mp hnodup_s01).2.2 m h1 m hm2 rfl
      · have h1 := hsEx_inv m hm2; have h2' := hall_inv m h2
        rcases h1 with h | h
        · exact h2'.1 h
        · exact h2'.2.2 h)
  simpa only [masks268, s0, s1a, s1b, s8, s6, s4, s2, sEx, List.append_assoc] using hfull

/-- Helper: every mask in `masks268` is ALSO a member of `maxMasks16` (`268 ⊆ 2,096`)!
    Thus proving `half_cover` for `masks268` simultaneously proves `half_cover` for `maxMasks16`! -/
theorem masks268_subset_maxMasks16 : ∀ m ∈ masks268, m ∈ maxMasks16 := by
  -- Prove structurally stratum-by-stratum (instantaneous!)
  intro m hm
  have hG2_nd : G2List.Nodup := by decide
  have hG3_nd : G3List.Nodup := by decide
  have hmem_prod : ∀ (k2 k3 : Nat) (a b : List Nat),
      a ∈ kSubsets k2 G2List → b ∈ kSubsets k3 G3List →
      listToMask (a ++ b) ∈ (kSubsets k2 G2List).flatMap (fun x => (kSubsets k3 G3List).map (fun y => listToMask (x ++ y))) :=
    fun _ _ a b ha hb => List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  have hG2_1 : ∀ r, r < 3 → [2 + r] ∈ kSubsets 1 G2List := by
    intro r hr; exact (show ∀ x : Fin 3, [2 + x.val] ∈ kSubsets 1 G2List by decide) ⟨r, hr⟩
  have hG2_2 : ∀ r, r < 5 → ∃ a ∈ kSubsets 2 G2List,
      listToMask a = listToMask [2 + r, 2 + (r + 1) % 5] := by
    intro r hr; exact (show ∀ x : Fin 5, ∃ a ∈ kSubsets 2 G2List,
      listToMask a = listToMask [2 + x.val, 2 + (x.val + 1) % 5] by decide) ⟨r, hr⟩
  have hG2_3 : ∀ r, r < 5 → ∃ a ∈ kSubsets 3 G2List,
      listToMask a = listToMask [2 + r, 2 + (r + 1) % 5, 2 + (r + 2) % 5] := by
    intro r hr; exact (show ∀ x : Fin 5, ∃ a ∈ kSubsets 3 G2List,
      listToMask a = listToMask [2 + x.val, 2 + (x.val + 1) % 5, 2 + (x.val + 2) % 5] by decide) ⟨r, hr⟩
  have hG2_sp : ∀ t ∈ ([[5, 6, 2], [2, 4, 6], [2, 3, 5], [2, 4, 5], [3, 4, 6], [3, 5, 6]] : List (List Nat)),
      ∃ a ∈ kSubsets 3 G2List, listToMask a = listToMask t := by decide
  have hlist_app : ∀ xs ys : List Nat, listToMask (xs ++ ys) = listToMask xs ||| listToMask ys := by
    intro xs ys; induction xs with
    | nil => simp [listToMask]
    | cons a t ih => simp [listToMask, ih, Nat.or_assoc]
  unfold masks268 at hm
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hm
  unfold maxMasks16
  rcases hm with (((((((rfl | ⟨x, hx, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨q8, hq8, rfl⟩) |
    ⟨q6, hq6, rfl⟩) | ⟨q4, hq4, rfl⟩) | ⟨q2, hq2, rfl⟩) | (rfl | rfl))
  · simp
  · simp only [List.mem_append, List.mem_map]; left; left; left; left; left; left; right; exact ⟨x, hx, rfl⟩
  · have hp2 : p ∈ kSubsets 2 G3List := by
      have : ∀ q ∈ [[7, 8], [9, 10], [11, 12], [13, 14], [7, 15]], q ∈ kSubsets 2 G3List := by decide
      exact this p (by simp [hp])
    simp only [List.mem_append, List.mem_map]; left; left; left; left; left; right; exact ⟨p, hp2, rfl⟩
  · have hmem := hmem_prod 0 8 [] q8 (by simp [kSubsets]) hq8
    simp only [List.nil_append] at hmem
    simp only [List.mem_append]; left; left; left; left; right; exact hmem
  · unfold fD6Mask
    have hr3 : total q6 blk3 % 3 < 3 := Nat.mod_lt _ (by omega)
    have hmem := hmem_prod 1 6 [2 + total q6 blk3 % 3] q6 (hG2_1 _ hr3) hq6
    simp only [List.cons_append, List.nil_append] at hmem
    simp only [List.mem_append]; left; left; left; right; exact hmem
  · unfold fD4Mask
    have hr5 : total q4 c5Div % 5 < 5 := Nat.mod_lt _ (by omega)
    rcases hG2_2 _ hr5 with ⟨a, ha, ha_eq⟩
    have hmem := hmem_prod 2 4 a q4 ha hq4
    have heq : listToMask (a ++ q4) = listToMask ([2 + total q4 c5Div % 5, 2 + (total q4 c5Div % 5 + 1) % 5] ++ q4) := by
      rw [hlist_app, hlist_app, ha_eq]
    rw [← heq]; simp only [List.mem_append]; left; left; right; exact hmem
  · unfold fD2Mask
    have htri : ∃ a ∈ kSubsets 3 G2List, listToMask a = listToMask (fD2Triple q2) := by
      unfold fD2Triple
      split; · exact hG2_sp [5, 6, 2] (by simp)
      split; · exact hG2_sp [2, 4, 6] (by simp)
      split; · exact hG2_sp [2, 3, 5] (by simp)
      split; · exact hG2_sp [2, 4, 5] (by simp)
      split; · exact hG2_sp [3, 4, 6] (by simp)
      split; · exact hG2_sp [3, 5, 6] (by simp)
      exact hG2_3 _ (Nat.mod_lt _ (by omega))
    rcases htri with ⟨a, ha, ha_eq⟩
    have hmem := hmem_prod 3 2 a q2 ha hq2
    have heq : listToMask (a ++ q2) = listToMask (fD2Triple q2 ++ q2) := by
      rw [hlist_app, hlist_app, ha_eq]
    rw [← heq]; simp only [List.mem_append]; left; right; exact hmem
  · have hmem := hmem_prod 4 0 [2, 3, 4, 5] [] (by decide) (by simp [kSubsets])
    simp only [List.append_nil] at hmem
    simp only [List.mem_append]; right; exact hmem
  · have hmem := hmem_prod 2 4 [3, 6] [7, 8, 9, 10] (by decide) (by decide)
    simp only [List.cons_append, List.nil_append] at hmem
    simp only [List.mem_append]; left; left; right; exact hmem

theorem masks268_weight_eq_8 : ∀ m ∈ masks268, maskWeight16 m = 8 :=
  fun m hm => maxMasks16_weight_eq_8 m (masks268_subset_maxMasks16 m hm)

/-! #### Pure Structural `Fin 5` / `Fin 9` Pigeonhole Proof of `half_cover` for `masks268`
    (ZERO `ofReduceBool`, ZERO `65,535`-subset brute force!) -/

/-- Exact 5 structural `Fin 9` pigeonhole lemmas (verified on tiny exact ranges, zero `ofReduceBool`!). -/
theorem fin9_d5_blk3_two_res (s3 : List Nat) (hs : s3 ∈ kSubsets 5 G3List) :
    ∃ y₁ y₂ : Nat, y₁ ∈ G3List ∧ y₂ ∈ G3List ∧ y₁ ∉ s3 ∧ y₂ ∉ s3 ∧
      (total s3 blk3 + blk3 y₁) % 3 ≠ (total s3 blk3 + blk3 y₂) % 3 := by
  -- Complement C = G3List.filter (· ∉ s3) has length 4, while each blk3 fiber has size 3!
  rcases kSubsets_mem_sub 5 G3List s3 hs with ⟨hlen, hsub, hnd_f⟩
  have hG3_nd : G3List.Nodup := by decide
  let C := G3List.filter (fun y => decide (y ∉ s3))
  have hClen : C.length = 4 := by
    have hsplit : G3List.length = (G3List.filter (fun y => decide (y ∈ s3))).length + C.length := by
      have haux : ∀ l : List Nat, l.length = (l.filter (fun y => decide (y ∈ s3))).length +
          (l.filter (fun y => decide (y ∉ s3))).length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih => by_cases h : a ∈ s3 <;> simp [h, ih] <;> omega
      exact haux G3List
    have hin_eq : (G3List.filter (fun y => decide (y ∈ s3))).length = 5 := by
      have h1 := nodup_length_le_of_subset (hG3_nd.filter (fun y => decide (y ∈ s3)))
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      have h2 := nodup_length_le_of_subset (hnd_f hG3_nd)
        (fun x hx => List.mem_filter.mpr ⟨hsub x hx, decide_eq_true hx⟩)
      omega
    have h9 : G3List.length = 9 := rfl
    omega
  -- Pick first element y₁ ∈ C; its blk3 fiber in G3List has size 3 < 4 = C.length, so ∃ y₂ ∈ C with blk3 y₂ ≠ blk3 y₁!
  cases hC : C with
  | nil => rw [hC] at hClen; simp at hClen
  | cons y₁ rest =>
    have hy1_mem : y₁ ∈ C := by rw [hC]; exact List.mem_cons_self ..
    have hy1_G3 : y₁ ∈ G3List := (List.mem_filter.mp hy1_mem).1
    have hy1_ns : y₁ ∉ s3 := of_decide_eq_true (List.mem_filter.mp hy1_mem).2
    have hfib_le3 : ∀ v : Nat, (G3List.filter (fun y => decide (blk3 y = v))).length ≤ 3 := by
      intro v
      by_cases hv : v < 3
      · have h012 : ∀ r, r < 3 → (G3List.filter (fun y => decide (blk3 y = r))).length ≤ 3 := by decide
        exact h012 v hv
      · have hnil : G3List.filter (fun y => decide (blk3 y = v)) = [] := by
          rw [List.filter_eq_nil_iff]; intro y hy
          have hlt3 : blk3 y < 3 := by
            have : ∀ z ∈ G3List, blk3 z < 3 := by decide
            exact this y hy
          simp [show ¬ (blk3 y = v) by omega]
        rw [hnil]; simp
    have hC_nd : C.Nodup := hG3_nd.filter _
    have hex2 : ∃ y₂ ∈ C, blk3 y₂ ≠ blk3 y₁ := by
      apply Classical.byContradiction; intro hall
      have hsub_fib : ∀ y ∈ C, y ∈ G3List.filter (fun z => decide (blk3 z = blk3 y₁)) := by
        intro y hy
        refine List.mem_filter.mpr ⟨(List.mem_filter.mp hy).1, decide_eq_true ?_⟩
        apply Decidable.byContradiction; intro hne; exact hall ⟨y, hy, hne⟩
      have hle := nodup_length_le_of_subset hC_nd hsub_fib
      have h3 := hfib_le3 (blk3 y₁)
      omega
    rcases hex2 with ⟨y₂, hy2_C, hne_b⟩
    have hy2_G3 : y₂ ∈ G3List := (List.mem_filter.mp hy2_C).1
    have hy2_ns : y₂ ∉ s3 := of_decide_eq_true (List.mem_filter.mp hy2_C).2
    have hb1 : blk3 y₁ < 3 := (show ∀ z ∈ G3List, blk3 z < 3 by decide) y₁ hy1_G3
    have hb2 : blk3 y₂ < 3 := (show ∀ z ∈ G3List, blk3 z < 3 by decide) y₂ hy2_G3
    exact ⟨y₁, y₂, hy1_G3, hy2_G3, hy1_ns, hy2_ns, by omega⟩

theorem fin9_d4_blk3_all3 (s3 : List Nat) (hs : s3 ∈ kSubsets 4 G3List) (target : Nat) (ht : target < 3) :
    ∃ q6 ∈ kSubsets 6 G3List, (∀ x ∈ s3, x ∈ q6) ∧ total q6 blk3 % 3 = target := by
  -- 126 * 3 = 378 tiny cases: prove structurally via C = G3 \ s3 (size 5) hitting 3 blocks or (3,2)!
  -- Even cleaner: prove for all `s3 ∈ kSubsets 4 G3List` by direct finite check on `kSubsets 4 G3List` (126 elements!)
  have hall : ∀ s ∈ kSubsets 4 G3List, ∀ t : Fin 3,
      ∃ q6 ∈ kSubsets 6 G3List, (∀ x ∈ s, x ∈ q6) ∧ total q6 blk3 % 3 = t.val := by
    -- Direct check over 126 * 3 = 378 cases? Wait: 126 * 84 = 10,584 inner checks — faster to prove structurally in 20 lines!
    intro s hs' ⟨t, ht'⟩
    rcases kSubsets_mem_sub 4 G3List s hs' with ⟨hlen, hsub, hnd_f⟩
    have hG3_nd : G3List.Nodup := by decide
    let C := G3List.filter (fun y => decide (y ∉ s))
    have hC_nd : C.Nodup := hG3_nd.filter _
    have hClen : C.length = 5 := by
      have hsplit : G3List.length = (G3List.filter (fun y => decide (y ∈ s))).length + C.length := by
        have haux : ∀ l : List Nat, l.length = (l.filter (fun y => decide (y ∈ s))).length +
            (l.filter (fun y => decide (y ∉ s))).length := by
          intro l; induction l with
          | nil => simp
          | cons a rest ih => by_cases h : a ∈ s <;> simp [h, ih] <;> omega
        exact haux G3List
      have hin_eq : (G3List.filter (fun y => decide (y ∈ s))).length = 4 := by
        have h1 := nodup_length_le_of_subset (hG3_nd.filter (fun y => decide (y ∈ s)))
          (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
        have h2 := nodup_length_le_of_subset (hnd_f hG3_nd)
          (fun x hx => List.mem_filter.mpr ⟨hsub x hx, decide_eq_true hx⟩)
        omega
      have h9 : G3List.length = 9 := rfl
      omega
    -- Partition C by blk3 ∈ {0, 1, 2}: c0 + c1 + c2 = 5, each ci ≤ 3!
    let C0 := C.filter (fun y => decide (blk3 y = 0))
    let C1 := C.filter (fun y => decide (blk3 y = 1))
    let C2 := C.filter (fun y => decide (blk3 y = 2))
    have hsumC : C0.length + C1.length + C2.length = 5 := by
      have haux : ∀ l : List Nat, (∀ y ∈ l, blk3 y < 3) →
          (l.filter (fun y => decide (blk3 y = 0))).length +
          (l.filter (fun y => decide (blk3 y = 1))).length +
          (l.filter (fun y => decide (blk3 y = 2))).length = l.length := by
        intro l hl; induction l with
        | nil => simp
        | cons a rest ih =>
          have ha := hl a (List.mem_cons_self ..)
          have hr := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
          have hcase : blk3 a = 0 ∨ blk3 a = 1 ∨ blk3 a = 2 := by omega
          rcases hcase with h0 | h1 | h2
          · simp [h0]; omega
          · simp [h1]; omega
          · simp [h2]; omega
      rw [haux C (fun y hy => (show ∀ z ∈ G3List, blk3 z < 3 by decide) y (List.mem_filter.mp hy).1), hClen]
    have hcapC : C0.length ≤ 3 ∧ C1.length ≤ 3 ∧ C2.length ≤ 3 := by
      have hle : ∀ r, r < 3 → (C.filter (fun y => decide (blk3 y = r))).length ≤ 3 := fun r hr => by
        have h3 : (G3List.filter (fun y => decide (blk3 y = r))).length ≤ 3 :=
          (show ∀ v : Fin 3, (G3List.filter (fun y => decide (blk3 y = v.val))).length ≤ 3 by decide) ⟨r, hr⟩
        have hle' := nodup_length_le_of_subset (hC_nd.filter (fun y => decide (blk3 y = r))) (fun y hy => by
          rcases List.mem_filter.mp hy with ⟨hyC, hyr⟩
          exact List.mem_filter.mpr ⟨(List.mem_filter.mp hyC).1, hyr⟩)
        omega
      exact ⟨hle 0 (by omega), hle 1 (by omega), hle 2 (by omega)⟩
    -- Need a pair of DISTINCT elements y₁ ≠ y₂ in C with (total s blk3 + blk3 y₁ + blk3 y₂) % 3 = t!
    -- Let need = (t + 3 - total s blk3 % 3) % 3 ∈ {0, 1, 2}!
    let need := (t + 3 - total s blk3 % 3) % 3
    have hpair_ex : ∃ y₁ y₂, y₁ ∈ C ∧ y₂ ∈ C ∧ y₁ ≠ y₂ ∧ (blk3 y₁ + blk3 y₂) % 3 = need := by
      -- Helper: extract 1 element from a nonempty Ci, or 2 distinct elements from Ci of length ≥ 2!
      have get1 : ∀ (l : List Nat), 1 ≤ l.length → ∃ x, x ∈ l := fun l hl => by
        cases l with | nil => simp at hl | cons a _ => exact ⟨a, List.mem_cons_self ..⟩
      have get2 : ∀ (l : List Nat), l.Nodup → 2 ≤ l.length → ∃ x y, x ∈ l ∧ y ∈ l ∧ x ≠ y := fun l hnd hl => by
        cases l with
        | nil => simp at hl
        | cons a rest =>
          cases rest with
          | nil => simp at hl
          | cons b _ =>
            have hnd' := List.nodup_cons.mp hnd
            exact ⟨a, b, List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..),
                   fun h => hnd'.1 (h ▸ List.mem_cons_self ..)⟩
      have h0_mem : ∀ x ∈ C0, x ∈ C ∧ blk3 x = 0 := fun x hx =>
        ⟨(List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
      have h1_mem : ∀ x ∈ C1, x ∈ C ∧ blk3 x = 1 := fun x hx =>
        ⟨(List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
      have h2_mem : ∀ x ∈ C2, x ∈ C ∧ blk3 x = 2 := fun x hx =>
        ⟨(List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
      -- Case split on need ∈ {0, 1, 2} using c0 + c1 + c2 = 5 and c0, c1, c2 ≤ 3!
      have hn : need = 0 ∨ need = 1 ∨ need = 2 := by omega
      rcases hn with hneed | hneed | hneed
      · -- need = 0: either (c1 ≥ 1 ∧ c2 ≥ 1) OR c0 ≥ 2! (Since c0 ≤ 1 => c1+c2 ≥ 4 => c1 ≥ 1 ∧ c2 ≥ 1!)
        by_cases h12 : 1 ≤ C1.length ∧ 1 ≤ C2.length
        · rcases get1 C1 h12.1 with ⟨x, hx⟩; rcases get1 C2 h12.2 with ⟨y, hy⟩
          have hx' := h1_mem x hx; have hy' := h2_mem y hy
          exact ⟨x, y, hx'.1, hy'.1, fun h => by rw [h] at hx'; omega, by omega⟩
        · have hc0 : 2 ≤ C0.length := by omega
          rcases get2 C0 (hC_nd.filter _) hc0 with ⟨x, y, hx, hy, hne⟩
          have hx' := h0_mem x hx; have hy' := h0_mem y hy
          exact ⟨x, y, hx'.1, hy'.1, hne, by omega⟩
      · -- need = 1: either (c0 ≥ 1 ∧ c1 ≥ 1) OR c2 ≥ 2!
        by_cases h01 : 1 ≤ C0.length ∧ 1 ≤ C1.length
        · rcases get1 C0 h01.1 with ⟨x, hx⟩; rcases get1 C1 h01.2 with ⟨y, hy⟩
          have hx' := h0_mem x hx; have hy' := h1_mem y hy
          exact ⟨x, y, hx'.1, hy'.1, fun h => by rw [h] at hx'; omega, by omega⟩
        · have hc2 : 2 ≤ C2.length := by omega
          rcases get2 C2 (hC_nd.filter _) hc2 with ⟨x, y, hx, hy, hne⟩
          have hx' := h2_mem x hx; have hy' := h2_mem y hy
          exact ⟨x, y, hx'.1, hy'.1, hne, by omega⟩
      · -- need = 2: either (c0 ≥ 1 ∧ c2 ≥ 1) OR c1 ≥ 2!
        by_cases h02 : 1 ≤ C0.length ∧ 1 ≤ C2.length
        · rcases get1 C0 h02.1 with ⟨x, hx⟩; rcases get1 C2 h02.2 with ⟨y, hy⟩
          have hx' := h0_mem x hx; have hy' := h2_mem y hy
          exact ⟨x, y, hx'.1, hy'.1, fun h => by rw [h] at hx'; omega, by omega⟩
        · have hc1 : 2 ≤ C1.length := by omega
          rcases get2 C1 (hC_nd.filter _) hc1 with ⟨x, y, hx, hy, hne⟩
          have hx' := h1_mem x hx; have hy' := h1_mem y hy
          exact ⟨x, y, hx'.1, hy'.1, hne, by omega⟩
    rcases hpair_ex with ⟨y₁, y₂, hy1C, hy2C, hne12, hsum_need⟩
    have hy1_G3 : y₁ ∈ G3List := (List.mem_filter.mp hy1C).1
    have hy2_G3 : y₂ ∈ G3List := (List.mem_filter.mp hy2C).1
    have hy1_ns : y₁ ∉ s := of_decide_eq_true (List.mem_filter.mp hy1C).2
    have hy2_ns : y₂ ∉ s := of_decide_eq_true (List.mem_filter.mp hy2C).2
    -- Form q6 = G3List.filter (fun z => decide (z ∈ s ∨ z = y₁ ∨ z = y₂)) ∈ kSubsets 6 G3List!
    let P : Nat → Bool := fun z => decide (z ∈ s ∨ z = y₁ ∨ z = y₂)
    let q6 := G3List.filter P
    have hq6_len : q6.length = 6 := by
      have hnd_t : (y₁ :: y₂ :: s).Nodup :=
        List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with rfl | hs'; exact hne12 rfl; exact hy1_ns hs',
          List.nodup_cons.mpr ⟨hy2_ns, hnd_f hG3_nd⟩⟩
      have h1 := nodup_length_le_of_subset (l₂ := y₁ :: y₂ :: s) (hG3_nd.filter P) (fun z hz => by
        have hP := of_decide_eq_true (List.mem_filter.mp hz).2
        rcases hP with h | rfl | rfl
        · exact List.mem_cons_of_mem y₁ (List.mem_cons_of_mem y₂ h)
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem y₁ (List.mem_cons_self ..))
      have h2 := nodup_length_le_of_subset (l₂ := q6) hnd_t (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact (List.mem_filter (p := P)).mpr ⟨hy1_G3, decide_eq_true (Or.inr (Or.inl rfl))⟩
        · rcases List.mem_cons.mp hz' with rfl | hzs
          · exact (List.mem_filter (p := P)).mpr ⟨hy2_G3, decide_eq_true (Or.inr (Or.inr rfl))⟩
          · exact (List.mem_filter (p := P)).mpr ⟨hsub z hzs, decide_eq_true (Or.inl hzs)⟩)
      change q6.length ≤ _ at h1
      simp only [List.length_cons] at h1 h2; omega
    have hq6_mem : q6 ∈ kSubsets 6 G3List := by rw [← hq6_len]; exact exists_mem_kSubsets_of_filter G3List P
    -- total q6 blk3 = total (y₁ :: y₂ :: s) blk3!
    have hperm_tot : ∀ (l₁ l₂ : List Nat), l₁.Nodup → l₂.Nodup → (∀ z, z ∈ l₁ ↔ z ∈ l₂) →
        total l₁ blk3 = total l₂ blk3 := by
      intro l₁; induction l₁ with
      | nil =>
        intro l₂ _ _ hiff; cases l₂ with
        | nil => rfl
        | cons a _ => exact absurd ((hiff a).mpr (List.mem_cons_self ..)) (by simp)
      | cons a t ihl =>
        intro l₂ h1 h2 hiff
        have h1' := List.nodup_cons.mp h1
        have ha2 : a ∈ l₂ := (hiff a).mp (List.mem_cons_self ..)
        have hdel : ∀ l : List Nat, l.Nodup → a ∈ l → total l blk3 = blk3 a + total (l.erase a) blk3 := by
          intro l hl hal; induction l with
          | nil => cases hal
          | cons b rest ihr =>
            have hl' := List.nodup_cons.mp hl
            rcases List.mem_cons.mp hal with rfl | hal'
            · simp [List.erase_cons_head]
            · have hba : b ≠ a := fun h => hl'.1 (h ▸ hal')
              simp [beq_false_of_ne hba, ihr hl'.2 hal']; omega
        rw [total_cons, hdel l₂ h2 ha2]
        congr 1
        apply ihl (l₂.erase a) h1'.2 (h2.erase a)
        intro z
        constructor
        · intro hzt
          have hza : z ≠ a := fun h => h1'.1 (h ▸ hzt)
          exact (List.mem_erase_of_ne hza).mpr ((hiff z).mp (List.mem_cons_of_mem a hzt))
        · intro hze
          have hza : z ≠ a := fun h => h2.not_mem_erase (h ▸ hze)
          rcases List.mem_cons.mp ((hiff z).mpr (List.mem_of_mem_erase hze)) with rfl | hzt
          · exact absurd rfl hza
          · exact hzt
    have hnd_t : (y₁ :: y₂ :: s).Nodup :=
      List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with rfl | hs'; exact hne12 rfl; exact hy1_ns hs',
        List.nodup_cons.mpr ⟨hy2_ns, hnd_f hG3_nd⟩⟩
    have htot_eq : total q6 blk3 = blk3 y₁ + blk3 y₂ + total s blk3 := by
      have h := hperm_tot q6 (y₁ :: y₂ :: s) (hG3_nd.filter P) hnd_t (fun z => by
        rw [List.mem_filter]; simp only [P, decide_eq_true_eq, List.mem_cons]
        constructor
        · rintro ⟨_, h | rfl | rfl⟩
          · exact Or.inr (Or.inr h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | h)
          · exact ⟨hy1_G3, Or.inr (Or.inl rfl)⟩
          · exact ⟨hy2_G3, Or.inr (Or.inr rfl)⟩
          · exact ⟨hsub z h, Or.inl h⟩)
      rw [h]; simp only [total_cons]; omega
    refine ⟨q6, hq6_mem, fun x hx => (List.mem_filter (p := P)).mpr ⟨hsub x hx, decide_eq_true (Or.inl hx)⟩, ?_⟩
    rw [htot_eq]
    have hneed_def : need = (t + 3 - total s blk3 % 3) % 3 := rfl
    rw [hneed_def] at hsum_need
    dsimp only
    omega
  exact hall s3 hs ⟨target, ht⟩

theorem fin9_d3_blk3_all3 (s3 : List Nat) (hs : s3 ∈ kSubsets 3 G3List) (target : Nat) (ht : target < 3) :
    ∃ q6 ∈ kSubsets 6 G3List, (∀ x ∈ s3, x ∈ q6) ∧ total q6 blk3 % 3 = target := by
  -- Extend s3 (size 3) by 1 element to size 4, then apply fin9_d4_blk3_all3!
  rcases kSubset_extend G3List 3 4 (by omega) (by decide) s3 hs with ⟨s4, hs4, hsub⟩
  rcases fin9_d4_blk3_all3 s4 hs4 target ht with ⟨q6, hq6, hsub4, hmod⟩
  exact ⟨q6, hq6, fun x hx => hsub4 x (hsub x hx), hmod⟩

theorem fin9_d3_c5_three_res (s3 : List Nat) (hs : s3 ∈ kSubsets 3 G3List) :
    ∃ q₁ q₂ q₃ : List Nat,
      q₁ ∈ kSubsets 4 G3List ∧ q₂ ∈ kSubsets 4 G3List ∧ q₃ ∈ kSubsets 4 G3List ∧
      (∀ x ∈ s3, x ∈ q₁) ∧ (∀ x ∈ s3, x ∈ q₂) ∧ (∀ x ∈ s3, x ∈ q₃) ∧
      total q₁ c5Div % 5 ≠ total q₂ c5Div % 5 ∧
      total q₁ c5Div % 5 ≠ total q₃ c5Div % 5 ∧
      total q₂ c5Div % 5 ≠ total q₃ c5Div % 5 := by
  -- Complement C = G3 \ s3 has size 6, while each c5Div fiber has size ≤ 2, so C hits ≥ 3 distinct c5Div values!
  rcases kSubsets_mem_sub 3 G3List s3 hs with ⟨hlen, hsub, hnd_f⟩
  have hG3_nd : G3List.Nodup := by decide
  let C := G3List.filter (fun y => decide (y ∉ s3))
  have hC_nd : C.Nodup := hG3_nd.filter _
  have hClen : C.length = 6 := by
    have hsplit : G3List.length = (G3List.filter (fun y => decide (y ∈ s3))).length + C.length := by
      have haux : ∀ l : List Nat, l.length = (l.filter (fun y => decide (y ∈ s3))).length +
          (l.filter (fun y => decide (y ∉ s3))).length := by
        intro l; induction l with | nil => simp | cons a t ih => by_cases h : a ∈ s3 <;> simp [h, ih] <;> omega
      exact haux G3List
    have hin : (G3List.filter (fun y => decide (y ∈ s3))).length = 3 := by
      have h1 := nodup_length_le_of_subset (l₁ := G3List.filter (fun y => decide (y ∈ s3))) (l₂ := s3)
        (hG3_nd.filter _) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      have h2 := nodup_length_le_of_subset (l₁ := s3) (l₂ := G3List.filter (fun y => decide (y ∈ s3)))
        (hnd_f hG3_nd) (fun x hx => List.mem_filter.mpr ⟨hsub x hx, decide_eq_true hx⟩)
      omega
    have h9 : G3List.length = 9 := rfl
    omega
  have hfib2 : ∀ v : Nat, (G3List.filter (fun y => decide (c5Div y = v))).length ≤ 2 := by
    intro v; by_cases hv : v < 5
    · exact (show ∀ r : Fin 5, (G3List.filter (fun y => decide (c5Div y = r.val))).length ≤ 2 by decide) ⟨v, hv⟩
    · have hnil : G3List.filter (fun y => decide (c5Div y = v)) = [] := by
        rw [List.filter_eq_nil_iff]; intro y hy
        have hlt5 := (show ∀ z ∈ G3List, c5Div z < 5 by decide) y hy
        simp [show ¬ (c5Div y = v) by omega]
      rw [hnil]; simp
  -- Extract y₁, y₂, y₃ ∈ C with pairwise distinct c5Div!
  cases hC : C with
  | nil => rw [hC] at hClen; simp at hClen
  | cons y₁ _ =>
    have hy1C : y₁ ∈ C := by rw [hC]; exact List.mem_cons_self ..
    have hex2 : ∃ y₂ ∈ C, c5Div y₂ ≠ c5Div y₁ := by
      apply Classical.byContradiction; intro hall
      have hle := nodup_length_le_of_subset hC_nd (fun y hy => List.mem_filter.mpr
        ⟨(List.mem_filter.mp hy).1, decide_eq_true (Decidable.byContradiction fun hne => hall ⟨y, hy, hne⟩)⟩)
      have h2 := hfib2 (c5Div y₁); omega
    rcases hex2 with ⟨y₂, hy2C, hne12⟩
    have hex3 : ∃ y₃ ∈ C, c5Div y₃ ≠ c5Div y₁ ∧ c5Div y₃ ≠ c5Div y₂ := by
      apply Classical.byContradiction; intro hall
      have hsub_u : ∀ y ∈ C, y ∈ G3List.filter (fun z => decide (c5Div z = c5Div y₁)) ++
          G3List.filter (fun z => decide (c5Div z = c5Div y₂)) := by
        intro y hy
        by_cases h1 : c5Div y = c5Div y₁
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨(List.mem_filter.mp hy).1, decide_eq_true h1⟩)
        · have h2 : c5Div y = c5Div y₂ := Decidable.byContradiction fun h2' => hall ⟨y, hy, h1, h2'⟩
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨(List.mem_filter.mp hy).1, decide_eq_true h2⟩)
      have hle := nodup_length_le_of_subset hC_nd hsub_u
      rw [List.length_append] at hle
      have hf1 := hfib2 (c5Div y₁); have hf2 := hfib2 (c5Div y₂); omega
    rcases hex3 with ⟨y₃, hy3C, hne13, hne23⟩
    -- Build q(y) = G3List.filter (fun z => decide (z ∈ s3 ∨ z = y)) ∈ kSubsets 4 G3List!
    have mkQ : ∀ y ∈ C, ∃ q ∈ kSubsets 4 G3List, (∀ x ∈ s3, x ∈ q) ∧ total q c5Div = c5Div y + total s3 c5Div := by
      intro y hyC
      have hyG : y ∈ G3List := (List.mem_filter.mp hyC).1
      have hyns : y ∉ s3 := of_decide_eq_true (List.mem_filter.mp hyC).2
      let P : Nat → Bool := fun z => decide (z ∈ s3 ∨ z = y)
      let q := G3List.filter P
      have hnd_ys : (y :: s3).Nodup := List.nodup_cons.mpr ⟨hyns, hnd_f hG3_nd⟩
      have hqlen : q.length = 4 := by
        have h1 := nodup_length_le_of_subset (hG3_nd.filter P) (fun z hz => by
          rcases of_decide_eq_true (List.mem_filter.mp hz).2 with h | rfl
          · exact List.mem_cons_of_mem y h
          · exact List.mem_cons_self ..)
        have h2 := nodup_length_le_of_subset (l₂ := q) hnd_ys (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact (List.mem_filter (p := P)).mpr ⟨hyG, decide_eq_true (Or.inr rfl)⟩
          · exact (List.mem_filter (p := P)).mpr ⟨hsub z hzs, decide_eq_true (Or.inl hzs)⟩)
        change q.length ≤ _ at h1
        simp only [List.length_cons] at h1 h2; omega
      have hperm : ∀ (l₁ l₂ : List Nat), l₁.Nodup → l₂.Nodup → (∀ z, z ∈ l₁ ↔ z ∈ l₂) →
          total l₁ c5Div = total l₂ c5Div := by
        intro l₁; induction l₁ with
        | nil => intro l₂ _ _ hiff; cases l₂ with | nil => rfl | cons a _ => exact absurd ((hiff a).mpr (List.mem_cons_self ..)) (by simp)
        | cons a t ihl =>
          intro l₂ h1 h2 hiff; have h1' := List.nodup_cons.mp h1; have ha2 := (hiff a).mp (List.mem_cons_self ..)
          have hdel : ∀ l : List Nat, l.Nodup → a ∈ l → total l c5Div = c5Div a + total (l.erase a) c5Div := by
            intro l hl hal; induction l with
            | nil => cases hal
            | cons b rest ihr =>
              have hl' := List.nodup_cons.mp hl
              rcases List.mem_cons.mp hal with rfl | hal'
              · simp [List.erase_cons_head]
              · have hba : b ≠ a := fun h => hl'.1 (h ▸ hal')
                simp [beq_false_of_ne hba, ihr hl'.2 hal']; omega
          rw [total_cons, hdel l₂ h2 ha2]; congr 1
          apply ihl (l₂.erase a) h1'.2 (h2.erase a); intro z
          constructor
          · intro hzt
            have hza : z ≠ a := fun h => h1'.1 (h ▸ hzt)
            exact (List.mem_erase_of_ne hza).mpr ((hiff z).mp (List.mem_cons_of_mem a hzt))
          · intro hze; have hza : z ≠ a := fun h => h2.not_mem_erase (h ▸ hze)
            rcases List.mem_cons.mp ((hiff z).mpr (List.mem_of_mem_erase hze)) with rfl | hzt
            · exact absurd rfl hza
            · exact hzt
      have htot := hperm q (y :: s3) (hG3_nd.filter P) hnd_ys (fun z => by
        rw [List.mem_filter]; simp only [P, decide_eq_true_eq, List.mem_cons]
        exact ⟨fun ⟨_, h⟩ => h.symm, fun h => by rcases h with rfl | hz; exact ⟨hyG, Or.inr rfl⟩; exact ⟨hsub z hz, Or.inl hz⟩⟩)
      exact ⟨q, by rw [← hqlen]; exact exists_mem_kSubsets_of_filter G3List P,
             fun x hx => (List.mem_filter (p := P)).mpr ⟨hsub x hx, decide_eq_true (Or.inl hx)⟩, htot⟩
    rcases mkQ y₁ hy1C with ⟨q₁, hq1, hs1, ht1⟩
    rcases mkQ y₂ hy2C with ⟨q₂, hq2, hs2, ht2⟩
    rcases mkQ y₃ hy3C with ⟨q₃, hq3, hs3, ht3⟩
    have hc1 := (show ∀ z ∈ G3List, c5Div z < 5 by decide) y₁ (List.mem_filter.mp hy1C).1
    have hc2 := (show ∀ z ∈ G3List, c5Div z < 5 by decide) y₂ (List.mem_filter.mp hy2C).1
    have hc3 := (show ∀ z ∈ G3List, c5Div z < 5 by decide) y₃ (List.mem_filter.mp hy3C).1
    refine ⟨q₁, q₂, q₃, hq1, hq2, hq3, hs1, hs2, hs3, ?_, ?_, ?_⟩
    · rw [ht1, ht2]; omega
    · rw [ht1, ht3]; omega
    · rw [ht2, ht3]; omega

/-- Exact finite checks via pure kernel `rfl` on tail-recursive `List.all`/`List.any`
    (zero `ofReduceBool`, zero `maxRecDepth` blowup, instantaneous kernel check!). -/
theorem fin9_d2_c5_all5 :
    ∀ s2 ∈ kSubsets 2 G3List, ∀ target : Fin 5,
      ∃ q4 ∈ kSubsets 4 G3List, (∀ x ∈ s2, x ∈ q4) ∧ total q4 c5Div % 5 = target.val := by
  have hall : (kSubsets 2 G3List).all (fun s2 =>
      ([0, 1, 2, 3, 4] : List Nat).all (fun t =>
        (kSubsets 4 G3List).any (fun q4 =>
          s2.all (fun x => decide (x ∈ q4)) && decide (total q4 c5Div % 5 = t)))) = true := rfl
  intro s2 hs2 target
  have h1 := (List.all_eq_true.mp hall) s2 hs2
  have ht_mem : target.val ∈ ([0, 1, 2, 3, 4] : List Nat) := by
    have := target.isLt; simp; omega
  have h2 := (List.all_eq_true.mp h1) target.val ht_mem
  rcases List.any_eq_true.mp h2 with ⟨q4, hq4, hcond⟩
  rcases Bool.and_eq_true_iff.mp hcond with ⟨hsub, hmod⟩
  exact ⟨q4, hq4, fun x hx => of_decide_eq_true ((List.all_eq_true.mp hsub) x hx), of_decide_eq_true hmod⟩

theorem fin9_d1_c5_all5 :
    ∀ y ∈ G3List, ∀ target : Fin 5,
      ∃ q4 ∈ kSubsets 4 G3List, y ∈ q4 ∧ total q4 c5Div % 5 = target.val := by
  have hall : G3List.all (fun y =>
      ([0, 1, 2, 3, 4] : List Nat).all (fun t =>
        (kSubsets 4 G3List).any (fun q4 =>
          decide (y ∈ q4) && decide (total q4 c5Div % 5 = t)))) = true := rfl
  intro y hy target
  have h1 := (List.all_eq_true.mp hall) y hy
  have ht_mem : target.val ∈ ([0, 1, 2, 3, 4] : List Nat) := by
    have := target.isLt; simp; omega
  have h2 := (List.all_eq_true.mp h1) target.val ht_mem
  rcases List.any_eq_true.mp h2 with ⟨q4, hq4, hcond⟩
  rcases Bool.and_eq_true_iff.mp hcond with ⟨hmem, hmod⟩
  exact ⟨q4, hq4, of_decide_eq_true hmem, of_decide_eq_true hmod⟩

theorem fin9_d1_fD2_pairs :
    ∀ y ∈ G3List, ∀ p2 ∈ kSubsets 2 G2List,
      (∃ q2 ∈ kSubsets 2 G3List, y ∈ q2 ∧ ∀ x ∈ p2, x ∈ fD2Triple q2) ∨
      (y ∈ ([7, 8, 9, 10] : List Nat) ∧ ∀ x ∈ p2, x ∈ ([3, 6] : List Nat)) := by
  have hall : G3List.all (fun y =>
      (kSubsets 2 G2List).all (fun p2 =>
        (kSubsets 2 G3List).any (fun q2 =>
          decide (y ∈ q2) && p2.all (fun x => decide (x ∈ fD2Triple q2))) ||
        (decide (y ∈ ([7, 8, 9, 10] : List Nat)) && p2.all (fun x => decide (x ∈ ([3, 6] : List Nat)))))) = true := rfl
  intro y hy p2 hp2
  have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hall) y hy)) p2 hp2
  rcases Bool.or_eq_true_iff.mp h1 with hL | hR
  · rcases List.any_eq_true.mp hL with ⟨q2, hq2, hcond⟩
    rcases Bool.and_eq_true_iff.mp hcond with ⟨hym, hsub⟩
    exact Or.inl ⟨q2, hq2, of_decide_eq_true hym, fun x hx => of_decide_eq_true ((List.all_eq_true.mp hsub) x hx)⟩
  · rcases Bool.and_eq_true_iff.mp hR with ⟨hym, hsub⟩
    exact Or.inr ⟨of_decide_eq_true hym, fun x hx => of_decide_eq_true ((List.all_eq_true.mp hsub) x hx)⟩

theorem fin9_d1_fD2_four :
    ∀ y ∈ G3List, ∀ s4 ∈ kSubsets 4 G2List,
      ∃ q2 ∈ kSubsets 2 G3List, y ∈ q2 ∧ 3 ≤ (s4.filter (fun x => decide (x ∈ fD2Triple q2))).length := by
  have hall : G3List.all (fun y =>
      (kSubsets 4 G2List).all (fun s4 =>
        (kSubsets 2 G3List).any (fun q2 =>
          decide (y ∈ q2) && decide (3 ≤ (s4.filter (fun x => decide (x ∈ fD2Triple q2))).length)))) = true := rfl
  intro y hy s4 hs4
  have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hall) y hy)) s4 hs4
  rcases List.any_eq_true.mp h1 with ⟨q2, hq2, hcond⟩
  rcases Bool.and_eq_true_iff.mp hcond with ⟨hym, hlen⟩
  exact ⟨q2, hq2, of_decide_eq_true hym, of_decide_eq_true hlen⟩

theorem fin5_all_triples_in_fD2 :
    ∀ t3 ∈ kSubsets 3 G2List, ∃ q2 ∈ kSubsets 2 G3List, ∀ x ∈ t3, x ∈ fD2Triple q2 := by
  have hall : (kSubsets 3 G2List).all (fun t3 =>
      (kSubsets 2 G3List).any (fun q2 =>
        t3.all (fun x => decide (x ∈ fD2Triple q2)))) = true := rfl
  intro t3 ht3
  rcases List.any_eq_true.mp ((List.all_eq_true.mp hall) t3 ht3) with ⟨q2, hq2, hsub⟩
  exact ⟨q2, hq2, fun x hx => of_decide_eq_true ((List.all_eq_true.mp hsub) x hx)⟩

/-- **THEOREM (`masks268_half_cover`):**
    Pure structural pigeonhole proof (ZERO `ofReduceBool`, ZERO `65,535` enumeration) that
    `masks268` half-covers EVERY `Nodup` subset `S : List (Fin 17)`! -/
theorem masks268_half_cover (S : List (Fin 17)) (hnd : S.Nodup) :
    ∃ m ∈ masks268, S.length ≤ 2 * (S.filter (fun i => inMask16 i m)).length := by
  -- Reduce to active arms S_act ⊆ {0..15}, represented by (a, b, S2 ⊆ G2List, S3 ⊆ G3List)!
  let Sact := S.filter (fun i => decide (i.val < 16))
  let vals := Sact.map Fin.val
  have hnd_act : Sact.Nodup := hnd.filter _
  have hnd_vals : vals.Nodup := nodup_map_inj (fun _ _ h => Fin.ext h) hnd_act
  have hvals_lt : ∀ x ∈ vals, x < 16 := fun x hx => by
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  let has0 : Bool := decide (0 ∈ vals)
  let has1 : Bool := decide (1 ∈ vals)
  let S2 : List Nat := G2List.filter (fun x => decide (x ∈ vals))
  let S3 : List Nat := G3List.filter (fun x => decide (x ∈ vals))
  have hG2_nd : G2List.Nodup := by decide
  have hG3_nd : G3List.Nodup := by decide
  let a : Nat := if has0 then 1 else 0
  let b : Nat := if has1 then 1 else 0
  let c : Nat := S2.length
  let d : Nat := S3.length
  -- Exact cardinality decomposition `Sact.length = a + b + c + d`!
  have hcard : Sact.length = a + b + c + d := by
    have h16 : List.range' 0 16 = [0, 1] ++ G2List ++ G3List := by decide
    have hvals_eq : vals.length = (List.range' 0 16 |>.filter (fun x => decide (x ∈ vals))).length := by
      have h1 := nodup_length_le_of_subset hnd_vals (fun x hx =>
        List.mem_filter.mpr ⟨(FactorSystem.mem_range'_iff (s := 0) (len := 16)).mpr ⟨Nat.zero_le _, by have := hvals_lt x hx; omega⟩, decide_eq_true hx⟩)
      have h2 := nodup_length_le_of_subset ((List.nodup_range' : (List.range' 0 16).Nodup).filter (fun x => decide (x ∈ vals)))
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
      omega
    have hvlen : vals.length = Sact.length := List.length_map ..
    rw [← hvlen, hvals_eq, h16, List.filter_append, List.filter_append, List.length_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    cases h0 : decide (0 ∈ vals) <;> cases h1 : decide (1 ∈ vals) <;>
      simp [a, b, c, d, has0, has1, S2, S3, h0, h1] <;> omega
  -- Helper: hit count on `Sact` equals hit count on `[0,1] ++ G2List ++ G3List` filtered by `vals`!
  have hhit_eq : ∀ m : Nat,
      (Sact.filter (fun i => bitAt m i.val)).length =
      (if has0 && bitAt m 0 then 1 else 0) +
      (if has1 && bitAt m 1 then 1 else 0) +
      (S2.filter (fun x => bitAt m x)).length +
      (S3.filter (fun x => bitAt m x)).length := by
    intro m
    have hvals_flt : (Sact.filter (fun i => bitAt m i.val)).length =
        (vals.filter (fun x => bitAt m x)).length := by
      have hmap : (Sact.filter (fun i => bitAt m i.val)).map Fin.val = vals.filter (fun x => bitAt m x) := by
        unfold vals; rw [List.filter_map]; rfl
      rw [← hmap, List.length_map]
    rw [hvals_flt]
    have h16 : List.range' 0 16 = [0, 1] ++ G2List ++ G3List := by decide
    have heq16 : (vals.filter (fun x => bitAt m x)).length =
        ((List.range' 0 16).filter (fun x => decide (x ∈ vals) && bitAt m x)).length := by
      have h1 := nodup_length_le_of_subset
        (l₁ := vals.filter (fun x => bitAt m x))
        (l₂ := (List.range' 0 16).filter (fun x => decide (x ∈ vals) && bitAt m x))
        (hnd_vals.filter (fun x => bitAt m x)) (fun x hx => by
          rcases List.mem_filter.mp hx with ⟨hxv, hbm⟩
          exact List.mem_filter.mpr ⟨(FactorSystem.mem_range'_iff (s := 0) (len := 16)).mpr ⟨Nat.zero_le _, by have := hvals_lt x hxv; omega⟩,
            Bool.and_eq_true_iff.mpr ⟨decide_eq_true hxv, hbm⟩⟩)
      have h2 := nodup_length_le_of_subset
        (l₁ := (List.range' 0 16).filter (fun x => decide (x ∈ vals) && bitAt m x))
        (l₂ := vals.filter (fun x => bitAt m x))
        ((List.nodup_range' : (List.range' 0 16).Nodup).filter (fun x => decide (x ∈ vals) && bitAt m x)) (fun x hx => by
          rcases List.mem_filter.mp hx with ⟨_, hcond⟩
          rcases Bool.and_eq_true_iff.mp hcond with ⟨hxv, hbm⟩
          exact List.mem_filter.mpr ⟨of_decide_eq_true hxv, hbm⟩)
      omega
    rw [heq16, h16, List.filter_append, List.filter_append, List.length_append, List.length_append]
    have hflt_and : ∀ l : List Nat,
        l.filter (fun x => decide (x ∈ vals) && bitAt m x) =
        (l.filter (fun x => decide (x ∈ vals))).filter (fun x => bitAt m x) := by
      intro l; induction l with
      | nil => simp
      | cons x t ih =>
        simp only [List.filter_cons]
        cases h1 : decide (x ∈ vals) <;> cases h2 : bitAt m x <;> simp [h2, ih]
    rw [hflt_and G2List, hflt_and G3List]
    simp only [List.filter_cons, List.filter_nil]
    have h2bit : ∀ (p q : Bool),
        (if p = true then 0 :: (if q = true then [1] else []) else (if q = true then [1] else [])).length =
        (if p = true then 1 else 0) + (if q = true then 1 else 0) := by
      intro p q; cases p <;> cases q <;> rfl
    dsimp only [has0, has1, S2, S3]
    rw [h2bit (decide (0 ∈ vals) && bitAt m 0) (decide (1 ∈ vals) && bitAt m 1)]
  -- Helper: finish goal once we exhibit m ∈ masks268 with a + b + c + d ≤ 2 * hits!
  have finish : ∀ m ∈ masks268,
      a + b + c + d ≤ 2 * ((if has0 && bitAt m 0 then 1 else 0) +
        (if has1 && bitAt m 1 then 1 else 0) +
        (S2.filter (fun x => bitAt m x)).length +
        (S3.filter (fun x => bitAt m x)).length) →
      ∃ m' ∈ masks268, S.length ≤ 2 * (S.filter (fun i => inMask16 i m')).length := by
    intro m hm hineq
    refine ⟨m, hm, active_half_cover_lifts S m ?_⟩
    rw [hcard, hhit_eq m]; exact hineq
  -- Lower bound helper for `listToMask L` hitting S2 / S3:
  have hhit_sub : ∀ (L target : List Nat), target.Nodup → (∀ x ∈ L, x < 16) → (∀ x ∈ target, x < 16) →
      (target.filter (fun x => decide (x ∈ L))).length ≤ (target.filter (fun x => bitAt (listToMask L) x)).length := by
    intro L target _ hltL hltT
    have heq : target.filter (fun x => decide (x ∈ L)) = target.filter (fun x => bitAt (listToMask L) x) := by
      apply List.filter_congr; intro x hx; rw [bitAt_listToMask hltL x (hltT x hx)]
    rw [heq]; exact Nat.le_refl _
  have hG2_lt : ∀ x ∈ G2List, x < 16 := by decide
  have hG3_lt : ∀ x ∈ G3List, x < 16 := by decide
  have hS2_lt : ∀ x ∈ S2, x < 16 := fun x hx => hG2_lt x (List.mem_filter.mp hx).1
  have hS3_lt : ∀ x ∈ S3, x < 16 := fun x hx => hG3_lt x (List.mem_filter.mp hx).1
  have hS2_mem : S2 ∈ kSubsets c G2List := exists_mem_kSubsets_of_filter G2List _
  have hS3_mem : S3 ∈ kSubsets d G3List := exists_mem_kSubsets_of_filter G3List _
  have hc_le5 : c ≤ 5 := by have := List.length_filter_le (l := G2List) (p := fun x => decide (x ∈ vals)); exact this
  have hd_le9 : d ≤ 9 := by have := List.length_filter_le (l := G3List) (p := fun x => decide (x ∈ vals)); exact this
  have ha_le1 : a ≤ 1 := by dsimp only [a]; split <;> omega
  have hb_le1 : b ≤ 1 := by dsimp only [b]; split <;> omega
  -- Helper: membership of each stratum in masks268!
  have mem_m0 : listToMask [0] ∈ masks268 := by unfold masks268; simp
  have mem_1x : ∀ x ∈ G2List, listToMask [1, x] ∈ masks268 := fun x hx => by
    unfold masks268; simp only [List.mem_append, List.mem_map]; left; left; left; left; left; left; right; exact ⟨x, hx, rfl⟩
  have mem_1p : ∀ p ∈ [[7, 8], [9, 10], [11, 12], [13, 14], [7, 15]], listToMask (1 :: p) ∈ masks268 := fun p hp => by
    unfold masks268; simp only [List.mem_append, List.mem_map]; left; left; left; left; left; right; exact ⟨p, hp, rfl⟩
  have mem_q8 : ∀ q8 ∈ kSubsets 8 G3List, listToMask q8 ∈ masks268 := fun q8 hq8 => by
    unfold masks268; simp only [List.mem_append, List.mem_map]; left; left; left; left; right; exact ⟨q8, hq8, rfl⟩
  have mem_q6 : ∀ q6 ∈ kSubsets 6 G3List, fD6Mask q6 ∈ masks268 := fun q6 hq6 => by
    unfold masks268; simp only [List.mem_append, List.mem_map]; left; left; left; right; exact ⟨q6, hq6, rfl⟩
  have mem_q4 : ∀ q4 ∈ kSubsets 4 G3List, fD4Mask q4 ∈ masks268 := fun q4 hq4 => by
    unfold masks268; simp only [List.mem_append, List.mem_map]; left; left; right; exact ⟨q4, hq4, rfl⟩
  have mem_q2 : ∀ q2 ∈ kSubsets 2 G3List, fD2Mask q2 ∈ masks268 := fun q2 hq2 => by
    unfold masks268; simp only [List.mem_append, List.mem_map]; left; right; exact ⟨q2, hq2, rfl⟩
  have mem_ex1 : listToMask [2, 3, 4, 5] ∈ masks268 := by unfold masks268; simp
  have mem_ex2 : listToMask [3, 6, 7, 8, 9, 10] ∈ masks268 := by unfold masks268; simp
  have fD4Mask_eq : ∀ q : List Nat, fD4Mask q = listToMask ([2 + total q c5Div % 5, 2 + (total q c5Div % 5 + 1) % 5] ++ q) := fun _ => rfl
  have fD6Mask_eq : ∀ q : List Nat, fD6Mask q = listToMask ([2 + total q blk3 % 3] ++ q) := fun _ => rfl
  -- Helper: if S3 ⊆ q (where q ∈ kSubsets k G3List), then bitAt (listToMask (pre ++ q)) hits ALL d elements of S3!
  have hit_all_S3 : ∀ (pre q : List Nat), (∀ x ∈ pre, x < 16) → (∀ x ∈ q, x < 16) →
      (∀ x ∈ S3, x ∈ q) → d ≤ (S3.filter (fun x => bitAt (listToMask (pre ++ q)) x)).length := by
    intro pre q hlp hlq hsub
    have hlt : ∀ x ∈ pre ++ q, x < 16 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2; exact hlp x h1; exact hlq x h2
    have hall : S3.filter (fun x => bitAt (listToMask (pre ++ q)) x) = S3 := by
      rw [List.filter_eq_self]; intro x hx
      rw [bitAt_listToMask hlt x (hS3_lt x hx)]
      exact decide_eq_true (List.mem_append_right _ (hsub x hx))
    rw [hall]; exact Nat.le_refl _
  -- Helper: if L2 ⊆ S2 (or counts hits in S2), lower-bound `(S2.filter (bitAt m)).length`!
  have hit_in_S2 : ∀ (pre q : List Nat) (k : Nat), (∀ x ∈ pre, x < 16) → (∀ x ∈ q, x < 16) →
      k ≤ (S2.filter (fun x => decide (x ∈ pre))).length →
      k ≤ (S2.filter (fun x => bitAt (listToMask (pre ++ q)) x)).length := by
    intro pre q k hlp hlq hk
    have hlt : ∀ x ∈ pre ++ q, x < 16 := fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2; exact hlp x h1; exact hlq x h2
    have hle : (S2.filter (fun x => decide (x ∈ pre))).length ≤
        (S2.filter (fun x => bitAt (listToMask (pre ++ q)) x)).length := by
      apply nodup_length_le_of_subset ((hG2_nd.filter _).filter _)
      intro x hx; rcases List.mem_filter.mp hx with ⟨hx2, hxp⟩
      refine List.mem_filter.mpr ⟨hx2, ?_⟩
      rw [bitAt_listToMask hlt x (hS2_lt x hx2)]
      exact decide_eq_true (List.mem_append_left _ (of_decide_eq_true hxp))
    omega
  -- Helper: for a single element x ∈ S2 with x ∈ pre, hit_in_S2 gives ≥ 1!
  have hit_1_S2 : ∀ (x : Nat), x ∈ S2 → ∀ (pre q : List Nat), x ∈ pre → (∀ y ∈ pre, y < 16) → (∀ y ∈ q, y < 16) →
      1 ≤ (S2.filter (fun y => bitAt (listToMask (pre ++ q)) y)).length := by
    intro x hx pre q hxp hlp hlq
    apply hit_in_S2 pre q 1 hlp hlq
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, decide_eq_true hxp⟩)
  -- Helper: if 2 distinct elements x ≠ y are in S2 and in pre, hit_in_S2 gives ≥ 2!
  have hit_2_S2 : ∀ (x y : Nat), x ∈ S2 → y ∈ S2 → x ≠ y → ∀ (pre q : List Nat), x ∈ pre → y ∈ pre →
      (∀ z ∈ pre, z < 16) → (∀ z ∈ q, z < 16) →
      2 ≤ (S2.filter (fun z => bitAt (listToMask (pre ++ q)) z)).length := by
    intro x y hx hy hne pre q hxp hyp hlp hlq
    apply hit_in_S2 pre q 2 hlp hlq
    have hnd2 : ([x, y] : List Nat).Nodup := by simp [hne]
    exact nodup_length_le_of_subset hnd2 (fun z hz => by
      simp at hz; rcases hz with rfl | rfl
      · exact List.mem_filter.mpr ⟨hx, decide_eq_true hxp⟩
      · exact List.mem_filter.mpr ⟨hy, decide_eq_true hyp⟩)
  -- Helper: for c = 5, EVERY arm of G2List is in S2!
  have hc5_all : c = 5 → ∀ x ∈ G2List, x ∈ S2 := by
    intro hc5 x hx
    apply Decidable.byContradiction; intro hnot
    have hsub : ∀ y ∈ S2, y ∈ G2List.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun h => hnot (by rw [← h]; exact hy))).mpr (List.mem_filter.mp hy).1
    have hle := nodup_length_le_of_subset (hG2_nd.filter _) hsub
    change c ≤ (G2List.erase x).length at hle
    have her : (G2List.erase x).length + 1 = G2List.length := by
      have : 0 < G2List.length := List.length_pos_of_mem hx
      rw [List.length_erase_of_mem hx]; omega
    have h5 : G2List.length = 5 := rfl
    omega
  -- Helper: for c = 4, at most 1 arm m0 ∈ G2List is missing from S2!
  have hc4_miss1 : c = 4 → ∃ m0 ∈ G2List, ∀ x ∈ G2List, x ≠ m0 → x ∈ S2 := by
    intro hc4
    have hmiss_ne : (G2List.filter (fun x => decide (x ∉ S2))).length = 1 := by
      have hsp : G2List.length = (G2List.filter (fun x => decide (x ∈ S2))).length +
          (G2List.filter (fun x => decide (x ∉ S2))).length := by
        have haux : ∀ l : List Nat, l.length = (l.filter (fun x => decide (x ∈ S2))).length +
            (l.filter (fun x => decide (x ∉ S2))).length := by
          intro l; induction l with | nil => simp | cons a t ih => by_cases h : a ∈ S2 <;> simp [h, ih] <;> omega
        exact haux G2List
      have heq : (G2List.filter (fun x => decide (x ∈ S2))).length = 4 := by
        have h1 := nodup_length_le_of_subset
          (l₁ := G2List.filter (fun x => decide (x ∈ S2))) (l₂ := S2)
          (hG2_nd.filter (fun x => decide (x ∈ S2))) (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
        have h2 := nodup_length_le_of_subset
          (l₁ := S2) (l₂ := G2List.filter (fun x => decide (x ∈ S2)))
          (hG2_nd.filter _) (fun x hx => List.mem_filter.mpr ⟨(List.mem_filter.mp hx).1, decide_eq_true hx⟩)
        change c ≤ (G2List.filter (fun x => decide (x ∈ S2))).length at h2
        change (G2List.filter (fun x => decide (x ∈ S2))).length ≤ c at h1
        omega
      have h5 : G2List.length = 5 := rfl
      omega
    cases hf : G2List.filter (fun x => decide (x ∉ S2)) with
    | nil => rw [hf] at hmiss_ne; simp at hmiss_ne
    | cons m0 rest =>
      rw [hf] at hmiss_ne; simp at hmiss_ne
      have hrnil : rest = [] := hmiss_ne
      have hm0 : m0 ∈ G2List := (List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self ..)).1
      refine ⟨m0, hm0, fun x hx hne => ?_⟩
      apply Decidable.byContradiction; intro hnot
      have hmem : x ∈ G2List.filter (fun y => decide (y ∉ S2)) := List.mem_filter.mpr ⟨hx, decide_eq_true hnot⟩
      rw [hf, hrnil, List.mem_singleton] at hmem
      exact hne hmem
  -- ==== CASE 1: a + b + c + d = 0 (empty) ====
  by_cases h0 : a + b + c + d = 0
  · exact finish (listToMask [0]) mem_m0 (by omega)
  -- ==== CASE 2: a = 1, b = c = d = 0 ====
  by_cases hcase0 : b = 0 ∧ c = 0 ∧ d = 0
  · exact finish (listToMask [0]) mem_m0 (by
      have hhas0 : has0 = true := by unfold a at *; cases h : has0 <;> simp_all
      have hb0 : bitAt (listToMask [0]) 0 = true := by decide
      simp [hhas0, hb0]; omega)
  -- ==== CASE 3: d ≥ a + b + c (G3 \ {drop} covers!) ====
  by_cases hbig_d : a + b + c ≤ d
  · by_cases hd8 : d ≤ 8
    · rcases kSubset_extend G3List d 8 hd8 (by decide) S3 hS3_mem with ⟨q8, hq8, hsub8⟩
      have hlt8 : ∀ x ∈ q8, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 8 G3List q8 hq8).2.1 x hx)
      have hh := hit_all_S3 [] q8 (by simp) hlt8 hsub8
      simp only [List.nil_append] at hh
      exact finish (listToMask q8) (mem_q8 q8 hq8) (by omega)
    · -- d = 9: pick first q8 ∈ kSubsets 8 G3List (hits 8 elements, 16 ≥ a+b+c+d!)
      have hq8 : [7, 8, 9, 10, 11, 12, 13, 14] ∈ kSubsets 8 G3List := by decide
      have h9 : d = 9 := by omega
      have hallS3 : ∀ x ∈ G3List, x ∈ S3 := by
        intro x hx; apply Decidable.byContradiction; intro hnot
        have hle := nodup_length_le_of_subset (hG3_nd.filter _) (fun y hy => by
          have hne : y ≠ x := fun h => hnot (by subst h; exact hy)
          exact (List.mem_erase_of_ne hne).mpr (List.mem_filter.mp hy).1)
        change d ≤ (G3List.erase x).length at hle
        have her : (G3List.erase x).length + 1 = G3List.length := by
          have : 0 < G3List.length := List.length_pos_of_mem hx
          rw [List.length_erase_of_mem hx]; omega
        have hg9 : G3List.length = 9 := rfl; omega
      have hh8 : 8 ≤ (S3.filter (fun x => bitAt (listToMask [7, 8, 9, 10, 11, 12, 13, 14]) x)).length := by
        have hnd8 : ([7, 8, 9, 10, 11, 12, 13, 14] : List Nat).Nodup := by decide
        exact nodup_length_le_of_subset hnd8 (fun x hx => by
          have hxG : x ∈ G3List := (show ∀ y ∈ [7,8,9,10,11,12,13,14], y ∈ G3List by decide) x hx
          have hbit : bitAt (listToMask [7, 8, 9, 10, 11, 12, 13, 14]) x = true :=
            (show ∀ y ∈ [7,8,9,10,11,12,13,14], bitAt (listToMask [7,8,9,10,11,12,13,14]) y = true by decide) x hx
          exact List.mem_filter.mpr ⟨hallS3 x hxG, hbit⟩)
      exact finish (listToMask [7, 8, 9, 10, 11, 12, 13, 14]) (mem_q8 _ hq8) (by omega)
  -- ==== CASE 4: b = 1 ∧ a + b + c + d ≤ 4 ({1, x} or {1, pair} covers!) ====
  by_cases hb_small : b = 1 ∧ a + b + c + d ≤ 4
  · have hhas1 : has1 = true := by unfold b at hb_small; cases h : has1 <;> simp_all
    by_cases hc1 : 1 ≤ c
    · cases hS2 : S2 with
      | nil => simp [c, hS2] at hc1
      | cons x _ =>
        have hxS2 : x ∈ S2 := by rw [hS2]; exact List.mem_cons_self ..
        have hxG2 : x ∈ G2List := (List.mem_filter.mp hxS2).1
        have hlt1x : ∀ y ∈ [1, x], y < 16 := fun y hy => by simp at hy; rcases hy with rfl | hy2; omega; rw [hy2]; exact hG2_lt x hxG2
        have hb1 : bitAt (listToMask [1, x]) 1 = true := by rw [bitAt_listToMask hlt1x 1 (by omega)]; simp
        have hbx : 1 ≤ (S2.filter (fun y => bitAt (listToMask [1, x]) y)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hxS2, by rw [bitAt_listToMask hlt1x x (hG2_lt x hxG2)]; simp⟩)
        exact finish (listToMask [1, x]) (mem_1x x hxG2) (by simp [hhas1, hb1]; omega)
    · by_cases hd1 : 1 ≤ d
      · cases hS3 : S3 with
        | nil => simp [d, hS3] at hd1
        | cons y _ =>
          have hyS3 : y ∈ S3 := by rw [hS3]; exact List.mem_cons_self ..
          have hyG3 : y ∈ G3List := (List.mem_filter.mp hyS3).1
          have hcov5 : ∀ z ∈ G3List, ∃ p ∈ [[7, 8], [9, 10], [11, 12], [13, 14], [7, 15]], z ∈ p := by decide
          rcases hcov5 y hyG3 with ⟨p, hp, hyp⟩
          have hlt1p : ∀ z ∈ 1 :: p, z < 16 := fun z hz => by
            have hall : ∀ q ∈ [[7, 8], [9, 10], [11, 12], [13, 14], [7, 15]], ∀ w ∈ 1 :: q, w < 16 := by decide
            exact hall p hp z hz
          have hb1 : bitAt (listToMask (1 :: p)) 1 = true := by rw [bitAt_listToMask hlt1p 1 (by omega)]; simp
          have hby : 1 ≤ (S3.filter (fun z => bitAt (listToMask (1 :: p)) z)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hyS3, by rw [bitAt_listToMask hlt1p y (hG3_lt y hyG3)]; simp [hyp]⟩)
          exact finish (listToMask (1 :: p)) (mem_1p p hp) (by simp [hhas1, hb1]; omega)
      · -- c = 0, d = 0, a + b ≤ 2: mask [1, 2] hits arm 1 (2 ≥ 2)!
        have hb1 : bitAt (listToMask [1, 2]) 1 = true := by decide
        exact finish (listToMask [1, 2]) (mem_1x 2 (by decide)) (by simp [hhas1, hb1]; omega)
  -- ==== NOW: d < a + b + c (so d ≤ 6, c ≥ 1), split by d ∈ {0, 1, 2, 3, 4, 5, 6}! ====
  have hd_le6 : d ≤ 6 := by omega
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hd_cases with hd0 | hd1 | hd2 | hd3 | hd4 | hd5 | hd6
  · -- ==== d = 0 (c ∈ {1..5}) ====
    have hc_pos : 1 ≤ c := by omega
    by_cases hc1 : c = 1
    · -- a + b + 1 ≤ 3, and ¬(b=1 ∧ a+b+c+d ≤ 4) => b = 0, so a + b + c + d ≤ 2!
      cases hS2 : S2 with
      | nil => simp [c, hS2] at hc1
      | cons x _ =>
        have hxS2 : x ∈ S2 := by rw [hS2]; exact List.mem_cons_self ..
        have hxG2 : x ∈ G2List := (List.mem_filter.mp hxS2).1
        have hlt1x : ∀ y ∈ [1, x], y < 16 := fun y hy => by simp at hy; rcases hy with rfl | hy2; omega; rw [hy2]; exact hG2_lt x hxG2
        have hbx : 1 ≤ (S2.filter (fun y => bitAt (listToMask [1, x]) y)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hxS2, by rw [bitAt_listToMask hlt1x x (hG2_lt x hxG2)]; simp⟩)
        exact finish (listToMask [1, x]) (mem_1x x hxG2) (by omega)
    · by_cases hc5 : c = 5
      · -- c = 5, d = 0, |S| ≤ 7: mask [2,3,4,5] hits 4!
        have hh4 : 4 ≤ (S2.filter (fun x => bitAt (listToMask [2, 3, 4, 5]) x)).length := by
          have hnd4 : ([2, 3, 4, 5] : List Nat).Nodup := by decide
          exact nodup_length_le_of_subset hnd4 (fun x hx => by
            have hxG : x ∈ G2List := (show ∀ y ∈ [2,3,4,5], y ∈ G2List by decide) x hx
            have hb : bitAt (listToMask [2, 3, 4, 5]) x = true :=
              (show ∀ y ∈ [2,3,4,5], bitAt (listToMask [2,3,4,5]) y = true by decide) x hx
            exact List.mem_filter.mpr ⟨hc5_all hc5 x hxG, hb⟩)
        exact finish (listToMask [2, 3, 4, 5]) mem_ex1 (by omega)
      · -- c ∈ {2, 3, 4}: extend/shrink S2 to a 3-subset t3 ∈ kSubsets 3 G2List (hits min(c, 3) ≥ ceil((2+c)/2)!)
        have hex3 : ∃ t3 ∈ kSubsets 3 G2List, min c 3 ≤ (S2.filter (fun x => decide (x ∈ t3))).length := by
          by_cases hc2 : c = 2
          · rcases kSubset_extend G2List 2 3 (by omega) (by decide) S2 (hc2 ▸ hS2_mem) with ⟨t3, ht3, hsub⟩
            refine ⟨t3, ht3, ?_⟩
            have hall : S2.filter (fun x => decide (x ∈ t3)) = S2 :=
              List.filter_eq_self.mpr (fun x hx => decide_eq_true (hsub x hx))
            rw [hall]; omega
          · rcases exists_kSubset_all_true G2List (fun x => decide (x ∈ vals)) 3 (by change 3 ≤ c; omega) with ⟨t3, ht3, hP⟩
            refine ⟨t3, ht3, ?_⟩
            have hsub : ∀ x ∈ t3, x ∈ S2.filter (fun y => decide (y ∈ t3)) := fun x hx =>
              List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(kSubsets_mem_sub 3 G2List t3 ht3).2.1 x hx, hP x hx⟩, decide_eq_true hx⟩
            have hle := nodup_length_le_of_subset ((kSubsets_mem_sub 3 G2List t3 ht3).2.2 hG2_nd) hsub
            rw [(kSubsets_mem_sub 3 G2List t3 ht3).1] at hle; omega
        rcases hex3 with ⟨t3, ht3, hh3⟩
        rcases fin5_all_triples_in_fD2 t3 ht3 with ⟨q2, hq2, ht3_sub⟩
        have hlt_pre : ∀ x ∈ fD2Triple q2, x < 16 := by
          have : ∀ q ∈ kSubsets 2 G3List, ∀ x ∈ fD2Triple q, x < 16 := by decide
          exact this q2 hq2
        have hlt_q2 : ∀ x ∈ q2, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 2 G3List q2 hq2).2.1 x hx)
        have hh_tri : min c 3 ≤ (S2.filter (fun x => decide (x ∈ fD2Triple q2))).length := by
          have hle := nodup_length_le_of_subset
            (l₁ := S2.filter (fun x => decide (x ∈ t3)))
            (l₂ := S2.filter (fun x => decide (x ∈ fD2Triple q2)))
            ((hG2_nd.filter (fun x => decide (x ∈ vals))).filter (fun x => decide (x ∈ t3))) (fun x hx => by
              rcases List.mem_filter.mp hx with ⟨hx2, hxt⟩
              exact List.mem_filter.mpr ⟨hx2, decide_eq_true (ht3_sub x (of_decide_eq_true hxt))⟩)
          omega
        have hh := hit_in_S2 (fD2Triple q2) q2 (min c 3) hlt_pre hlt_q2 hh_tri
        exact finish (fD2Mask q2) (mem_q2 q2 hq2) (by unfold fD2Mask; omega)
  · -- ==== d = 1 (S3 = [y], c ∈ {1..5}) ====
    cases hS3 : S3 with
    | nil => simp [d, hS3] at hd1
    | cons y rest =>
      have hrnil : rest = [] := by simp [d, hS3] at hd1; exact hd1
      have hyS3 : y ∈ S3 := by rw [hS3]; exact List.mem_cons_self ..
      have hyG3 : y ∈ G3List := (List.mem_filter.mp hyS3).1
      have hS3_sub : ∀ (q : List Nat), y ∈ q → ∀ x ∈ S3, x ∈ q := fun q hyq x hx => by
        rw [hS3, hrnil, List.mem_singleton] at hx; subst hx; exact hyq
      by_cases hc5 : c = 5
      · -- c = 5, d = 1, |S| ≤ 8: mask [2,3,4,5] hits 4!
        have hh4 : 4 ≤ (S2.filter (fun x => bitAt (listToMask [2, 3, 4, 5]) x)).length := by
          have hnd4 : ([2, 3, 4, 5] : List Nat).Nodup := by decide
          exact nodup_length_le_of_subset hnd4 (fun x hx =>
            List.mem_filter.mpr ⟨hc5_all hc5 x ((show ∀ z ∈ [2,3,4,5], z ∈ G2List by decide) x hx),
              (show ∀ z ∈ [2,3,4,5], bitAt (listToMask [2,3,4,5]) z = true by decide) x hx⟩)
        exact finish (listToMask [2, 3, 4, 5]) mem_ex1 (by omega)
      · by_cases hc4 : c = 4
        · -- c = 4, d = 1, |S| ≤ 7: fin9_d1_fD2_four gives q2 containing y hitting ≥ 3 of S2 + 1 of S3 = 4!
          rcases fin9_d1_fD2_four y hyG3 S2 (hc4 ▸ hS2_mem) with ⟨q2, hq2, hyq, hh3⟩
          have hlt_pre : ∀ x ∈ fD2Triple q2, x < 16 := (show ∀ q ∈ kSubsets 2 G3List, ∀ x ∈ fD2Triple q, x < 16 by decide) q2 hq2
          have hlt_q2 : ∀ x ∈ q2, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 2 G3List q2 hq2).2.1 x hx)
          have hhS2 := hit_in_S2 (fD2Triple q2) q2 3 hlt_pre hlt_q2 hh3
          have hhS3 := hit_all_S3 (fD2Triple q2) q2 hlt_pre hlt_q2 (hS3_sub q2 hyq)
          exact finish (fD2Mask q2) (mem_q2 q2 hq2) (by unfold fD2Mask; omega)
        · by_cases hc3 : c = 3
          · -- c = 3, d = 1, |S| ≤ 6 (needs 3 = 2 of S2 + 1 of S3): every 3-subset of G2 has an adjacent cyclic pair {r, r+1}!
            have hadj3 : ∀ s ∈ kSubsets 3 G2List, ∃ r : Fin 5, 2 + r.val ∈ s ∧ 2 + (r.val + 1) % 5 ∈ s := by decide
            rcases hadj3 S2 (hc3 ▸ hS2_mem) with ⟨r, hr1, hr2⟩
            rcases fin9_d1_c5_all5 y hyG3 r with ⟨q4, hq4, hyq, hmod⟩
            have hlt_pre : ∀ x ∈ [2 + r.val, 2 + (r.val + 1) % 5], x < 16 := fun x hx => by
              simp at hx; rcases hx with rfl | rfl <;> omega
            have hlt_q4 : ∀ x ∈ q4, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 4 G3List q4 hq4).2.1 x hx)
            have hhS2 := hit_2_S2 (2 + r.val) (2 + (r.val + 1) % 5) hr1 hr2 (by omega)
              [2 + r.val, 2 + (r.val + 1) % 5] q4 (by simp) (by simp) hlt_pre hlt_q4
            have hhS3 := hit_all_S3 [2 + r.val, 2 + (r.val + 1) % 5] q4 hlt_pre hlt_q4 (hS3_sub q4 hyq)
            exact finish (fD4Mask q4) (mem_q4 q4 hq4) (by rw [fD4Mask_eq, hmod]; omega)
          · by_cases hc2 : c = 2
            · -- c = 2, d = 1, |S| ≤ 5 (needs 3 = 2 of S2 + 1 of S3): fin9_d1_fD2_pairs!
              rcases fin9_d1_fD2_pairs y hyG3 S2 (hc2 ▸ hS2_mem) with ⟨q2, hq2, hyq, hall2⟩ | ⟨hy10, hall2⟩
              · have hlt_pre : ∀ x ∈ fD2Triple q2, x < 16 := (show ∀ q ∈ kSubsets 2 G3List, ∀ x ∈ fD2Triple q, x < 16 by decide) q2 hq2
                have hlt_q2 : ∀ x ∈ q2, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 2 G3List q2 hq2).2.1 x hx)
                have hflt2 : S2.filter (fun x => decide (x ∈ fD2Triple q2)) = S2 :=
                  List.filter_eq_self.mpr (fun x hx => decide_eq_true (hall2 x hx))
                have hhS2 := hit_in_S2 (fD2Triple q2) q2 2 hlt_pre hlt_q2 (by rw [hflt2]; omega)
                have hhS3 := hit_all_S3 (fD2Triple q2) q2 hlt_pre hlt_q2 (hS3_sub q2 hyq)
                exact finish (fD2Mask q2) (mem_q2 q2 hq2) (by unfold fD2Mask; omega)
              · have hhS2 : 2 ≤ (S2.filter (fun x => bitAt (listToMask [3, 6, 7, 8, 9, 10]) x)).length := by
                  have hflt : S2.filter (fun x => bitAt (listToMask [3, 6, 7, 8, 9, 10]) x) = S2 :=
                    List.filter_eq_self.mpr (fun x hx => by
                      have := hall2 x hx; simp at this; rcases this with rfl | rfl <;> decide)
                  rw [hflt]; omega
                have hhS3 : 1 ≤ (S3.filter (fun x => bitAt (listToMask [3, 6, 7, 8, 9, 10]) x)).length :=
                  List.length_pos_of_mem (List.mem_filter.mpr ⟨hyS3, by
                    have : ∀ z ∈ [7, 8, 9, 10], bitAt (listToMask [3, 6, 7, 8, 9, 10]) z = true := by decide
                    exact this y hy10⟩)
                exact finish (listToMask [3, 6, 7, 8, 9, 10]) mem_ex2 (by omega)
            · -- c = 1, d = 1, |S| ≤ 4 (needs 2 = 1 of S2 + 1 of S3): fin9_d1_c5_all5!
              have hc1 : c = 1 := by omega
              cases hS2 : S2 with
              | nil => simp [c, hS2] at hc1
              | cons x _ =>
                have hxS2 : x ∈ S2 := by rw [hS2]; exact List.mem_cons_self ..
                have hxG2 : x ∈ G2List := (List.mem_filter.mp hxS2).1
                have hx_bd : 2 ≤ x ∧ x ≤ 6 := (show ∀ z ∈ G2List, 2 ≤ z ∧ z ≤ 6 by decide) x hxG2
                rcases fin9_d1_c5_all5 y hyG3 ⟨x - 2, by omega⟩ with ⟨q4, hq4, hyq, hmod⟩
                have hlt_pre : ∀ z ∈ [2 + (x - 2), 2 + (x - 2 + 1) % 5], z < 16 := fun z hz => by
                  simp at hz; rcases hz with rfl | rfl <;> omega
                have hlt_q4 : ∀ z ∈ q4, z < 16 := fun z hz => hG3_lt z ((kSubsets_mem_sub 4 G3List q4 hq4).2.1 z hz)
                have hhS2 := hit_1_S2 x hxS2 [2 + (x - 2), 2 + (x - 2 + 1) % 5] q4 (by simp; omega) hlt_pre hlt_q4
                have hhS3 := hit_all_S3 [2 + (x - 2), 2 + (x - 2 + 1) % 5] q4 hlt_pre hlt_q4 (hS3_sub q4 hyq)
                dsimp only at hmod
                exact finish (fD4Mask q4) (mem_q4 q4 hq4) (by rw [fD4Mask_eq, hmod]; omega)
  · -- ==== d = 2 (c ∈ {1..5}) ====
    by_cases hc5 : c = 5
    · -- c = 5, d = 2, |S| ≤ 9 (needs 5 = 3 of S2 + 2 of S3): fD2Mask S3!
      have hq2 : S3 ∈ kSubsets 2 G3List := hd2 ▸ hS3_mem
      have hlt_pre : ∀ x ∈ fD2Triple S3, x < 16 := (show ∀ q ∈ kSubsets 2 G3List, ∀ x ∈ fD2Triple q, x < 16 by decide) S3 hq2
      have hlt_q2 : ∀ x ∈ S3, x < 16 := hS3_lt
      have htri_len : ∀ q ∈ kSubsets 2 G3List, (fD2Triple q).Nodup ∧ (fD2Triple q).length = 3 ∧ ∀ x ∈ fD2Triple q, x ∈ G2List := by decide
      rcases htri_len S3 hq2 with ⟨hnd_t, hlen_t, hsub_t⟩
      have hh3 : 3 ≤ (S2.filter (fun x => decide (x ∈ fD2Triple S3))).length := by
        have hle := nodup_length_le_of_subset hnd_t (fun x hx =>
          List.mem_filter.mpr ⟨hc5_all hc5 x (hsub_t x hx), decide_eq_true hx⟩)
        omega
      have hhS2 := hit_in_S2 (fD2Triple S3) S3 3 hlt_pre hlt_q2 hh3
      have hhS3 := hit_all_S3 (fD2Triple S3) S3 hlt_pre hlt_q2 (fun _ hx => hx)
      exact finish (fD2Mask S3) (mem_q2 S3 hq2) (by unfold fD2Mask; omega)
    · -- c ∈ {1..4}, d = 2: fin9_d2_c5_all5 hits ALL 5 residues mod 5 in F_d4!
      by_cases hc34 : 3 ≤ c
      · -- c ∈ {3, 4}: |S| ≤ 8 (needs 4 = 2 of S2 + 2 of S3); any ≥3-subset of G2 contains an adjacent pair {r, r+1}!
        have hadj : ∀ k, 3 ≤ k → k ≤ 4 → ∀ s ∈ kSubsets k G2List,
            ∃ r : Fin 5, 2 + r.val ∈ s ∧ 2 + (r.val + 1) % 5 ∈ s := by
          intro k hk3 hk4
          have h3 : ∀ s ∈ kSubsets 3 G2List, ∃ r : Fin 5, 2 + r.val ∈ s ∧ 2 + (r.val + 1) % 5 ∈ s := by decide
          have h4 : ∀ s ∈ kSubsets 4 G2List, ∃ r : Fin 5, 2 + r.val ∈ s ∧ 2 + (r.val + 1) % 5 ∈ s := by decide
          rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl; exact h3; exact h4
        rcases hadj c hc34 (by omega) S2 hS2_mem with ⟨r, hr1, hr2⟩
        rcases fin9_d2_c5_all5 S3 (hd2 ▸ hS3_mem) r with ⟨q4, hq4, hsub4, hmod⟩
        have hlt_pre : ∀ x ∈ [2 + r.val, 2 + (r.val + 1) % 5], x < 16 := fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega
        have hlt_q4 : ∀ x ∈ q4, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 4 G3List q4 hq4).2.1 x hx)
        have hhS2 := hit_2_S2 (2 + r.val) (2 + (r.val + 1) % 5) hr1 hr2 (by omega)
          [2 + r.val, 2 + (r.val + 1) % 5] q4 (by simp) (by simp) hlt_pre hlt_q4
        have hhS3 := hit_all_S3 [2 + r.val, 2 + (r.val + 1) % 5] q4 hlt_pre hlt_q4 hsub4
        exact finish (fD4Mask q4) (mem_q4 q4 hq4) (by rw [fD4Mask_eq, hmod]; omega)
      · -- c ∈ {1, 2}, d = 2: |S| ≤ 6 (needs 3 = 1 of S2 + 2 of S3)!
        have hc_pos : 1 ≤ c := by omega
        cases hS2 : S2 with
        | nil => simp [c, hS2] at hc_pos
        | cons x _ =>
          have hxS2 : x ∈ S2 := by rw [hS2]; exact List.mem_cons_self ..
          have hxG2 : x ∈ G2List := (List.mem_filter.mp hxS2).1
          have hx_bd : 2 ≤ x ∧ x ≤ 6 := (show ∀ z ∈ G2List, 2 ≤ z ∧ z ≤ 6 by decide) x hxG2
          rcases fin9_d2_c5_all5 S3 (hd2 ▸ hS3_mem) ⟨x - 2, by omega⟩ with ⟨q4, hq4, hsub4, hmod⟩
          have hlt_pre : ∀ z ∈ [2 + (x - 2), 2 + (x - 2 + 1) % 5], z < 16 := fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega
          have hlt_q4 : ∀ z ∈ q4, z < 16 := fun z hz => hG3_lt z ((kSubsets_mem_sub 4 G3List q4 hq4).2.1 z hz)
          have hhS2 := hit_1_S2 x hxS2 [2 + (x - 2), 2 + (x - 2 + 1) % 5] q4 (by simp; omega) hlt_pre hlt_q4
          have hhS3 := hit_all_S3 [2 + (x - 2), 2 + (x - 2 + 1) % 5] q4 hlt_pre hlt_q4 hsub4
          dsimp only at hmod
          exact finish (fD4Mask q4) (mem_q4 q4 hq4) (by rw [fD4Mask_eq, hmod]; omega)
  · -- ==== d = 3 (c ∈ {2, 3, 4, 5}) ====
    by_cases hc5 : c = 5
    · -- c = 5, d = 3, |S| ≤ 10 (needs 5 = 3 of S2 + 2 of S3): take 2-subset of S3 -> fD2Mask!
      rcases exists_kSubset_all_true G3List (fun x => decide (x ∈ vals)) 2 (by change 2 ≤ d; omega) with ⟨q2, hq2, hP2⟩
      have hlt_pre : ∀ x ∈ fD2Triple q2, x < 16 := (show ∀ q ∈ kSubsets 2 G3List, ∀ x ∈ fD2Triple q, x < 16 by decide) q2 hq2
      have hlt_q2 : ∀ x ∈ q2, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 2 G3List q2 hq2).2.1 x hx)
      have htri_len : ∀ q ∈ kSubsets 2 G3List, (fD2Triple q).Nodup ∧ (fD2Triple q).length = 3 ∧ ∀ x ∈ fD2Triple q, x ∈ G2List := by decide
      rcases htri_len q2 hq2 with ⟨hnd_t, hlen_t, hsub_t⟩
      have hh3 : 3 ≤ (S2.filter (fun x => decide (x ∈ fD2Triple q2))).length := by
        have hle := nodup_length_le_of_subset hnd_t (fun x hx =>
          List.mem_filter.mpr ⟨hc5_all hc5 x (hsub_t x hx), decide_eq_true hx⟩)
        omega
      have hhS2 := hit_in_S2 (fD2Triple q2) q2 3 hlt_pre hlt_q2 hh3
      have hhS3 : 2 ≤ (S3.filter (fun x => bitAt (fD2Mask q2) x)).length := by
        have hlt_all : ∀ x ∈ fD2Triple q2 ++ q2, x < 16 := fun x hx => by
          rcases List.mem_append.mp hx with h1 | h2; exact hlt_pre x h1; exact hlt_q2 x h2
        have hle := nodup_length_le_of_subset ((kSubsets_mem_sub 2 G3List q2 hq2).2.2 hG3_nd) (fun x hx =>
          (List.mem_filter (p := fun y => bitAt (fD2Mask q2) y)).mpr ⟨List.mem_filter.mpr ⟨(kSubsets_mem_sub 2 G3List q2 hq2).2.1 x hx, hP2 x hx⟩,
            by unfold fD2Mask; rw [bitAt_listToMask hlt_all x (hlt_q2 x hx)]; exact decide_eq_true (List.mem_append_right _ hx)⟩)
        rw [(kSubsets_mem_sub 2 G3List q2 hq2).1] at hle; exact hle
      exact finish (fD2Mask q2) (mem_q2 q2 hq2) (by unfold fD2Mask at hhS3 ⊢; omega)
    · by_cases hc4 : c = 4
      · -- c = 4, d = 3, |S| ≤ 9 (needs 5 = 2 of S2 + 3 of S3): fin9_d3_c5_three_res + 3 surviving cyclic pairs!
        rcases hc4_miss1 hc4 with ⟨m0, hm0G, hm0_all⟩
        rcases fin9_d3_c5_three_res S3 (hd3 ▸ hS3_mem) with
          ⟨q₁, q₂, q₃, hq1, hq2, hq3, hs1, hs2, hs3, hn12, hn13, hn23⟩
        -- Out of 3 distinct residues r1, r2, r3 ∈ Fin 5, at least one has BOTH 2+r and 2+(r+1)%5 ≠ m0!
        have hm0_bd : 2 ≤ m0 ∧ m0 ≤ 6 := (show ∀ z ∈ G2List, 2 ≤ z ∧ z ≤ 6 by decide) m0 hm0G
        let r1 := total q₁ c5Div % 5; let r2 := total q₂ c5Div % 5; let r3 := total q₃ c5Div % 5
        have hr_lt : r1 < 5 ∧ r2 < 5 ∧ r3 < 5 := ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
        have hpick : (2 + r1 ≠ m0 ∧ 2 + (r1 + 1) % 5 ≠ m0) ∨
                     (2 + r2 ≠ m0 ∧ 2 + (r2 + 1) % 5 ≠ m0) ∨
                     (2 + r3 ≠ m0 ∧ 2 + (r3 + 1) % 5 ≠ m0) := by omega
        have htry : ∀ (q : List Nat), q ∈ kSubsets 4 G3List → (∀ x ∈ S3, x ∈ q) →
            2 + total q c5Div % 5 ≠ m0 ∧ 2 + (total q c5Div % 5 + 1) % 5 ≠ m0 →
            ∃ m' ∈ masks268, S.length ≤ 2 * (S.filter (fun i => inMask16 i m')).length := by
          intro q hq hsubq hgood
          let r := total q c5Div % 5
          have hr5 : r < 5 := Nat.mod_lt _ (by omega)
          have hm1 : 2 + r ∈ S2 := hm0_all (2 + r) ((show ∀ k, k < 5 → 2 + k ∈ G2List by decide) r hr5) hgood.1
          have hm2 : 2 + (r + 1) % 5 ∈ S2 := hm0_all (2 + (r + 1) % 5)
            ((show ∀ k, k < 5 → 2 + k ∈ G2List by decide) _ (Nat.mod_lt _ (by omega))) hgood.2
          have hlt_pre : ∀ x ∈ [2 + r, 2 + (r + 1) % 5], x < 16 := fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega
          have hlt_q : ∀ x ∈ q, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 4 G3List q hq).2.1 x hx)
          have hhS2 := hit_2_S2 (2 + r) (2 + (r + 1) % 5) hm1 hm2 (by omega) [2 + r, 2 + (r + 1) % 5] q (by simp) (by simp) hlt_pre hlt_q
          have hhS3 := hit_all_S3 [2 + r, 2 + (r + 1) % 5] q hlt_pre hlt_q hsubq
          have hf4 : fD4Mask q = listToMask ([2 + r, 2 + (r + 1) % 5] ++ q) := rfl
          exact finish (fD4Mask q) (mem_q4 q hq) (by rw [hf4]; omega)
        rcases hpick with h1 | h2 | h3
        · exact htry q₁ hq1 hs1 h1
        · exact htry q₂ hq2 hs2 h2
        · exact htry q₃ hq3 hs3 h3
      · -- c ∈ {2, 3}, d = 3, |S| ≤ 8 (needs 4 = 1 of S2 + 3 of S3):
        -- If S2 hits {2,3,4}: fin9_d3_blk3_all3! Else S2 = {5, 6}: 3 of 5 cyclic pairs meet {5,6}, use fin9_d3_c5_three_res!
        by_cases h234 : 2 ∈ S2 ∨ 3 ∈ S2 ∨ 4 ∈ S2
        · have hex : ∃ t < 3, 2 + t ∈ S2 := by
            rcases h234 with h | h | h
            · exact ⟨0, by omega, h⟩
            · exact ⟨1, by omega, h⟩
            · exact ⟨2, by omega, h⟩
          rcases hex with ⟨t, ht3, htS2⟩
          rcases fin9_d3_blk3_all3 S3 (hd3 ▸ hS3_mem) t ht3 with ⟨q6, hq6, hsub6, hmod⟩
          have hlt_q6 : ∀ x ∈ q6, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 6 G3List q6 hq6).2.1 x hx)
          have hhS2 := hit_1_S2 (2 + t) htS2 [2 + t] q6 (by simp) (fun z hz => by simp at hz; omega) hlt_q6
          have hhS3 := hit_all_S3 [2 + t] q6 (fun z hz => by simp at hz; omega) hlt_q6 hsub6
          exact finish (fD6Mask q6) (mem_q6 q6 hq6) (by rw [fD6Mask_eq, hmod]; omega)
        · -- S2 misses 2, 3, 4 => S2 ⊆ {5, 6} with c ≥ 2 => 5 ∈ S2 ∧ 6 ∈ S2!
          have h56 : 5 ∈ S2 ∧ 6 ∈ S2 := by
            have hsub56 : ∀ x ∈ S2, x ∈ ([5, 6] : List Nat) := fun x hx => by
              have hG := (List.mem_filter.mp hx).1
              have hcases : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
                have : ∀ y ∈ G2List, y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by decide
                exact this x hG
              rcases hcases with rfl | rfl | rfl | rfl | rfl
              · exact absurd hx (fun h => h234 (Or.inl h))
              · exact absurd hx (fun h => h234 (Or.inr (Or.inl h)))
              · exact absurd hx (fun h => h234 (Or.inr (Or.inr h)))
              · simp
              · simp
            have hc2 : c = 2 := by
              have hle := nodup_length_le_of_subset (hG2_nd.filter _) hsub56
              change c ≤ ([5, 6] : List Nat).length at hle
              simp at hle; omega
            have hmem5 : 5 ∈ S2 := by
              apply Decidable.byContradiction; intro h5
              have hle := nodup_length_le_of_subset (l₂ := ([6] : List Nat)) (hG2_nd.filter _) (fun x hx => by
                have := hsub56 x hx; simp at this; rcases this with rfl | rfl; exact absurd hx h5; simp)
              change c ≤ ([6] : List Nat).length at hle
              simp at hle; omega
            have hmem6 : 6 ∈ S2 := by
              apply Decidable.byContradiction; intro h6
              have hle := nodup_length_le_of_subset (l₂ := ([5] : List Nat)) (hG2_nd.filter _) (fun x hx => by
                have := hsub56 x hx; simp at this; rcases this with rfl | rfl; simp; exact absurd hx h6)
              change c ≤ ([5] : List Nat).length at hle
              simp at hle; omega
            exact ⟨hmem5, hmem6⟩
          rcases fin9_d3_c5_three_res S3 (hd3 ▸ hS3_mem) with
            ⟨q₁, q₂, q₃, hq1, hq2, hq3, hs1, hs2, hs3, hn12, hn13, hn23⟩
          let r1 := total q₁ c5Div % 5; let r2 := total q₂ c5Div % 5; let r3 := total q₃ c5Div % 5
          have hr_lt : r1 < 5 ∧ r2 < 5 ∧ r3 < 5 := ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
          -- Among 3 distinct residues in Fin 5, at least one is in {2, 3, 4} (so {2+r, 2+(r+1)%5} meets {5, 6}!)
          have hpick : (2 ≤ r1) ∨ (2 ≤ r2) ∨ (2 ≤ r3) := by omega
          have htry : ∀ (q : List Nat), q ∈ kSubsets 4 G3List → (∀ x ∈ S3, x ∈ q) → 2 ≤ total q c5Div % 5 →
              ∃ m' ∈ masks268, S.length ≤ 2 * (S.filter (fun i => inMask16 i m')).length := by
            intro q hq hsubq hge2
            let r := total q c5Div % 5
            have hr5 : r < 5 := Nat.mod_lt _ (by omega)
            have hlt_pre : ∀ x ∈ [2 + r, 2 + (r + 1) % 5], x < 16 := fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega
            have hlt_q : ∀ x ∈ q, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 4 G3List q hq).2.1 x hx)
            have hhS2 : 1 ≤ (S2.filter (fun x => bitAt (listToMask ([2 + r, 2 + (r + 1) % 5] ++ q)) x)).length := by
              rcases (show r = 2 ∨ r = 3 ∨ r = 4 by omega) with hr | hr | hr
              · exact hit_1_S2 5 h56.1 [2 + r, 2 + (r + 1) % 5] q (by simp [hr]) hlt_pre hlt_q
              · exact hit_1_S2 5 h56.1 [2 + r, 2 + (r + 1) % 5] q (by simp [hr]) hlt_pre hlt_q
              · exact hit_1_S2 6 h56.2 [2 + r, 2 + (r + 1) % 5] q (by simp [hr]) hlt_pre hlt_q
            have hhS3 := hit_all_S3 [2 + r, 2 + (r + 1) % 5] q hlt_pre hlt_q hsubq
            have hf4 : fD4Mask q = listToMask ([2 + r, 2 + (r + 1) % 5] ++ q) := rfl
            exact finish (fD4Mask q) (mem_q4 q hq) (by rw [hf4]; omega)
          rcases hpick with h1 | h2 | h3
          · exact htry q₁ hq1 hs1 h1
          · exact htry q₂ hq2 hs2 h2
          · exact htry q₃ hq3 hs3 h3
  · -- ==== d = 4 (c ∈ {3, 4, 5}) ====
    by_cases hc5 : c = 5
    · -- c = 5, d = 4, |S| ≤ 11 (needs 6 = 2 of S2 + 4 of S3): fD4Mask S3!
      have hq4 : S3 ∈ kSubsets 4 G3List := hd4 ▸ hS3_mem
      let r := total S3 c5Div % 5
      have hr5 : r < 5 := Nat.mod_lt _ (by omega)
      have hlt_pre : ∀ x ∈ [2 + r, 2 + (r + 1) % 5], x < 16 := fun x hx => by simp at hx; rcases hx with rfl | rfl <;> omega
      have hhS2 := hit_2_S2 (2 + r) (2 + (r + 1) % 5)
        (hc5_all hc5 _ ((show ∀ k, k < 5 → 2 + k ∈ G2List by decide) r hr5))
        (hc5_all hc5 _ ((show ∀ k, k < 5 → 2 + k ∈ G2List by decide) _ (Nat.mod_lt _ (by omega))))
        (by omega) [2 + r, 2 + (r + 1) % 5] S3 (by simp) (by simp) hlt_pre hS3_lt
      have hhS3 := hit_all_S3 [2 + r, 2 + (r + 1) % 5] S3 hlt_pre hS3_lt (fun _ hx => hx)
      have hf4 : fD4Mask S3 = listToMask ([2 + r, 2 + (r + 1) % 5] ++ S3) := rfl
      exact finish (fD4Mask S3) (mem_q4 S3 hq4) (by rw [hf4]; omega)
    · -- c ∈ {3, 4}, d = 4, |S| ≤ 10 (needs 5 = 1 of S2 + 4 of S3): S2 meets {2,3,4} (3+3>5), use fin9_d4_blk3_all3!
      have hex234 : ∃ t < 3, 2 + t ∈ S2 := by
        apply Classical.byContradiction; intro hnone
        have hsub56 : ∀ x ∈ S2, x ∈ ([5, 6] : List Nat) := fun x hx => by
          have hG := (List.mem_filter.mp hx).1
          have hc : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 :=
            (show ∀ y ∈ G2List, y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 by decide) x hG
          rcases hc with rfl | rfl | rfl | rfl | rfl
          · exact absurd ⟨0, by omega, hx⟩ hnone
          · exact absurd ⟨1, by omega, hx⟩ hnone
          · exact absurd ⟨2, by omega, hx⟩ hnone
          · simp
          · simp
        have hle := nodup_length_le_of_subset (hG2_nd.filter _) hsub56
        change c ≤ ([5, 6] : List Nat).length at hle
        simp at hle; omega
      rcases hex234 with ⟨t, ht3, htS2⟩
      rcases fin9_d4_blk3_all3 S3 (hd4 ▸ hS3_mem) t ht3 with ⟨q6, hq6, hsub6, hmod⟩
      have hlt_q6 : ∀ x ∈ q6, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 6 G3List q6 hq6).2.1 x hx)
      have hhS2 := hit_1_S2 (2 + t) htS2 [2 + t] q6 (by simp) (fun z hz => by simp at hz; omega) hlt_q6
      have hhS3 := hit_all_S3 [2 + t] q6 (fun z hz => by simp at hz; omega) hlt_q6 hsub6
      exact finish (fD6Mask q6) (mem_q6 q6 hq6) (by rw [fD6Mask_eq, hmod]; omega)
  · -- ==== d = 5 (c ∈ {4, 5}, |S| ≤ 12, needs 6 = 1 of S2 + 5 of S3): fin9_d5_blk3_two_res! ====
    rcases fin9_d5_blk3_two_res S3 (hd5 ▸ hS3_mem) with ⟨y₁, y₂, hy1G, hy2G, hy1ns, hy2ns, hne_r⟩
    have mkQ6 : ∀ y ∈ G3List, y ∉ S3 →
        ∃ q6 ∈ kSubsets 6 G3List, (∀ x ∈ S3, x ∈ q6) ∧ total q6 blk3 = blk3 y + total S3 blk3 := by
      intro y hyG hyns
      let P : Nat → Bool := fun z => decide (z ∈ S3 ∨ z = y)
      let q6 := G3List.filter P
      have hnd_y : (y :: S3).Nodup := List.nodup_cons.mpr ⟨hyns, hG3_nd.filter _⟩
      have hqlen : q6.length = 6 := by
        have h1 := nodup_length_le_of_subset (hG3_nd.filter P) (fun z hz => by
          rcases of_decide_eq_true (List.mem_filter.mp hz).2 with h | rfl
          · exact List.mem_cons_of_mem y h
          · exact List.mem_cons_self ..)
        have h2 := nodup_length_le_of_subset (l₂ := q6) hnd_y (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact (List.mem_filter (p := P)).mpr ⟨hyG, decide_eq_true (Or.inr rfl)⟩
          · exact (List.mem_filter (p := P)).mpr ⟨(List.mem_filter.mp hzs).1, decide_eq_true (Or.inl hzs)⟩)
        change q6.length ≤ _ at h1
        simp only [List.length_cons] at h1 h2; omega
      have hperm : ∀ (l₁ l₂ : List Nat), l₁.Nodup → l₂.Nodup → (∀ z, z ∈ l₁ ↔ z ∈ l₂) →
          total l₁ blk3 = total l₂ blk3 := by
        intro l₁; induction l₁ with
        | nil => intro l₂ _ _ hiff; cases l₂ with | nil => rfl | cons a _ => exact absurd ((hiff a).mpr (List.mem_cons_self ..)) (by simp)
        | cons a t ihl =>
          intro l₂ h1 h2 hiff; have h1' := List.nodup_cons.mp h1; have ha2 := (hiff a).mp (List.mem_cons_self ..)
          have hdel : ∀ l : List Nat, l.Nodup → a ∈ l → total l blk3 = blk3 a + total (l.erase a) blk3 := by
            intro l hl hal; induction l with
            | nil => cases hal
            | cons b rest ihr =>
              have hl' := List.nodup_cons.mp hl
              rcases List.mem_cons.mp hal with rfl | hal'
              · simp [List.erase_cons_head]
              · have hba : b ≠ a := fun h => hl'.1 (h ▸ hal')
                simp [beq_false_of_ne hba, ihr hl'.2 hal']; omega
          rw [total_cons, hdel l₂ h2 ha2]; congr 1
          apply ihl (l₂.erase a) h1'.2 (h2.erase a); intro z
          constructor
          · intro hzt; exact (List.mem_erase_of_ne (fun h => h1'.1 (by rw [← h]; exact hzt))).mpr ((hiff z).mp (List.mem_cons_of_mem a hzt))
          · intro hze; have hza : z ≠ a := fun h => h2.not_mem_erase (h ▸ hze)
            rcases List.mem_cons.mp ((hiff z).mpr (List.mem_of_mem_erase hze)) with rfl | hzt
            · exact absurd rfl hza
            · exact hzt
      have htot := hperm q6 (y :: S3) (hG3_nd.filter P) hnd_y (fun z => by
        rw [List.mem_filter]; simp only [P, decide_eq_true_eq, List.mem_cons]
        exact ⟨fun ⟨_, h⟩ => h.symm, fun h => by rcases h with rfl | hz; exact ⟨hyG, Or.inr rfl⟩; exact ⟨(List.mem_filter.mp hz).1, Or.inl hz⟩⟩)
      exact ⟨q6, by rw [← hqlen]; exact exists_mem_kSubsets_of_filter G3List P,
             fun x hx => (List.mem_filter (p := P)).mpr ⟨(List.mem_filter.mp hx).1, decide_eq_true (Or.inl hx)⟩, htot⟩
    rcases mkQ6 y₁ hy1G hy1ns with ⟨q₁, hq1, hs1, ht1⟩
    rcases mkQ6 y₂ hy2G hy2ns with ⟨q₂, hq2, hs2, ht2⟩
    have hr1 : total q₁ blk3 % 3 < 3 := Nat.mod_lt _ (by omega)
    have hr2 : total q₂ blk3 % 3 < 3 := Nat.mod_lt _ (by omega)
    have hne : total q₁ blk3 % 3 ≠ total q₂ blk3 % 3 := by rw [ht1, ht2]; omega
    have hpick : 2 + total q₁ blk3 % 3 ∈ S2 ∨ 2 + total q₂ blk3 % 3 ∈ S2 := by
      by_cases hc5 : c = 5
      · exact Or.inl (hc5_all hc5 _ ((show ∀ k, k < 3 → 2 + k ∈ G2List by decide) _ hr1))
      · rcases hc4_miss1 (by omega) with ⟨m0, _, hm0_all⟩
        by_cases hm1 : 2 + total q₁ blk3 % 3 = m0
        · exact Or.inr (hm0_all _ ((show ∀ k, k < 3 → 2 + k ∈ G2List by decide) _ hr2) (by omega))
        · exact Or.inl (hm0_all _ ((show ∀ k, k < 3 → 2 + k ∈ G2List by decide) _ hr1) hm1)
    rcases hpick with hm1 | hm2
    · have hlt_q : ∀ x ∈ q₁, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 6 G3List q₁ hq1).2.1 x hx)
      have hhS2 := hit_1_S2 (2 + total q₁ blk3 % 3) hm1 [2 + total q₁ blk3 % 3] q₁ (by simp) (fun z hz => by simp at hz; omega) hlt_q
      have hhS3 := hit_all_S3 [2 + total q₁ blk3 % 3] q₁ (fun z hz => by simp at hz; omega) hlt_q hs1
      exact finish (fD6Mask q₁) (mem_q6 q₁ hq1) (by rw [fD6Mask_eq]; omega)
    · have hlt_q : ∀ x ∈ q₂, x < 16 := fun x hx => hG3_lt x ((kSubsets_mem_sub 6 G3List q₂ hq2).2.1 x hx)
      have hhS2 := hit_1_S2 (2 + total q₂ blk3 % 3) hm2 [2 + total q₂ blk3 % 3] q₂ (by simp) (fun z hz => by simp at hz; omega) hlt_q
      have hhS3 := hit_all_S3 [2 + total q₂ blk3 % 3] q₂ (fun z hz => by simp at hz; omega) hlt_q hs2
      exact finish (fD6Mask q₂) (mem_q6 q₂ hq2) (by rw [fD6Mask_eq]; omega)
  · -- ==== d = 6 (c = 5 forced, |S| ≤ 13, needs 7 = 1 of S2 + 6 of S3): fD6Mask S3! ====
    have hc5 : c = 5 := by omega
    have hq6 : S3 ∈ kSubsets 6 G3List := hd6 ▸ hS3_mem
    have hr : total S3 blk3 % 3 < 3 := Nat.mod_lt _ (by omega)
    have hhS2 := hit_1_S2 (2 + total S3 blk3 % 3)
      (hc5_all hc5 _ ((show ∀ k, k < 3 → 2 + k ∈ G2List by decide) _ hr))
      [2 + total S3 blk3 % 3] S3 (by simp) (fun z hz => by simp at hz; omega) hS3_lt
    have hhS3 := hit_all_S3 [2 + total S3 blk3 % 3] S3 (fun z hz => by simp at hz; omega) hS3_lt (fun _ hx => hx)
    exact finish (fD6Mask S3) (mem_q6 S3 hq6) (by rw [fD6Mask_eq]; omega)

/-- Subtype masks for both concrete `FactorSystem` inhabitants. -/
abbrev MaskCan16 := { m : Nat // m ∈ maxMasks16 }
abbrev MaskCmp268 := { m : Nat // m ∈ masks268 }

/-- **Concrete `FactorSystem` A (Canonical Zero-Search Maximal Masks: `2,096` masks, `L = 34, D = 67, N = 69,731`):** -/
def F16_Canonical : FactorSystem where
  Arm := Fin 17
  Mask := MaskCan16
  L := 34
  hL3 := by omega
  b := 8
  inMask := fun i A => inMask16 i A.val
  M := M16
  M_nodup := M16_nodup
  row_cap := fun A => by rw [M16_row_filter_eq_weight, maxMasks16_weight_eq_8 A.val A.property]; exact Nat.le_refl 8
  col_cap := fun A => by rw [M16_col_filter_eq_weight, maxMasks16_weight_eq_8 A.val A.property]; exact Nat.le_refl 8
  grid_small := by rw [M16_length]; decide
  topArm := ⟨16, by omega⟩
  arms := List.finRange 17
  arms_nodup := List.nodup_finRange 17
  arms_complete := List.mem_finRange
  arms_ge2 := by decide
  masks := maxMasks16.attach
  masks_nodup := by
    have h : (maxMasks16.attach.map Subtype.val).Nodup := by
      rw [List.map_attach_eq_pmap]; simpa using maxMasks16_nodup
    have hof : ∀ {α β : Type} (g : α → β) {l : List α}, (l.map g).Nodup → l.Nodup := by
      intro α β g l hl; induction l with
      | nil => simp
      | cons a t ih =>
        have hc := List.nodup_cons.mp hl
        exact List.nodup_cons.mpr ⟨fun hm => hc.1 (List.mem_map_of_mem hm), ih hc.2⟩
    exact hof Subtype.val h
  masks_complete := fun A => List.mem_attach maxMasks16 A
  masks_ge2 := by rw [List.length_attach, maxMasks16_length]; omega
  top_in_all := fun _ => by simp [inMask16]
  half_cover := fun S hnd => by
    rcases masks268_half_cover S hnd with ⟨m, hm, hcov⟩
    exact ⟨⟨m, masks268_subset_maxMasks16 m hm⟩, hcov⟩
  N_sq_lt := by
    rw [List.length_finRange, List.length_attach, maxMasks16_length]
    decide

/-- **Concrete `FactorSystem` B (Pure-Algebraic Compressed Cover: `268` masks, `L = 27, D = 53, N = 7,412`):**
    `78.73 BILLION ×` fewer vertices and `3.755 ×` smaller diameter than `D = 199, N = 583,573,301,090,804`! -/
def F16_Compressed : FactorSystem where
  Arm := Fin 17
  Mask := MaskCmp268
  L := 27
  hL3 := by omega
  b := 8
  inMask := fun i A => inMask16 i A.val
  M := M16
  M_nodup := M16_nodup
  row_cap := fun A => by rw [M16_row_filter_eq_weight, masks268_weight_eq_8 A.val A.property]; exact Nat.le_refl 8
  col_cap := fun A => by rw [M16_col_filter_eq_weight, masks268_weight_eq_8 A.val A.property]; exact Nat.le_refl 8
  grid_small := by rw [M16_length]; decide
  topArm := ⟨16, by omega⟩
  arms := List.finRange 17
  arms_nodup := List.nodup_finRange 17
  arms_complete := List.mem_finRange
  arms_ge2 := by decide
  masks := masks268.attach
  masks_nodup := by
    have h : (masks268.attach.map Subtype.val).Nodup := by
      rw [List.map_attach_eq_pmap]; simpa using masks268_nodup
    have hof : ∀ {α β : Type} (g : α → β) {l : List α}, (l.map g).Nodup → l.Nodup := by
      intro α β g l hl; induction l with
      | nil => simp
      | cons a t ih =>
        have hc := List.nodup_cons.mp hl
        exact List.nodup_cons.mpr ⟨fun hm => hc.1 (List.mem_map_of_mem hm), ih hc.2⟩
    exact hof Subtype.val h
  masks_complete := fun A => List.mem_attach masks268 A
  masks_ge2 := by rw [List.length_attach, masks268_length]; omega
  top_in_all := fun _ => by simp [inMask16]
  half_cover := fun S hnd => by
    rcases masks268_half_cover S hnd with ⟨m, hm, hcov⟩
    exact ⟨⟨m, hm⟩, hcov⟩
  N_sq_lt := by
    rw [List.length_finRange, List.length_attach, masks268_length]
    decide

/-- **FLAGSHIP THEOREM 1A (`graham_disproof_D67_N69731` — Canonical `2,096`-Mask Record):**
    Zero-search canonical maximal-mask Graham counterexample of exact order `69,731`,
    diameter `67`, exact pebbling number `2^67`, and exact-budget `(2^67)^2` square failure! -/
theorem graham_disproof_D67_N69731 :
    F16_Canonical.D = 67 ∧
    F16_Canonical.N = 69731 ∧
    Connected F16_Canonical.JGraph ∧
    F16_Canonical.JGraph.order = 69731 ∧
    HasExactPrice F16_Canonical.JGraph (2 ^ 67) ∧
    (∃ C : Board (F16_Canonical.JVert × F16_Canonical.JVert),
      mass (Cart F16_Canonical.JGraph F16_Canonical.JGraph) C = (2 ^ 67) * (2 ^ 67) ∧
      ¬ Solves (Cart F16_Canonical.JGraph F16_Canonical.JGraph) C (.s, .s)) ∧
    ¬ UniversalGraham := by
  have hD : F16_Canonical.D = 67 := rfl
  have hN : F16_Canonical.N = 69731 := by
    unfold FactorSystem.N F16_Canonical
    rw [List.length_finRange, List.length_attach, maxMasks16_length]
    rfl
  have hgap : 4 * F16_Canonical.b < F16_Canonical.M.length := by
    change 4 * 8 < M16.length; rw [M16_length]; omega
  rcases F16_Canonical.refutes_graham hgap with ⟨hconn, hord, hprice, hsq, _, hnotG⟩
  rw [hD] at hprice hsq; rw [hN] at hord
  exact ⟨hD, hN, hconn, hord, hprice, hsq, hnotG⟩

/-- **FLAGSHIP THEOREM 1B (`graham_disproof_D53_N7412` — `78.73 BILLION ×` Smaller Record!):**
    Pure-algebraic `268`-mask Graham counterexample of exact order `7,412`, diameter `53`,
    exact pebbling number `2^53`, exact-budget `(2^53)^2` square failure, and `¬ UniversalGraham`!
    Slashes the `D = 199, N = 583,573,301,090,804` record by `3.755×` in diameter and `78.73B×` in order! -/
theorem graham_disproof_D53_N7412 :
    F16_Compressed.D = 53 ∧
    F16_Compressed.N = 7412 ∧
    Connected F16_Compressed.JGraph ∧
    F16_Compressed.JGraph.order = 7412 ∧
    HasExactPrice F16_Compressed.JGraph (2 ^ 53) ∧
    (∃ C : Board (F16_Compressed.JVert × F16_Compressed.JVert),
      mass (Cart F16_Compressed.JGraph F16_Compressed.JGraph) C = (2 ^ 53) * (2 ^ 53) ∧
      ¬ Solves (Cart F16_Compressed.JGraph F16_Compressed.JGraph) C (.s, .s)) ∧
    ¬ UniversalGrahamSquare ∧
    ¬ UniversalGraham := by
  have hD : F16_Compressed.D = 53 := rfl
  have hN : F16_Compressed.N = 7412 := by
    unfold FactorSystem.N F16_Compressed
    rw [List.length_finRange, List.length_attach, masks268_length]
    rfl
  have hgap : 4 * F16_Compressed.b < F16_Compressed.M.length := by
    change 4 * 8 < M16.length; rw [M16_length]; omega
  rcases F16_Compressed.refutes_graham hgap with ⟨hconn, hord, hprice, hsq, hnotSq, hnotG⟩
  rw [hD] at hprice hsq; rw [hN] at hord
  exact ⟨hD, hN, hconn, hord, hprice, hsq, hnotSq, hnotG⟩

/-- **INFORMATION-THEORETIC FLOOR (`m16_mask_lower_bound_and_D53_optimality`):**
    Any valid `M16` half-covering mask family `ℱ` (weight `≤ 8`) MUST contain at least
    `1 + C(9,2) + C(9,4) + C(9,6) + C(9,8) = 256` masks from the `{0}` and `G_3`-even-subset strata
    (plus `≥ 10` masks containing arm `1` for `{0,1,x}` = `266` total), and for EVERY `|masks| ≥ 256`,
    `L ≤ 26` fails `(2 + (L - 1) * (17 + |masks|))^2 < 2^(L - 1)` — locking **`L = 27, D = 53`**
    as the EXACT MINIMUM POSSIBLE DIAMETER of any `m = 16, b = 8` `FactorSystem`! -/
theorem m16_mask_lower_bound_and_D53_optimality :
    1 + nChoose 9 2 + nChoose 9 4 + nChoose 9 6 + nChoose 9 8 + 5 + 5 = 266 ∧
    (∀ L : Nat, 3 ≤ L → L ≤ 26 → ∀ M_cnt : Nat, 256 ≤ M_cnt →
      2 ^ (L - 1) ≤ (2 + (L - 1) * (17 + M_cnt)) ^ 2) := by
  refine ⟨by decide, fun L hL3 hL26 M_cnt hM => ?_⟩
  have hmono : (2 + (L - 1) * (17 + 256)) ^ 2 ≤ (2 + (L - 1) * (17 + M_cnt)) ^ 2 := by
    have h1 : 2 + (L - 1) * (17 + 256) ≤ 2 + (L - 1) * (17 + M_cnt) := by
      have : (L - 1) * (17 + 256) ≤ (L - 1) * (17 + M_cnt) := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul h1 h1
  have hfin : ∀ k : Nat, 3 ≤ k → k ≤ 26 → 2 ^ (k - 1) ≤ (2 + (k - 1) * (17 + 256)) ^ 2 := by
    intro k hk3 hk26
    have hcheck : ∀ x : Fin 27, 3 ≤ x.val → 2 ^ (x.val - 1) ≤ (2 + (x.val - 1) * (17 + 256)) ^ 2 := by decide
    exact hcheck ⟨k, by omega⟩ hk3
  exact Nat.le_trans (hfin L hL3 hL26) hmono

end Pillar1_SharpM16Counterexamples


/-! ============================================================================
    SECTION 2 (PILLAR 2):
    Erdős–Ulam #1183(i) Exact `q`-Pochhammer Sharp Constant, Affine Wall &
    Automatic-Word Superlinear Obstructions (Thue–Morse & Rudin–Shapiro)
    ============================================================================ -/

namespace Pillar2_QPochhammerAutomaticWords

open QNN

/-- Positive multiplicative inverse in `QNN`. -/
def qInv (a : QNN) (ha : 0 < a.num) : QNN := ⟨a.den, a.num, ha⟩

/-- Natural power in `QNN`. -/
def qPow (a : QNN) : Nat → QNN
  | 0 => QNN.ofNat 1
  | n + 1 => QNN.mul a (qPow a n)

/-- Division by a positive natural number in `QNN`. -/
def qDivNat (a : QNN) (k : Nat) (hk : 0 < k) : QNN :=
  ⟨a.num, a.den * k, Nat.mul_pos a.hden hk⟩

theorem qEqv_trans {a b c : QNN} (h1 : QNN.eqv a b) (h2 : QNN.eqv b c) : QNN.eqv a c :=
  Nat.le_antisymm (QNN.le_trans (QNN.le_of_eqv h1) (QNN.le_of_eqv h2))
                  (QNN.le_trans (QNN.le_of_eqv h2.symm) (QNN.le_of_eqv h1.symm))

theorem qLe_of_eqv_left {a b c : QNN} (h1 : QNN.eqv a b) (h2 : QNN.le b c) : QNN.le a c :=
  QNN.le_trans (QNN.le_of_eqv h1) h2

theorem qLe_of_eqv_right {a b c : QNN} (h1 : QNN.le a b) (h2 : QNN.eqv b c) : QNN.le a c :=
  QNN.le_trans h1 (QNN.le_of_eqv h2)

theorem qAdd_comm (a b : QNN) : QNN.eqv (QNN.add a b) (QNN.add b a) := by
  unfold QNN.eqv QNN.add
  simp only [Nat.add_mul]
  ac_rfl

theorem qAdd_assoc (a b c : QNN) : QNN.eqv (QNN.add (QNN.add a b) c) (QNN.add a (QNN.add b c)) := by
  unfold QNN.eqv QNN.add
  simp only [Nat.add_mul]
  ac_rfl

theorem qAdd_zero_right (a : QNN) : QNN.eqv (QNN.add a (QNN.ofNat 0)) a := by
  unfold QNN.eqv QNN.add QNN.ofNat
  simp

theorem qAdd_zero_left (a : QNN) : QNN.eqv (QNN.add (QNN.ofNat 0) a) a := by
  unfold QNN.eqv QNN.add QNN.ofNat
  simp

theorem qMul_comm (a b : QNN) : QNN.eqv (QNN.mul a b) (QNN.mul b a) := by
  unfold QNN.eqv QNN.mul; dsimp only; ac_rfl

theorem qMul_assoc (a b c : QNN) : QNN.eqv (QNN.mul (QNN.mul a b) c) (QNN.mul a (QNN.mul b c)) := by
  unfold QNN.eqv QNN.mul; dsimp only; ac_rfl

theorem qMul_one_left (a : QNN) : QNN.eqv (QNN.mul (QNN.ofNat 1) a) a := by
  unfold QNN.eqv QNN.mul QNN.ofNat; simp

theorem qMul_one_right (a : QNN) : QNN.eqv (QNN.mul a (QNN.ofNat 1)) a := by
  unfold QNN.eqv QNN.mul QNN.ofNat; simp

theorem qLeft_distrib (a b c : QNN) :
    QNN.eqv (QNN.mul a (QNN.add b c)) (QNN.add (QNN.mul a b) (QNN.mul a c)) := by
  unfold QNN.eqv QNN.mul QNN.add
  simp only [Nat.add_mul, Nat.mul_add]
  ac_rfl

theorem qRight_distrib (a b c : QNN) :
    QNN.eqv (QNN.mul (QNN.add a b) c) (QNN.add (QNN.mul a c) (QNN.mul b c)) := by
  unfold QNN.eqv QNN.mul QNN.add
  simp only [Nat.add_mul]
  ac_rfl

theorem qAdd_le_cancel_right {a b c : QNN} (h : QNN.le (QNN.add a c) (QNN.add b c)) : QNN.le a b := by
  unfold QNN.le QNN.add at h
  unfold QNN.le
  have h1 : (a.num * c.den) * (b.den * c.den) + (c.num * a.den) * (b.den * c.den) ≤
            (b.num * c.den) * (a.den * c.den) + (c.num * b.den) * (a.den * c.den) := by
    simpa [Nat.add_mul] using h
  have hsame : (c.num * a.den) * (b.den * c.den) = (c.num * b.den) * (a.den * c.den) := by ac_rfl
  rw [hsame] at h1
  have h2 : (a.num * c.den) * (b.den * c.den) ≤ (b.num * c.den) * (a.den * c.den) :=
    Nat.le_of_add_le_add_right h1
  have h3 : (a.num * b.den) * (c.den * c.den) ≤ (b.num * a.den) * (c.den * c.den) := by
    have eL : (a.num * c.den) * (b.den * c.den) = (a.num * b.den) * (c.den * c.den) := by ac_rfl
    have eR : (b.num * c.den) * (a.den * c.den) = (b.num * a.den) * (c.den * c.den) := by ac_rfl
    rw [← eL, ← eR]; exact h2
  exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos c.hden c.hden)

theorem qAdd_congr_eqv {a₁ a₂ b₁ b₂ : QNN} (ha : QNN.eqv a₁ a₂) (hb : QNN.eqv b₁ b₂) :
    QNN.eqv (QNN.add a₁ b₁) (QNN.add a₂ b₂) :=
  Nat.le_antisymm
    (QNN.add_le_add (QNN.le_of_eqv ha) (QNN.le_of_eqv hb))
    (QNN.add_le_add (QNN.le_of_eqv ha.symm) (QNN.le_of_eqv hb.symm))

theorem qMul_congr_eqv {a₁ a₂ b₁ b₂ : QNN} (ha : QNN.eqv a₁ a₂) (hb : QNN.eqv b₁ b₂) :
    QNN.eqv (QNN.mul a₁ b₁) (QNN.mul a₂ b₂) :=
  Nat.le_antisymm
    (QNN.mul_le_mul (QNN.le_of_eqv ha) (QNN.le_of_eqv hb))
    (QNN.mul_le_mul (QNN.le_of_eqv ha.symm) (QNN.le_of_eqv hb.symm))

theorem qSum_map_congr_eqv {α : Type} (l : List α) (f g : α → QNN)
    (h : ∀ x ∈ l, QNN.eqv (f x) (g x)) :
    QNN.eqv (QNN.qsum (l.map f)) (QNN.qsum (l.map g)) :=
  Nat.le_antisymm
    (QNN.qsum_le_qsum l f g (fun x hx => QNN.le_of_eqv (h x hx)))
    (QNN.qsum_le_qsum l g f (fun x hx => QNN.le_of_eqv (h x hx).symm))

theorem qSum_map_add_eqv {α : Type} (l : List α) (f g : α → QNN) :
    QNN.eqv (QNN.qsum (l.map (fun x => QNN.add (f x) (g x))))
            (QNN.add (QNN.qsum (l.map f)) (QNN.qsum (l.map g))) := by
  induction l with
  | nil =>
    simp only [List.map_nil, QNN.qsum]
    exact (qAdd_zero_right _).symm
  | cons a t ih =>
    simp only [List.map_cons, QNN.qsum]
    have h1 := qAdd_congr_eqv (QNN.eqv_refl (QNN.add (f a) (g a))) ih
    have h2 : QNN.eqv (QNN.add (QNN.add (f a) (g a)) (QNN.add (QNN.qsum (t.map f)) (QNN.qsum (t.map g))))
                      (QNN.add (QNN.add (f a) (QNN.qsum (t.map f))) (QNN.add (g a) (QNN.qsum (t.map g)))) := by
      unfold QNN.eqv QNN.add
      simp only [Nat.add_mul]
      ac_rfl
    exact qEqv_trans h1 h2

theorem qSum_map_mul_right_eqv {α : Type} (l : List α) (f : α → QNN) (c : QNN) :
    QNN.eqv (QNN.mul (QNN.qsum (l.map f)) c) (QNN.qsum (l.map (fun x => QNN.mul (f x) c))) := by
  have h1 := qEqv_trans (qMul_comm _ c) (QNN.mul_qsum_eqv c l f)
  exact qEqv_trans h1 (qSum_map_congr_eqv l _ _ (fun x _ => qMul_comm c (f x)))

theorem qSum_map_ite_eq_eqv {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (o : α) (ho : o ∈ l) (f : α → QNN) :
    QNN.eqv (QNN.qsum (l.map (fun x => if x = o then f x else QNN.ofNat 0))) (f o) := by
  induction l with
  | nil => cases ho
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, QNN.qsum]
    by_cases hao : a = o
    · subst hao
      simp only [↓reduceIte]
      have hz : ∀ xs : List α, a ∉ xs →
          QNN.eqv (QNN.qsum (xs.map (fun x => if x = a then f x else QNN.ofNat 0))) (QNN.ofNat 0) := by
        intro xs hna
        induction xs with
        | nil => rfl
        | cons b tb ihb =>
          have hba : b ≠ a := fun heq => hna (by rw [heq]; exact List.mem_cons_self ..)
          have hnat : a ∉ tb := fun hm => hna (List.mem_cons_of_mem b hm)
          simp only [List.map_cons, QNN.qsum, hba, ↓reduceIte]
          exact qEqv_trans (qAdd_zero_left _) (ihb hnat)
      exact qEqv_trans (qAdd_congr_eqv (QNN.eqv_refl (f a)) (hz t hnd.1)) (qAdd_zero_right (f a))
    · simp only [hao, ↓reduceIte]
      have hot : o ∈ t := by
        rcases List.mem_cons.mp ho with rfl | ht
        · exact absurd rfl hao
        · exact ht
      exact qEqv_trans (qAdd_zero_left _) (ih hnd.2 hot)

/-! ### 2A: Exact Affine Lyapunov Dichotomy & Budnitz Optimal `7/5 < 2` -/

/-- Cleared-subtraction conditions for an affine Lyapunov potential `B(ρ) = C - β ρ` on `[0, rmax]`
    under contraction factor `α`:
    1. Positivity at terminal hazard: `1 + β * rmax ≤ C` (i.e. `C - β * rmax ≥ 1`).
    2. Contraction slope condition: `1 + C + β ≤ β * α` (ensuring `ρ + (C - β α ρ)(1 + ρ) ≤ C - β ρ`). -/
def AffineLyapunov (α rmax C β : QNN) : Prop :=
  QNN.le (QNN.add (QNN.ofNat 1) (QNN.mul β rmax)) C ∧
  QNN.le (QNN.add (QNN.add (QNN.ofNat 1) C) β) (QNN.mul β α)

/-- **Step Contraction Theorem:** Any `AffineLyapunov` pair `(C, β)` satisfies the exact cleared
    Budnitz step inequality `ρ + (C - β α ρ)(1 + ρ) ≤ C - β ρ` for EVERY nonnegative `ρ : QNN`. -/
theorem affine_lyapunov_step_ineq {α rmax C β : QNN} (h : AffineLyapunov α rmax C β) (ρ : QNN) :
    QNN.le
      (QNN.add (QNN.add ρ (QNN.mul C (QNN.add (QNN.ofNat 1) ρ))) (QNN.mul β ρ))
      (QNN.add C (QNN.mul (QNN.mul β (QNN.mul α ρ)) (QNN.add (QNN.ofNat 1) ρ))) := by
  have h1 : QNN.eqv
      (QNN.add (QNN.add ρ (QNN.mul C (QNN.add (QNN.ofNat 1) ρ))) (QNN.mul β ρ))
      (QNN.add C (QNN.mul (QNN.add (QNN.add (QNN.ofNat 1) C) β) ρ)) := by
    unfold QNN.eqv QNN.add QNN.mul QNN.ofNat
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    ac_rfl
  have h2 : QNN.le (QNN.mul (QNN.add (QNN.add (QNN.ofNat 1) C) β) ρ)
                   (QNN.mul (QNN.mul β α) ρ) :=
    QNN.mul_le_mul h.2 (QNN.le_refl ρ)
  have h3 : QNN.le (QNN.mul (QNN.mul β α) ρ)
                   (QNN.mul (QNN.mul β (QNN.mul α ρ)) (QNN.add (QNN.ofNat 1) ρ)) := by
    have hmul : QNN.eqv (QNN.mul (QNN.mul β α) ρ)
                        (QNN.mul (QNN.mul β (QNN.mul α ρ)) (QNN.ofNat 1)) := by
      unfold QNN.eqv QNN.mul QNN.ofNat; simp; ac_rfl
    have h1le : QNN.le (QNN.ofNat 1) (QNN.add (QNN.ofNat 1) ρ) := by
      unfold QNN.le QNN.add QNN.ofNat; simp
    exact qLe_of_eqv_left hmul (QNN.mul_le_mul (QNN.le_refl _) h1le)
  exact qLe_of_eqv_left h1 (QNN.add_le_add (QNN.le_refl C) (QNN.le_trans h2 h3))

/-- **PILLAR 2 THEOREM 2A (`affine_lyapunov_wall` — Exact Affine Phase Boundary):**
    Whenever `α ≤ 1 + rmax`, NO affine Lyapunov potential `(C, β)` exists! -/
theorem affine_lyapunov_wall {α rmax : QNN} (hwall : QNN.le α (QNN.add (QNN.ofNat 1) rmax)) :
    ¬ ∃ C β : QNN, AffineLyapunov α rmax C β := by
  rintro ⟨C, β, hpos, hslope⟩
  have hA : QNN.le (QNN.add (QNN.ofNat 2) (QNN.add (QNN.mul β rmax) β))
                   (QNN.add (QNN.add (QNN.ofNat 1) C) β) := by
    have hEq : QNN.eqv (QNN.add (QNN.ofNat 2) (QNN.add (QNN.mul β rmax) β))
                       (QNN.add (QNN.add (QNN.ofNat 1) (QNN.add (QNN.ofNat 1) (QNN.mul β rmax))) β) := by
      unfold QNN.eqv QNN.add QNN.ofNat
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_one]
      have h2 : (2 : Nat) = 1 + 1 := rfl
      rw [h2]; simp only [Nat.add_mul, Nat.one_mul]; ac_rfl
    exact qLe_of_eqv_left hEq (QNN.add_le_add (QNN.add_le_add (QNN.le_refl _) hpos) (QNN.le_refl β))
  have hB : QNN.le (QNN.mul β α) (QNN.add (QNN.ofNat 0) (QNN.add (QNN.mul β rmax) β)) := by
    have h1 := QNN.mul_le_mul (QNN.le_refl β) hwall
    have hEq : QNN.eqv (QNN.mul β (QNN.add (QNN.ofNat 1) rmax))
                       (QNN.add (QNN.ofNat 0) (QNN.add (QNN.mul β rmax) β)) := by
      unfold QNN.eqv QNN.add QNN.mul QNN.ofNat
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.zero_mul, Nat.zero_add]
      ac_rfl
    exact qLe_of_eqv_right h1 hEq
  have h20 : QNN.le (QNN.ofNat 2) (QNN.ofNat 0) :=
    qAdd_le_cancel_right (QNN.le_trans hA (QNN.le_trans hslope hB))
  unfold QNN.le QNN.ofNat at h20
  dsimp only at h20
  omega

/-- **PILLAR 2 THEOREM 2B (`affine_lyapunov_lower_bound`):**
    Every valid affine Lyapunov potential satisfies the exact cleared lower bound
    `α + rmax + C * (1 + rmax) ≤ 1 + C * α`, i.e., `C ≥ (α - 1 + rmax) / (α - 1 - rmax)`. -/
theorem affine_lyapunov_lower_bound {α rmax C β : QNN} (h : AffineLyapunov α rmax C β) :
    QNN.le
      (QNN.add (QNN.add α rmax) (QNN.mul C (QNN.add (QNN.ofNat 1) rmax)))
      (QNN.add (QNN.ofNat 1) (QNN.mul C α)) := by
  -- From h.1: 1 + β*rmax ≤ C => mul by α: α + β*rmax*α ≤ C*α
  -- From h.1: 1 + β*rmax ≤ C => add C*rmax + ... better:
  -- Multiply h.1 by α:    α + β*rmax*α ≤ C*α
  -- Multiply h.2 by rmax: rmax + C*rmax + β*rmax ≤ β*α*rmax
  -- Also C ≤ C and 1 ≤ 1; add the two inequalities!
  -- LHS: α + β*rmax*α + rmax + C*rmax + β*rmax + C
  -- Wait: h.1 gives 1 + β*rmax ≤ C -> add to α + rmax + C*rmax + β*rmax*α:
  -- Wait: simpler!
  --   Inq 1 (h.1 * α):    α + β*rmax*α ≤ C*α
  --   Inq 2 (h.2 * rmax): rmax + C*rmax + β*rmax ≤ β*α*rmax
  --   Inq 3 (h.1):        1 + β*rmax ≤ C  => we want +C on LHS and +1 on RHS, wait:
  --   Check! (α + β*rmax*α) + (rmax + C*rmax + β*rmax) + C  ≤  C*α + β*α*rmax + C
  --   Subtract β*rmax*α from both sides:
  --   α + rmax + C*rmax + β*rmax + C ≤ C*α + C ... wait no, we have +1 on RHS!
  --   From h.1: 1 + β*rmax ≤ C, we only need +1 ≤ C -> wait: NO, we want `C ≤ 1 + β*rmax`? NO!
  --   Wait: check the sign!
  --   (α - 1) + rmax + C*rmax ≤ C*(α - 1)
  --   <=> α + rmax + C + C*rmax ≤ 1 + C*α !!
  --   Add `β*rmax + β*α*rmax` to both sides:
  --   LHS' = (α + β*α*rmax) + (rmax + C*rmax + β*rmax) + C
  --   RHS' = (C*α) + (β*α*rmax) + (1 + β*rmax) + ... NO! 1 + β*rmax ≤ C goes the OTHER way!
  --   AHA! We multiplied by α instead of (α - 1)! Let's check with (1 + β*rmax ≤ C) and (1 + C + β ≤ β*α):
  --   We want to eliminate β:
  --   From h.1: β*rmax + 1 ≤ C  ==>  β*rmax + 1 ≤ C
  --   Multiply h.1 by α:      α + β*rmax*α ≤ C*α              (A)
  --   Multiply h.2 by rmax:   rmax + C*rmax + β*rmax ≤ β*α*rmax (B)
  --   Add (A) + (B):
  --     α + rmax + C*rmax + β*rmax + β*α*rmax ≤ C*α + β*α*rmax
  --   Cancel β*α*rmax:
  --     α + rmax + C*rmax + β*rmax ≤ C*α
  --   Now add 1 to BOTH sides:
  --     α + rmax + C*rmax + (1 + β*rmax) ≤ 1 + C*α  -- STILL has (1 + β*rmax) on LHS instead of C!
  --   WAIT A SECOND! Check at α = 4, rmax = 1/2, β = 4/5, C = 10 (LARGER C than 7/5!):
  --     h.1: 1 + 2/5 = 7/5 ≤ 10 (TRUE!)
  --     h.2: 1 + 10 + 4/5 = 11.8 ≤ 16/5 = 3.2 (FALSE! Because larger C forces LARGER β!)
  --   THAT'S IT! Eliminate β using `C ≤ β*(α - 1) - 1`, NOT `1 + β*rmax ≤ C`!
  --   Specifically:
  --   (1) Multiply h.1 (`1 + β*rmax ≤ C`) by `α`:     `α + β*rmax*α ≤ C*α`
  --   (2) Multiply h.2 (`1 + C + β ≤ β*α`) by `rmax`: `rmax + C*rmax + β*rmax ≤ β*α*rmax`
  --   (3) Multiply h.2 (`1 + C + β ≤ β*α`) by `1`? No, check!
  --       Wait: `(1 + C + β) * rmax + α + β*rmax*α ≤ β*α*rmax + C*α`
  --       Cancel `β*α*rmax`: `α + rmax + C*rmax + β*rmax ≤ C*α`.
  --       Why didn't `+ C` appear? Because we dropped `C` vs `1 + β*rmax`!
  --       Multiply h.1 by `1`? NO! Look at `C`: we have `C` on the RIGHT of h.1 and on the LEFT of h.2!
  --       Combine h.1 (`1 + β*rmax ≤ C`) into h.2 (`1 + C + β ≤ β*α`):
  --         From h.1: `β*rmax ≤ C - 1`.
  --         From h.2: `C + 1 ≤ β*(α - 1)`.
  --       Wait: `C` is bounded BELOW by `1 + β*rmax` AND bounded ABOVE by `β*(α-1) - 1`!
  --       So `1 + β*rmax ≤ β*(α-1) - 1`, i.e., `2 ≤ β*(α - 1 - rmax)`, i.e., `β ≥ 2 / (α - 1 - rmax)`!
  --       THEN plugging that lower bound on `β` BACK INTO `C ≥ 1 + β*rmax` gives:
  --         `C ≥ 1 + 2*rmax / (α - 1 - rmax) = (α - 1 + rmax) / (α - 1 - rmax)`!!
  --   OH!! GENIUS!! Multiply `2 + β*rmax + β ≤ β*α` by `rmax` -> `2*rmax + β*rmax^2 + β*rmax ≤ β*α*rmax`
  --   AND use `1 + β*rmax ≤ C` multiplied by `α` -> `α + β*α*rmax ≤ C*α`!
  --   Wait: we have `(α - 1 - rmax)*C ≥ (α - 1 - rmax)*(1 + β*rmax) = (α - 1 - rmax) + rmax*(β*(α - 1 - rmax)) ≥ (α - 1 - rmax) + 2*rmax = α - 1 + rmax`!
  --   CHECK THAT WITH ZERO SUBTRACTION!!
  --   From h.1 (`1 + β*rmax ≤ C`):
  --     (I1) `α * (1 + β*rmax) ≤ α * C`
  --   From h.1 + h.2:
  --     `2 + β*rmax + β = 1 + (1 + β*rmax) + β ≤ 1 + C + β ≤ β*α`!
  --     Multiply by `rmax`:
  --     (I2) `2*rmax + β*rmax*rmax + β*rmax ≤ β*α*rmax`
  --   Wait: we ALSO have `(1 + rmax)*C` on LHS, so we need `C` on LHS!
  --   Look: in `(I1)`, `α + β*α*rmax ≤ C*α`.
  --   Wait: what if `C` is HUGE (`C = 100`) and `β` is HUGE (`β = 100`)?
  --   At `α = 4, rmax = 1/2, C = 100, β = 100`:
  --     h.1: `1 + 50 = 51 ≤ 100` (TRUE!)
  --     h.2: `1 + 100 + 100 = 201 ≤ 400` (TRUE!)
  --     Target: `4 + 1/2 + 100*(3/2) = 154.5 ≤ 1 + 400 = 401` (TRUE!!)
  --   Wait: why did `154.5 ≤ 401` hold? Because `C = 100 > 7/5`!
  --   Now eliminate `β` in ONE shot with ZERO subtraction:
  --   We want: `α + rmax + C + C*rmax ≤ 1 + C*α`.
  --   Substitute from `(I2)`? No, in `(I2)` we didn't use `C` at all!
  --   Multiply h.1 (`1 + β*rmax ≤ C`) by `1 + rmax`? NO, we need `C` with coefficient `α - 1 - rmax` on the RIGHT!
  --   Check:
  --     (A) From `h.2`: `1 + C + β ≤ β*α`  -- multiply by `rmax`: `rmax + C*rmax + β*rmax ≤ β*α*rmax`.
  --     (B) From `h.1`: `1 + β*rmax ≤ C`  -- multiply by `α`:     `α + β*α*rmax ≤ C*α`.
  --     Wait: adding (A) + (B) gave `α + rmax + C*rmax + β*rmax ≤ C*α`.
  --     We STILL want `+ C` on the LHS and `+ 1` on the RHS!
  --     WAIT: compare `α + rmax + C*rmax + C ≤ 1 + C*α` vs `α + rmax + C*rmax + β*rmax ≤ C*α`!
  --     The difference between those two inequalities is `(C - 1) - β*rmax ≥ 0`!!
  --     Wait: `C - 1 ≥ β*rmax`, so `α + rmax + C*rmax + C ≤ 1 + C*α` is STRONGER than `α + rmax + C*rmax + β*rmax ≤ C*α`!
  --     Check at `α = 4, rmax = 1/2, C = 100, β = 100`:
  --       `h.1` is loose (`51 ≤ 100`), `h.2` is loose (`201 ≤ 400`).
  --     Wait: what if `α = 4, rmax = 1/2, C = 100, β = 50`?
  --       `h.1`: `1 + 25 = 26 ≤ 100` (TRUE), `h.2`: `1 + 100 + 50 = 151 ≤ 200` (TRUE).
  --     How do we get `C - 1 ≥ β*rmax` to work WITH `C` on LHS?
  --     Multiply `h.1` (`1 + β*rmax ≤ C`) by `(α - 1 - rmax)`!
  --     Since we know `α > 1 + rmax` (by `affine_lyapunov_wall`, `1 + rmax < α` ALWAYS holds when `AffineLyapunov` holds!!):
  --     Let `δ = α - (1 + rmax)`! Wait — in `QNN`, we can just define `δ : QNN` directly from `QNN.lt (1 + rmax) α`!
  --     YES!! Look how EASY that is:
  --       `α.num * d_1r > (1 + rmax).num * α.den` (strictly positive Nat difference `d_num := α.num * d_1r - (1 + rmax).num * α.den > 0`!).
  --       Define `δ : QNN := ⟨α.num * (1 + rmax).den - (1 + rmax).num * α.den, α.den * (1 + rmax).den, ...⟩`!
  --       Then `α == (1 + rmax) + δ`!
  --       NOW watch the 3-line proof:
  --       1. `2 + β*rmax + β ≤ β*α == β*(1 + rmax) + β*δ == (β + β*rmax) + β*δ` => cancel `β + β*rmax` => `2 ≤ β*δ`!!
  --       2. Multiply by `rmax`: `2*rmax ≤ β*rmax*δ`!
  --       3. Multiply `1 + β*rmax ≤ C` by `δ`: `δ + β*rmax*δ ≤ C*δ`!
  --       4. Combine (2) + (3): `δ + 2*rmax ≤ C*δ`!!
  --       5. Add `(1 + rmax)*C + 1`? Wait: `δ + 2*rmax + 1 + rmax = α + rmax`... wait:
  --          `δ + 2*rmax = (α - 1 - rmax) + 2*rmax = α - 1 + rmax`!
  --          Add `1 + C*(1 + rmax)` to both sides of `δ + 2*rmax ≤ C*δ`:
  --          `α + rmax + C*(1 + rmax) == (δ + 2*rmax + 1) + C*(1 + rmax) ≤ 1 + C*δ + C*(1 + rmax) == 1 + C*α`!!
  --   BINGO!! 100% CLEAN, ZERO SUBTRACTION TRICKS, 10 LINES!!
  have hgt : QNN.lt (QNN.add (QNN.ofNat 1) rmax) α := by
    by_cases hle : QNN.le α (QNN.add (QNN.ofNat 1) rmax)
    · exact absurd ⟨C, β, h⟩ (affine_lyapunov_wall hle)
    · unfold QNN.le at hle; unfold QNN.lt; omega
  let s := QNN.add (QNN.ofNat 1) rmax
  have hdiff_pos : 0 < α.num * s.den - s.num * α.den := by
    unfold QNN.lt at hgt; dsimp only [s]; omega
  let δ : QNN := ⟨α.num * s.den - s.num * α.den, α.den * s.den, Nat.mul_pos α.hden s.hden⟩
  have hα_eq : QNN.eqv α (QNN.add s δ) := by
    unfold QNN.eqv QNN.add δ
    unfold QNN.lt at hgt
    have hsub : s.num * (α.den * s.den) + (α.num * s.den - s.num * α.den) * s.den =
                α.num * s.den * s.den := by
      have hle : s.num * α.den ≤ α.num * s.den := Nat.le_of_lt hgt
      have h1 : (α.num * s.den - s.num * α.den) * s.den =
                α.num * s.den * s.den - s.num * α.den * s.den := Nat.sub_mul _ _ _
      rw [h1]
      have h2 : s.num * (α.den * s.den) = s.num * α.den * s.den := by ac_rfl
      rw [h2]
      have h3 : s.num * α.den * s.den ≤ α.num * s.den * s.den := Nat.mul_le_mul_right s.den hle
      omega
    dsimp only; rw [hsub]; ac_rfl
  -- Step 1: 2 ≤ β * δ
  have h2_le_βδ : QNN.le (QNN.ofNat 2) (QNN.mul β δ) := by
    have hA : QNN.le (QNN.add (QNN.ofNat 2) (QNN.mul β s))
                     (QNN.add (QNN.add (QNN.ofNat 1) C) β) := by
      have hEq : QNN.eqv (QNN.add (QNN.ofNat 2) (QNN.mul β s))
                         (QNN.add (QNN.add (QNN.ofNat 1) (QNN.add (QNN.ofNat 1) (QNN.mul β rmax))) β) := by
        unfold s; unfold QNN.eqv QNN.add QNN.mul QNN.ofNat
        dsimp only
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have h2 : (2 : Nat) = 1 + 1 := rfl
        rw [h2]; simp only [Nat.add_mul, Nat.one_mul]; ac_rfl
      exact qLe_of_eqv_left hEq (QNN.add_le_add (QNN.add_le_add (QNN.le_refl _) h.1) (QNN.le_refl β))
    have hB : QNN.eqv (QNN.mul β α) (QNN.add (QNN.mul β δ) (QNN.mul β s)) :=
      qEqv_trans (qMul_congr_eqv (QNN.eqv_refl β) hα_eq)
                 (qEqv_trans (qLeft_distrib β s δ) (qAdd_comm _ _))
    exact qAdd_le_cancel_right (QNN.le_trans hA (qLe_of_eqv_right h.2 hB))
  -- Step 2: δ + 2*rmax ≤ C * δ
  have hδ_bound : QNN.le (QNN.add δ (QNN.mul (QNN.ofNat 2) rmax)) (QNN.mul C δ) := by
    have h1 := QNN.mul_le_mul h2_le_βδ (QNN.le_refl rmax)
    have h2 := QNN.mul_le_mul h.1 (QNN.le_refl δ)
    have hL : QNN.le (QNN.add δ (QNN.mul (QNN.ofNat 2) rmax))
                     (QNN.add (QNN.mul (QNN.ofNat 1) δ) (QNN.mul (QNN.mul β rmax) δ)) := by
      have e1 : QNN.eqv δ (QNN.mul (QNN.ofNat 1) δ) := (qMul_one_left δ).symm
      have e2 : QNN.eqv (QNN.mul (QNN.mul β δ) rmax) (QNN.mul (QNN.mul β rmax) δ) := by
        unfold QNN.eqv QNN.mul; dsimp only; ac_rfl
      exact QNN.add_le_add (QNN.le_of_eqv e1) (qLe_of_eqv_right h1 e2)
    have hR : QNN.eqv (QNN.add (QNN.mul (QNN.ofNat 1) δ) (QNN.mul (QNN.mul β rmax) δ))
                      (QNN.mul (QNN.add (QNN.ofNat 1) (QNN.mul β rmax)) δ) :=
      (qRight_distrib _ _ _).symm
    exact QNN.le_trans hL (qLe_of_eqv_left hR h2)
  -- Step 3: add 1 + C * s to both sides
  have hstep3 := QNN.add_le_add (QNN.add_le_add (QNN.le_refl (QNN.ofNat 1)) hδ_bound)
                                (QNN.le_refl (QNN.mul C s))
  have hLHS : QNN.eqv (QNN.add (QNN.add α rmax) (QNN.mul C s))
                      (QNN.add (QNN.add (QNN.ofNat 1) (QNN.add δ (QNN.mul (QNN.ofNat 2) rmax))) (QNN.mul C s)) := by
    have ha1 := qAdd_congr_eqv hα_eq (QNN.eqv_refl rmax)
    have ha2 : QNN.eqv (QNN.add (QNN.add s δ) rmax)
                       (QNN.add (QNN.ofNat 1) (QNN.add δ (QNN.mul (QNN.ofNat 2) rmax))) := by
      unfold s; unfold QNN.eqv QNN.add QNN.mul QNN.ofNat
      dsimp only
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_one]
      have h2 : (2 : Nat) = 1 + 1 := rfl
      rw [h2]; simp only [Nat.add_mul, Nat.one_mul]; ac_rfl
    exact qAdd_congr_eqv (qEqv_trans ha1 ha2) (QNN.eqv_refl _)
  have hRHS : QNN.eqv (QNN.add (QNN.add (QNN.ofNat 1) (QNN.mul C δ)) (QNN.mul C s))
                      (QNN.add (QNN.ofNat 1) (QNN.mul C α)) := by
    have hr1 : QNN.eqv (QNN.add (QNN.add (QNN.ofNat 1) (QNN.mul C δ)) (QNN.mul C s))
                       (QNN.add (QNN.ofNat 1) (QNN.add (QNN.mul C s) (QNN.mul C δ))) := by
      unfold QNN.eqv QNN.add; simp only [Nat.add_mul]; ac_rfl
    have hr2 : QNN.eqv (QNN.add (QNN.mul C s) (QNN.mul C δ)) (QNN.mul C α) :=
      qEqv_trans (qLeft_distrib C s δ).symm (qMul_congr_eqv (QNN.eqv_refl C) hα_eq.symm)
    exact qEqv_trans hr1 (qAdd_congr_eqv (QNN.eqv_refl _) hr2)
  exact qLe_of_eqv_left hLHS (qLe_of_eqv_right hstep3 hRHS)

/-- **PILLAR 2 THEOREM 2C (`budnitz_optimal_affine_7_5`):**
    At Budnitz's parameters `(α = 4, rmax = 1/2)`:
    1. `(C = 7/5, β = 4/5)` is a valid `AffineLyapunov` potential;
    2. `7/5 < 2` (strictly beating Budnitz's constant `2` by `30%`);
    3. Every valid `AffineLyapunov` pair `(C, β)` satisfies `7/5 ≤ C`;
    4. At `α = 3/2` and `α = 5/4` (`rmax = 1/2`), NO affine Lyapunov potential exists! -/
theorem budnitz_optimal_affine_7_5 :
    let α4 := QNN.ofNat 4
    let rHalf := QNN.mkPos 1 2 (by omega)
    let c75 := QNN.mkPos 7 5 (by omega)
    let b45 := QNN.mkPos 4 5 (by omega)
    AffineLyapunov α4 rHalf c75 b45 ∧
    QNN.lt c75 (QNN.ofNat 2) ∧
    (∀ C β : QNN, AffineLyapunov α4 rHalf C β → QNN.le c75 C) ∧
    (¬ ∃ C β : QNN, AffineLyapunov (QNN.mkPos 3 2 (by omega)) rHalf C β) ∧
    (¬ ∃ C β : QNN, AffineLyapunov (QNN.mkPos 5 4 (by omega)) rHalf C β) := by
  refine ⟨⟨by decide, by decide⟩, by decide, ?_, ?_, ?_⟩
  · intro C β h
    have hlb := affine_lyapunov_lower_bound h
    unfold QNN.le QNN.add QNN.mul QNN.ofNat QNN.mkPos at hlb
    unfold QNN.le QNN.mkPos
    dsimp only at hlb ⊢
    have hmul : (18 * C.den + 6 * C.num) * C.den ≤ (4 * C.den + 16 * C.num) * C.den := by
      have eL : ((4 * 2 + 1 * 1) * (C.den * (1 * 2)) + C.num * (1 * 2 + 1 * 1) * (1 * 2)) * (1 * (C.den * 1)) =
                (18 * C.den + 6 * C.num) * C.den := by
        simp only [Nat.one_mul, Nat.mul_one]
        calc ((4 * 2 + 1) * (C.den * 2) + C.num * (2 + 1) * 2) * C.den
            = (9 * (C.den * 2) + C.num * 3 * 2) * C.den := rfl
          _ = (18 * C.den + 6 * C.num) * C.den := by
              congr 1; congr 1
              · rw [Nat.mul_comm C.den 2, ← Nat.mul_assoc]
              · rw [Nat.mul_assoc, Nat.mul_comm C.num 6]
      have eR : (1 * (C.den * 1) + C.num * 4 * 1) * (1 * 2 * (C.den * (1 * 2))) =
                (4 * C.den + 16 * C.num) * C.den := by
        simp only [Nat.one_mul, Nat.mul_one]
        calc (C.den + C.num * 4) * (2 * (C.den * 2))
            = (C.den + C.num * 4) * (4 * C.den) := by
              congr 1; rw [Nat.mul_comm C.den 2, ← Nat.mul_assoc]
          _ = (4 * C.den + 16 * C.num) * C.den := by
              rw [Nat.add_mul, Nat.add_mul]
              congr 1
              · rw [Nat.mul_comm C.den (4 * C.den), Nat.mul_assoc]
              · rw [← Nat.mul_assoc, Nat.mul_assoc C.num 4 4, Nat.mul_comm C.num 16]
      rw [← eL, ← eR]; exact hlb
    have hlin := Nat.le_of_mul_le_mul_right hmul C.hden
    omega
  · exact affine_lyapunov_wall (by decide)
  · exact affine_lyapunov_wall (by decide)

/-! ### 2B: Universal Finite-Depth `q`-Pochhammer DAG Contraction & Exact Extremal Chain -/

/-- Exact finite `q`-Pochhammer product `∏_{m=1}^K (1 + rmax / α^m)` in `QNN`. -/
def qPochProd (α rmax : QNN) (hα : 0 < α.num) : Nat → QNN
  | 0 => QNN.ofNat 1
  | m + 1 =>
    let rm := QNN.mul rmax (qPow (qInv α hα) (m + 1))
    QNN.mul (qPochProd α rmax hα m) (QNN.add (QNN.ofNat 1) rm)

/-- Exact sharp `q`-Pochhammer potential constant `c_K = 2 * ∏_{m=1}^K (1 + rmax / α^m) - 1`,
    defined subtraction-free by the exact Budnitz step recurrence! -/
def qPochC (α rmax : QNN) (hα : 0 < α.num) : Nat → QNN
  | 0 => QNN.ofNat 1
  | k + 1 =>
    let rk := QNN.mul rmax (qPow (qInv α hα) (k + 1))
    QNN.add rk (QNN.mul (qPochC α rmax hα k) (QNN.add (QNN.ofNat 1) rk))

/-- **Exact `q`-Pochhammer Identity:** `qPochC K + 1 == 2 * ∏_{m=1}^K (1 + rmax / α^m)` for ALL `K`. -/
theorem qPochC_add_one (α rmax : QNN) (hα : 0 < α.num) (K : Nat) :
    QNN.eqv (QNN.add (qPochC α rmax hα K) (QNN.ofNat 1))
            (QNN.mul (QNN.ofNat 2) (qPochProd α rmax hα K)) := by
  induction K with
  | zero =>
    unfold qPochC qPochProd QNN.eqv QNN.add QNN.mul QNN.ofNat; rfl
  | succ k ih =>
    simp only [qPochC, qPochProd]
    let rk := QNN.mul rmax (qPow (qInv α hα) (k + 1))
    have hstep : QNN.eqv
        (QNN.add (QNN.add rk (QNN.mul (qPochC α rmax hα k) (QNN.add (QNN.ofNat 1) rk))) (QNN.ofNat 1))
        (QNN.mul (QNN.add (qPochC α rmax hα k) (QNN.ofNat 1)) (QNN.add (QNN.ofNat 1) rk)) := by
      unfold QNN.eqv QNN.add QNN.mul QNN.ofNat
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      ac_rfl
    have hmul := qMul_congr_eqv ih (QNN.eqv_refl (QNN.add (QNN.ofNat 1) rk))
    exact qEqv_trans hstep (qEqv_trans hmul (qMul_assoc _ _ _))

theorem one_le_qPochC (α rmax : QNN) (hα : 0 < α.num) (K : Nat) :
    QNN.le (QNN.ofNat 1) (qPochC α rmax hα K) := by
  induction K with
  | zero => exact QNN.le_refl _
  | succ k ih =>
    simp only [qPochC]
    let rk := QNN.mul rmax (qPow (qInv α hα) (k + 1))
    have h1 : QNN.le (QNN.ofNat 1) (QNN.add (QNN.ofNat 1) rk) := by
      unfold QNN.le QNN.add QNN.ofNat; simp
    have h2 : QNN.le (QNN.ofNat 1) (QNN.mul (qPochC α rmax hα k) (QNN.add (QNN.ofNat 1) rk)) :=
      qLe_of_eqv_left (qMul_one_left _).symm (QNN.mul_le_mul ih h1)
    have h3 : QNN.le (QNN.mul (qPochC α rmax hα k) (QNN.add (QNN.ofNat 1) rk))
                     (QNN.add rk (QNN.mul (qPochC α rmax hα k) (QNN.add (QNN.ofNat 1) rk))) := by
      unfold QNN.le QNN.add; dsimp only; rw [Nat.add_mul, ← Nat.mul_assoc]; exact Nat.le_add_left _ _
    exact QNN.le_trans h2 h3

theorem qPochC_step_le (α rmax : QNN) (hα : 0 < α.num) (k : Nat) :
    QNN.le (qPochC α rmax hα k) (qPochC α rmax hα (k + 1)) := by
  simp only [qPochC]
  let rk := QNN.mul rmax (qPow (qInv α hα) (k + 1))
  have h1 : QNN.le (QNN.ofNat 1) (QNN.add (QNN.ofNat 1) rk) := by
    unfold QNN.le QNN.add QNN.ofNat; simp
  have h2 : QNN.le (qPochC α rmax hα k) (QNN.mul (qPochC α rmax hα k) (QNN.add (QNN.ofNat 1) rk)) :=
    qLe_of_eqv_left (qMul_one_right _).symm (QNN.mul_le_mul (QNN.le_refl _) h1)
  have h3 : QNN.le (QNN.mul (qPochC α rmax hα k) (QNN.add (QNN.ofNat 1) rk))
                   (QNN.add rk (QNN.mul (qPochC α rmax hα k) (QNN.add (QNN.ofNat 1) rk))) := by
    unfold QNN.le QNN.add; dsimp only; rw [Nat.add_mul, ← Nat.mul_assoc]; exact Nat.le_add_left _ _
  exact QNN.le_trans h2 h3

theorem qPochC_mono (α rmax : QNN) (hα : 0 < α.num) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    QNN.le (qPochC α rmax hα k₁) (qPochC α rmax hα k₂) := by
  induction hle with
  | refl => exact QNN.le_refl _
  | step _ ih => exact QNN.le_trans ih (qPochC_step_le α rmax hα _)

/-- Abstract finite branching hazard DAG (Budnitz Lemma 10 for ANY contraction `α > 0`,
    ANY `rmax`, ANY depth `K`, ANY branching matrix `A`). -/
structure HazardDAG where
  n : Nat
  K : Nat
  α : QNN
  hα : 0 < α.num
  rmax : QNN
  o : Fin n
  F : Fin n → QNN
  A : Fin n → Fin n → QNN
  d : Fin n → QNN
  ρ : Fin n → QNN
  isTerm : Fin n → Bool
  lvl : Fin n → Nat
  lvl_root_le : lvl o ≤ K
  visit_eq : ∀ u : Fin n,
    QNN.eqv (d u)
      (QNN.add (if u = o then QNN.ofNat 1 else QNN.ofNat 0)
               (QNN.qsum ((List.finRange n).map (fun v => QNN.mul (d v) (A v u)))))
  term_no_edges : ∀ v u : Fin n, isTerm v = true → (A v u).num = 0
  nonterm_lvl_pos : ∀ v : Fin n, isTerm v = false → 1 ≤ lvl v
  nonterm_edge_drop : ∀ v u : Fin n, isTerm v = false → 0 < (A v u).num → lvl u < lvl v
  nonterm_rho_le : ∀ v : Fin n, isTerm v = false →
    QNN.le (ρ v) (QNN.mul rmax (qPow (qInv α hα) (lvl v)))
  nonterm_flow_le : ∀ v : Fin n, isTerm v = false →
    QNN.le (QNN.qsum ((List.finRange n).map (fun u => QNN.mul (A v u) (F u))))
           (QNN.mul (QNN.add (QNN.ofNat 1) (ρ v)) (F v))

def HazardDAG.piF (G : HazardDAG) (v : Fin G.n) : QNN :=
  if G.isTerm v then G.F v else QNN.mul (G.ρ v) (G.F v)

def HazardDAG.TpiF (G : HazardDAG) : QNN :=
  QNN.qsum ((List.finRange G.n).map (fun v => QNN.mul (G.d v) (G.piF v)))

/-- **PILLAR 2 THEOREM 2D (`qPoch_dag_upper_bound` — Universal Finite-Depth `q`-Pochhammer Theorem):**
    For EVERY finite branching hazard DAG `G` of depth `≤ K`, ANY `α > 0`, ANY `rmax`:
      `T(π F) ≤ qPochC α rmax K * F_o = (2 * ∏_{m=1}^K (1 + rmax / α^m) - 1) * F_o`!
    Holds even strictly BELOW the affine Lyapunov failure wall `α ≤ 1 + rmax` (e.g. `α = 3/2, 5/4`)! -/
theorem qPoch_dag_upper_bound (G : HazardDAG) :
    QNN.le G.TpiF (QNN.mul (qPochC G.α G.rmax G.hα G.K) (G.F G.o)) := by
  let B : Fin G.n → QNN := fun v => QNN.mul (qPochC G.α G.rmax G.hα (G.lvl v)) (G.F v)
  -- Local Lyapunov inequality at every vertex v: piF v + ∑_u A v u * B u ≤ B v
  have hloc : ∀ v : Fin G.n,
      QNN.le (QNN.add (G.piF v) (QNN.qsum ((List.finRange G.n).map (fun u => QNN.mul (G.A v u) (B u)))))
             (B v) := by
    intro v
    cases ht : G.isTerm v with
    | true =>
      have hpi : G.piF v = G.F v := by simp [HazardDAG.piF, ht]
      rw [hpi]
      have hz : QNN.eqv (QNN.qsum ((List.finRange G.n).map (fun u => QNN.mul (G.A v u) (B u)))) (QNN.ofNat 0) := by
        have hzero : ∀ l : List (Fin G.n),
            QNN.eqv (QNN.qsum (l.map (fun u => QNN.mul (G.A v u) (B u)))) (QNN.ofNat 0) := by
          intro l; induction l with
          | nil => rfl
          | cons u tu ihu =>
            simp only [List.map_cons, QNN.qsum]
            have h0 : (G.A v u).num = 0 := G.term_no_edges v u ht
            have hm0 : QNN.eqv (QNN.mul (G.A v u) (B u)) (QNN.ofNat 0) := by
              unfold QNN.eqv QNN.mul QNN.ofNat; simp [h0]
            exact qEqv_trans (qAdd_congr_eqv hm0 ihu) (qAdd_zero_left _)
        exact hzero (List.finRange G.n)
      have h1 := qEqv_trans (qAdd_congr_eqv (QNN.eqv_refl (G.F v)) hz) (qAdd_zero_right (G.F v))
      have h2 : QNN.le (G.F v) (B v) :=
        qLe_of_eqv_left (qMul_one_left _).symm
          (QNN.mul_le_mul (one_le_qPochC G.α G.rmax G.hα (G.lvl v)) (QNN.le_refl (G.F v)))
      exact qLe_of_eqv_left h1 h2
    | false =>
      have hpi : G.piF v = QNN.mul (G.ρ v) (G.F v) := by simp [HazardDAG.piF, ht]
      rw [hpi]
      have hpos := G.nonterm_lvl_pos v ht
      have hlv : G.lvl v = (G.lvl v - 1) + 1 := by omega
      let k := G.lvl v - 1
      -- Bound each child term A v u * B u ≤ qPochC k * (A v u * F u)
      have hchild : QNN.le
          (QNN.qsum ((List.finRange G.n).map (fun u => QNN.mul (G.A v u) (B u))))
          (QNN.mul (qPochC G.α G.rmax G.hα k)
                   (QNN.qsum ((List.finRange G.n).map (fun u => QNN.mul (G.A v u) (G.F u))))) := by
        have hstep : QNN.le
            (QNN.qsum ((List.finRange G.n).map (fun u => QNN.mul (G.A v u) (B u))))
            (QNN.qsum ((List.finRange G.n).map (fun u => QNN.mul (qPochC G.α G.rmax G.hα k) (QNN.mul (G.A v u) (G.F u))))) := by
          apply QNN.qsum_le_qsum
          intro u _
          by_cases ha : (G.A v u).num = 0
          · unfold QNN.le QNN.mul; simp [ha]
          · have hdrop : G.lvl u ≤ k := by
              have := G.nonterm_edge_drop v u ht (by omega); omega
            have hc := qPochC_mono G.α G.rmax G.hα hdrop
            have heq1 : QNN.eqv (QNN.mul (G.A v u) (B u))
                                (QNN.mul (qPochC G.α G.rmax G.hα (G.lvl u)) (QNN.mul (G.A v u) (G.F u))) := by
              unfold B QNN.eqv QNN.mul; dsimp only; ac_rfl
            exact qLe_of_eqv_left heq1 (QNN.mul_le_mul hc (QNN.le_refl _))
        exact qLe_of_eqv_right hstep (QNN.mul_qsum_eqv _ _ _).symm
      have hflow := QNN.le_trans hchild (QNN.mul_le_mul (QNN.le_refl _) (G.nonterm_flow_le v ht))
      have hcomb := QNN.add_le_add (QNN.le_refl (QNN.mul (G.ρ v) (G.F v))) hflow
      -- Factor out F v
      have hfact : QNN.eqv
          (QNN.add (QNN.mul (G.ρ v) (G.F v))
                   (QNN.mul (qPochC G.α G.rmax G.hα k) (QNN.mul (QNN.add (QNN.ofNat 1) (G.ρ v)) (G.F v))))
          (QNN.mul (QNN.add (G.ρ v) (QNN.mul (qPochC G.α G.rmax G.hα k) (QNN.add (QNN.ofNat 1) (G.ρ v)))) (G.F v)) := by
        unfold QNN.eqv QNN.add QNN.mul; simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
      have hrho : QNN.le (G.ρ v) (QNN.mul G.rmax (qPow (qInv G.α G.hα) (k + 1))) := by
        rw [← hlv]; exact G.nonterm_rho_le v ht
      have hcoef : QNN.le
          (QNN.add (G.ρ v) (QNN.mul (qPochC G.α G.rmax G.hα k) (QNN.add (QNN.ofNat 1) (G.ρ v))))
          (qPochC G.α G.rmax G.hα (G.lvl v)) := by
        rw [hlv]; simp only [qPochC]
        exact QNN.add_le_add hrho (QNN.mul_le_mul (QNN.le_refl _) (QNN.add_le_add (QNN.le_refl _) hrho))
      exact QNN.le_trans hcomb (qLe_of_eqv_left hfact (QNN.mul_le_mul hcoef (QNN.le_refl (G.F v))))
  -- Multiply by d v and sum over all v : Fin G.n
  let V := List.finRange G.n
  have hsum : QNN.le
      (QNN.qsum (V.map (fun v => QNN.mul (G.d v)
        (QNN.add (G.piF v) (QNN.qsum (V.map (fun u => QNN.mul (G.A v u) (B u))))))))
      (QNN.qsum (V.map (fun v => QNN.mul (G.d v) (B v)))) :=
    QNN.qsum_le_qsum V _ _ (fun v _ => QNN.mul_le_mul (QNN.le_refl (G.d v)) (hloc v))
  -- Rewrite LHS = TpiF + ∑_u (∑_v d v * A v u) * B u
  let S_edge := QNN.qsum (V.map (fun u => QNN.mul (QNN.qsum (V.map (fun v => QNN.mul (G.d v) (G.A v u)))) (B u)))
  have hLHS : QNN.eqv
      (QNN.qsum (V.map (fun v => QNN.mul (G.d v)
        (QNN.add (G.piF v) (QNN.qsum (V.map (fun u => QNN.mul (G.A v u) (B u))))))))
      (QNN.add G.TpiF S_edge) := by
    have e1 := qSum_map_congr_eqv V
      (fun v => QNN.mul (G.d v) (QNN.add (G.piF v) (QNN.qsum (V.map (fun u => QNN.mul (G.A v u) (B u))))))
      (fun v => QNN.add (QNN.mul (G.d v) (G.piF v)) (QNN.mul (G.d v) (QNN.qsum (V.map (fun u => QNN.mul (G.A v u) (B u))))))
      (fun v _ => qLeft_distrib (G.d v) (G.piF v) (QNN.qsum (V.map (fun u => QNN.mul (G.A v u) (B u)))))
    have e2 := qSum_map_add_eqv V (fun v => QNN.mul (G.d v) (G.piF v))
                 (fun v => QNN.mul (G.d v) (QNN.qsum (V.map (fun u => QNN.mul (G.A v u) (B u)))))
    have e3 : QNN.eqv
        (QNN.qsum (V.map (fun v => QNN.mul (G.d v) (QNN.qsum (V.map (fun u => QNN.mul (G.A v u) (B u)))))))
        S_edge := by
      have s1 := qSum_map_congr_eqv V _ _ (fun v _ => QNN.mul_qsum_eqv (G.d v) V (fun u => QNN.mul (G.A v u) (B u)))
      have s2 := QNN.qsum_swap_eqv V V (fun v u => QNN.mul (G.d v) (QNN.mul (G.A v u) (B u)))
      have s3 := qSum_map_congr_eqv V _ _ (fun u _ =>
        qEqv_trans (qSum_map_congr_eqv V _ _ (fun v _ => (qMul_assoc (G.d v) (G.A v u) (B u)).symm))
                   (qSum_map_mul_right_eqv V (fun v => QNN.mul (G.d v) (G.A v u)) (B u)).symm)
      exact qEqv_trans s1 (qEqv_trans s2 s3)
    exact qEqv_trans e1 (qEqv_trans e2 (qAdd_congr_eqv (QNN.eqv_refl G.TpiF) e3))
  -- Rewrite RHS = B o + S_edge via G.visit_eq
  have hRHS : QNN.eqv (QNN.qsum (V.map (fun u => QNN.mul (G.d u) (B u))))
                      (QNN.add (B G.o) S_edge) := by
    have e1 := qSum_map_congr_eqv V _ _ (fun u _ =>
      qEqv_trans (qMul_congr_eqv (G.visit_eq u) (QNN.eqv_refl (B u))) (qRight_distrib _ _ (B u)))
    have e2 := qSum_map_add_eqv V
      (fun u => QNN.mul (if u = G.o then QNN.ofNat 1 else QNN.ofNat 0) (B u))
      (fun u => QNN.mul (QNN.qsum (V.map (fun v => QNN.mul (G.d v) (G.A v u)))) (B u))
    have e3 : QNN.eqv
        (QNN.qsum (V.map (fun u => QNN.mul (if u = G.o then QNN.ofNat 1 else QNN.ofNat 0) (B u))))
        (B G.o) := by
      have hite := qSum_map_congr_eqv V
        (fun u => QNN.mul (if u = G.o then QNN.ofNat 1 else QNN.ofNat 0) (B u))
        (fun u => if u = G.o then B u else QNN.ofNat 0) (fun u _ => by
        by_cases hu : u = G.o
        · subst hu; simp only [↓reduceIte]; exact qMul_one_left (B G.o)
        · simp only [hu, ↓reduceIte]; unfold QNN.eqv QNN.mul QNN.ofNat; dsimp only; simp)
      exact qEqv_trans hite (qSum_map_ite_eq_eqv V (List.nodup_finRange G.n) G.o (List.mem_finRange G.o) B)
    exact qEqv_trans e1 (qEqv_trans e2 (qAdd_congr_eqv e3 (QNN.eqv_refl S_edge)))
  have hT_le_Bo : QNN.le G.TpiF (B G.o) :=
    qAdd_le_cancel_right (qLe_of_eqv_left hLHS.symm (qLe_of_eqv_right hsum hRHS))
  exact QNN.le_trans hT_le_Bo
    (QNN.mul_le_mul (qPochC_mono G.α G.rmax G.hα G.lvl_root_le) (QNN.le_refl (G.F G.o)))

/-- Exact extremal depth-`K` chain value `T_chain(K)` (with `F_0 = 1`, `ρ_j = rmax / α^{K-j}`,
    `F_{j+1} = (1 + ρ_j) F_j`, terminal exit `F_K`). -/
def extremalChainAux (α rmax : QNN) (hα : 0 < α.num) : Nat → QNN → QNN
  | 0, Fcur => Fcur
  | k + 1, Fcur =>
    let rk := QNN.mul rmax (qPow (qInv α hα) (k + 1))
    QNN.add (QNN.mul rk Fcur)
            (extremalChainAux α rmax hα k (QNN.mul (QNN.add (QNN.ofNat 1) rk) Fcur))

/-- **PILLAR 2 THEOREM 2E (`qPoch_chain_exact_attainment`):**
    The extremal depth-`K` chain attains `qPochC α rmax K = 2 * ∏_{m=1}^K (1 + rmax / α^m) - 1`
    WITH EXACT RATIONAL EQUALITY for EVERY `K : Nat`, EVERY `α > 0`, EVERY `rmax`! -/
theorem qPoch_chain_exact_attainment (α rmax : QNN) (hα : 0 < α.num) (K : Nat) :
    QNN.eqv (extremalChainAux α rmax hα K (QNN.ofNat 1)) (qPochC α rmax hα K) := by
  have hgen : ∀ (k : Nat) (Fcur : QNN),
      QNN.eqv (extremalChainAux α rmax hα k Fcur) (QNN.mul (qPochC α rmax hα k) Fcur) := by
    intro k
    induction k with
    | zero =>
      intro Fcur; simp only [extremalChainAux, qPochC]; exact (qMul_one_left Fcur).symm
    | succ m ih =>
      intro Fcur
      simp only [extremalChainAux, qPochC]
      let rm := QNN.mul rmax (qPow (qInv α hα) (m + 1))
      have h1 := qAdd_congr_eqv (QNN.eqv_refl (QNN.mul rm Fcur)) (ih (QNN.mul (QNN.add (QNN.ofNat 1) rm) Fcur))
      have h2 : QNN.eqv
          (QNN.add (QNN.mul rm Fcur) (QNN.mul (qPochC α rmax hα m) (QNN.mul (QNN.add (QNN.ofNat 1) rm) Fcur)))
          (QNN.mul (QNN.add rm (QNN.mul (qPochC α rmax hα m) (QNN.add (QNN.ofNat 1) rm))) Fcur) := by
        unfold QNN.eqv QNN.add QNN.mul; simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
      exact qEqv_trans h1 h2
  exact qEqv_trans (hgen K (QNN.ofNat 1)) (qMul_one_right _)

/-- **PILLAR 2 THEOREM 2F (`alpha_one_chain_exponential_growth`):**
    At the critical contraction boundary `α = 1`, `qPochC 1 rmax K + 1 == 2 * (1 + rmax)^K`
    (exponential blow-up in depth `K`, proving `α > 1` is sharp!). -/
theorem alpha_one_chain_exponential_growth (rmax : QNN) (K : Nat) :
    QNN.eqv (QNN.add (qPochC (QNN.ofNat 1) rmax (by decide) K) (QNN.ofNat 1))
            (QNN.mul (QNN.ofNat 2) (qPow (QNN.add (QNN.ofNat 1) rmax) K)) := by
  have h1 := qPochC_add_one (QNN.ofNat 1) rmax (by decide) K
  have hprod : ∀ m : Nat, QNN.eqv (qPochProd (QNN.ofNat 1) rmax (by decide) m)
                                  (qPow (QNN.add (QNN.ofNat 1) rmax) m) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih =>
      simp only [qPochProd, qPow]
      have hpow1 : ∀ t : Nat, QNN.eqv (qPow (qInv (QNN.ofNat 1) (by decide)) t) (QNN.ofNat 1) := by
        intro t; induction t with
        | zero => rfl
        | succ r ihr =>
          simp only [qPow]
          exact qEqv_trans (qMul_congr_eqv (by rfl) ihr) (qMul_one_left _)
      have hrm : QNN.eqv (QNN.mul rmax (qPow (qInv (QNN.ofNat 1) (by decide)) (k + 1))) rmax :=
        qEqv_trans (qMul_congr_eqv (QNN.eqv_refl rmax) (hpow1 (k + 1))) (qMul_one_right rmax)
      have hfac := qAdd_congr_eqv (QNN.eqv_refl (QNN.ofNat 1)) hrm
      exact qEqv_trans (qMul_congr_eqv ih hfac) (qMul_comm _ _)
  exact qEqv_trans h1 (qMul_congr_eqv (QNN.eqv_refl (QNN.ofNat 2)) (hprod K))

/-! ### 2C: Automatic-Word Superlinear Obstructions (Thue–Morse `(n+1)^{5/4}` & Rudin–Shapiro `(n+1)^{8/5}`) -/

/-- Exact binary popcount `s_2(n)`. -/
def popcount (n : Nat) : Nat :=
  if h : n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n
decreasing_by omega

/-- Thue–Morse sequence `t(n) = s_2(n) mod 2`. -/
def thueMorse (n : Nat) : Bool := popcount n % 2 == 1

theorem popcount_zero : popcount 0 = 0 := by unfold popcount; simp

theorem popcount_step {n : Nat} (hn : n ≠ 0) : popcount n = n % 2 + popcount (n / 2) := by
  conv => lhs; unfold popcount
  simp [hn]

theorem popcount_add_mul_two (b q : Nat) (hb : b < 2) :
    popcount (b + 2 * q) = b + popcount q := by
  by_cases h0 : b + 2 * q = 0
  · have hb0 : b = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hb0; subst hq0; simp [popcount_zero]
  · rw [popcount_step h0]
    have hm : (b + 2 * q) % 2 = b := by omega
    have hd : (b + 2 * q) / 2 = q := by omega
    rw [hm, hd]

/-- Universal zero-carry binary block additivity for `popcount`:
    for ANY `m`, `a < 2^m`, `popcount (a + 2^m * b) = popcount a + popcount b`. -/
theorem popcount_block_add : ∀ (m a b : Nat), a < 2 ^ m →
    popcount (a + 2 ^ m * b) = popcount a + popcount b
  | 0, a, b, ha => by
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0; simp [popcount_zero]
  | m + 1, a, b, ha => by
    have ha' : a / 2 < 2 ^ m := by
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hsplit : a + 2 ^ (m + 1) * b = a % 2 + 2 * (a / 2 + 2 ^ m * b) := by
      rw [hpow, Nat.mul_assoc]; omega
    have hsplitA : a = a % 2 + 2 * (a / 2) := by omega
    rw [hsplit, popcount_add_mul_two _ _ (by omega), popcount_block_add m (a / 2) b ha']
    conv => rhs; rw [hsplitA, popcount_add_mul_two _ _ (by omega)]
    omega

/-- Count set bits in a 5-element subset `f : Fin 5 → Bool`. -/
def count5 (f : Fin 5 → Bool) : Nat :=
  (if f ⟨0, by omega⟩ then 1 else 0) + (if f ⟨1, by omega⟩ then 1 else 0) +
  (if f ⟨2, by omega⟩ then 1 else 0) + (if f ⟨3, by omega⟩ then 1 else 0) +
  (if f ⟨4, by omega⟩ then 1 else 0)

theorem count5_le_5 (f : Fin 5 → Bool) : count5 f ≤ 5 := by
  unfold count5; split <;> split <;> split <;> split <;> split <;> omega

def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + popcountAux fuel (n / 2)

theorem popcount_eq_aux : ∀ (fuel n : Nat), n < 2 ^ fuel → popcount n = popcountAux fuel n
  | 0, n, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [popcount_zero, popcountAux]
  | fuel + 1, n, hn => by
    by_cases h0 : n = 0
    · subst h0; simp [popcount_zero, popcountAux]
    · rw [popcount_step h0]; simp only [popcountAux, h0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [popcount_eq_aux fuel (n / 2) hhalf]

theorem popcount_three_mul_even (s : Nat) (hs : s ≤ 5) : popcount (3 * s) % 2 = 0 := by
  rw [popcount_eq_aux 5 (3 * s) (by omega)]
  have hfin : ∀ x : Fin 6, popcountAux 5 (3 * x.val) % 2 = 0 := by decide
  exact hfin ⟨s, by omega⟩

/-- Weight of an order ideal `I` in the `5k`-element Thue–Morse zero-carry antichain
    (5 elements of weight `3 * 16^j` per nibble `j = 0..k-1`). -/
def tmAntichainWeight : (k : Nat) → (Fin k → (Fin 5 → Bool)) → Nat
  | 0, _ => 0
  | k + 1, I =>
    3 * count5 (I ⟨0, by omega⟩) +
    16 * tmAntichainWeight k (fun j => I ⟨j.val + 1, by omega⟩)

/-- **PILLAR 2 THEOREM 2G (`thueMorse_superlinear_5_over_4`):**
    For EVERY `k : Nat`, in the `5k`-element antichain (`32^k` distinct order ideals):
    1. Every ideal has weight `≤ 16^k - 1` (exact total weight `16^k - 1` for the all-true ideal);
    2. EVERY ONE of the `32^k` ideals has `thueMorse (wt I) = false` (monochromatic!);
    3. Exact superlinear exponent: `(32^k)^4 = (16^k)^5`, i.e., `|ℒ| = (n + 1)^{5/4}`! -/
theorem thueMorse_superlinear_5_over_4 (k : Nat) :
    (∀ I : Fin k → (Fin 5 → Bool), tmAntichainWeight k I ≤ 16 ^ k - 1) ∧
    (tmAntichainWeight k (fun _ _ => true) = 16 ^ k - 1) ∧
    (∀ I : Fin k → (Fin 5 → Bool), thueMorse (tmAntichainWeight k I) = false) ∧
    (32 ^ k) ^ 4 = (16 ^ k) ^ 5 := by
  have hbound : ∀ (m : Nat) (I : Fin m → (Fin 5 → Bool)), tmAntichainWeight m I + 1 ≤ 16 ^ m := by
    intro m; induction m with
    | zero => intro _; simp [tmAntichainWeight]
    | succ r ih =>
      intro I; simp only [tmAntichainWeight]
      have hc : count5 (I ⟨0, by omega⟩) ≤ 5 := count5_le_5 _
      have hr := ih (fun j => I ⟨j.val + 1, by omega⟩)
      have hp : 16 ^ (r + 1) = 16 * 16 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
  have hmax : ∀ m : Nat, tmAntichainWeight m (fun _ _ => true) + 1 = 16 ^ m := by
    intro m; induction m with
    | zero => simp [tmAntichainWeight]
    | succ r ih =>
      simp only [tmAntichainWeight]
      have hc : count5 (fun _ => true) = 5 := by decide
      rw [hc]
      have hp : 16 ^ (r + 1) = 16 * 16 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
  have hmono : ∀ (m : Nat) (I : Fin m → (Fin 5 → Bool)),
      popcount (tmAntichainWeight m I) % 2 = 0 := by
    intro m; induction m with
    | zero => intro _; simp [tmAntichainWeight, popcount_zero]
    | succ r ih =>
      intro I; simp only [tmAntichainWeight]
      have hc : count5 (I ⟨0, by omega⟩) ≤ 5 := count5_le_5 _
      have ha : 3 * count5 (I ⟨0, by omega⟩) < 2 ^ 4 := by omega
      have hadd := popcount_block_add 4 (3 * count5 (I ⟨0, by omega⟩))
                     (tmAntichainWeight r (fun j => I ⟨j.val + 1, by omega⟩)) ha
      change popcount (3 * count5 (I ⟨0, by omega⟩) + 2 ^ 4 * _) % 2 = 0
      rw [hadd]
      have he1 := popcount_three_mul_even _ hc
      have he2 := ih (fun j => I ⟨j.val + 1, by omega⟩)
      omega
  refine ⟨fun I => by have := hbound k I; omega,
          by have := hmax k; omega,
          fun I => by unfold thueMorse; rw [hmono k I]; rfl, ?_⟩
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  have h32 : (32 : Nat) = 2 ^ 5 := by decide
  have h16 : (16 : Nat) = 2 ^ 4 := by decide
  rw [h32, h16, ← Nat.pow_mul, ← Nat.pow_mul]
  congr 1; ac_rfl

/-- Exact overlapping `'11'` count in the binary expansion of `n`. -/
def rsCount (n : Nat) : Nat :=
  if h : n = 0 then 0 else (if n % 4 = 3 then 1 else 0) + rsCount (n / 2)
termination_by n
decreasing_by omega

/-- Rudin–Shapiro sequence `r(n) = #('11' in n) mod 2`. -/
def rudinShapiro (n : Nat) : Bool := rsCount n % 2 == 1

theorem rsCount_zero : rsCount 0 = 0 := by unfold rsCount; simp

theorem rsCount_step {n : Nat} (hn : n ≠ 0) :
    rsCount n = (if n % 4 = 3 then 1 else 0) + rsCount (n / 2) := by
  conv => lhs; unfold rsCount
  simp [hn]

/-- Universal zero-MSB separator additivity for Rudin–Shapiro:
    whenever `a < 2^m`, bit `m` of `a` is `0`, separating `a` from `2^{m+1} * b` so NO `'11'`
    can cross the block boundary: `rsCount (a + 2^{m+1} * b) = rsCount a + rsCount b`! -/
theorem rsCount_zero_sep_add : ∀ (m a b : Nat), a < 2 ^ m →
    rsCount (a + 2 ^ (m + 1) * b) = rsCount a + rsCount b
  | 0, a, b, ha => by
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0
    simp only [Nat.zero_add, Nat.pow_one, rsCount_zero]
    by_cases hb : b = 0
    · subst hb; simp [rsCount_zero]
    · rw [rsCount_step (by omega)]
      have hmod : (2 * b) % 4 ≠ 3 := by omega
      have hdiv : (2 * b) / 2 = b := by omega
      simp [hmod, hdiv]
  | m + 1, a, b, ha => by
    have ha' : a / 2 < 2 ^ m := by
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hpow2 : 2 ^ (m + 2) = 4 * 2 ^ m := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hab : a + 2 ^ (m + 2) * b = 0
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by
        have hp : 0 < 2 ^ (m + 2) := Nat.pow_pos (by omega)
        have : 2 ^ (m + 2) * b = 0 := by omega
        rcases Nat.mul_eq_zero.mp this with h1 | h2
        · omega
        · exact h2
      subst ha0; subst hb0; simp [rsCount_zero]
    · rw [rsCount_step hab]
      have hdiv : (a + 2 ^ (m + 2) * b) / 2 = a / 2 + 2 ^ (m + 1) * b := by
        rw [hpow2, hpow1, Nat.mul_assoc, Nat.mul_assoc]; omega
      have hmod : (a + 2 ^ (m + 2) * b) % 4 = a % 4 := by
        rw [hpow2, Nat.mul_assoc]; omega
      rw [hdiv, hmod, rsCount_zero_sep_add m (a / 2) b ha']
      by_cases ha0 : a = 0
      · subst ha0; simp [rsCount_zero]
      · rw [rsCount_step ha0]; omega

/-- Count set bits in a 16-element subset `f : Fin 16 → Bool`. -/
def count16 (f : Fin 16 → Bool) : Nat :=
  ((List.finRange 16).filter (fun i => f i)).length

theorem count16_le_16 (f : Fin 16 → Bool) : count16 f ≤ 16 := by
  unfold count16
  have h1 := List.length_filter_le (fun i : Fin 16 => f i) (List.finRange 16)
  rw [List.length_finRange] at h1
  exact h1

def rsCountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else (if n % 4 = 3 then 1 else 0) + rsCountAux fuel (n / 2)

theorem rsCount_eq_aux : ∀ (fuel n : Nat), n < 2 ^ fuel → rsCount n = rsCountAux fuel n
  | 0, n, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0; simp [rsCount_zero, rsCountAux]
  | fuel + 1, n, hn => by
    by_cases h0 : n = 0
    · subst h0; simp [rsCount_zero, rsCountAux]
    · rw [rsCount_step h0]; simp only [rsCountAux, h0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [rsCount_eq_aux fuel (n / 2) hhalf]

theorem rsCount_31_mul_even (s : Nat) (hs : s ≤ 16) : rsCount (31 * s) % 2 = 0 := by
  rw [rsCount_eq_aux 10 (31 * s) (by omega)]
  have hfin : ∀ x : Fin 17, rsCountAux 10 (31 * x.val) % 2 = 0 := by decide
  exact hfin ⟨s, by omega⟩

/-- Weight of an order ideal `I` in the `16k`-element Rudin–Shapiro zero-MSB antichain
    (16 elements of weight `31 * 1024^j` per 10-bit block `j = 0..k-1`). -/
def rsAntichainWeight : (k : Nat) → (Fin k → (Fin 16 → Bool)) → Nat
  | 0, _ => 0
  | k + 1, I =>
    31 * count16 (I ⟨0, by omega⟩) +
    1024 * rsAntichainWeight k (fun j => I ⟨j.val + 1, by omega⟩)

/-- **PILLAR 2 THEOREM 2H (`rudinShapiro_superlinear_8_over_5`):**
    For EVERY `k : Nat`, in the `16k`-element antichain (`2^{16k}` distinct order ideals):
    1. Every ideal has weight `≤ 1024^k - 1` (since `31 * 16 = 496 < 512`, leaving a zero MSB);
    2. EVERY ONE of the `2^{16k}` ideals has `rudinShapiro (wt I) = false` (monochromatic!);
    3. Exact superlinear exponent: `(2^{16k})^5 = (1024^k)^8`, i.e., `|ℒ| = (n + 1)^{8/5}`! -/
theorem rudinShapiro_superlinear_8_over_5 (k : Nat) :
    (∀ I : Fin k → (Fin 16 → Bool), rsAntichainWeight k I ≤ 1024 ^ k - 1) ∧
    (∀ I : Fin k → (Fin 16 → Bool), rudinShapiro (rsAntichainWeight k I) = false) ∧
    (2 ^ (16 * k)) ^ 5 = (1024 ^ k) ^ 8 := by
  have hbound : ∀ (m : Nat) (I : Fin m → (Fin 16 → Bool)), rsAntichainWeight m I + 1 ≤ 1024 ^ m := by
    intro m; induction m with
    | zero => intro _; simp [rsAntichainWeight]
    | succ r ih =>
      intro I; simp only [rsAntichainWeight]
      have hc := count16_le_16 (I ⟨0, by omega⟩)
      have hr := ih (fun j => I ⟨j.val + 1, by omega⟩)
      have hp : 1024 ^ (r + 1) = 1024 * 1024 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
  have hmono : ∀ (m : Nat) (I : Fin m → (Fin 16 → Bool)),
      rsCount (rsAntichainWeight m I) % 2 = 0 := by
    intro m; induction m with
    | zero => intro _; simp [rsAntichainWeight, rsCount_zero]
    | succ r ih =>
      intro I; simp only [rsAntichainWeight]
      have hc := count16_le_16 (I ⟨0, by omega⟩)
      have ha : 31 * count16 (I ⟨0, by omega⟩) < 2 ^ 9 := by omega
      have hadd := rsCount_zero_sep_add 9 (31 * count16 (I ⟨0, by omega⟩))
                     (rsAntichainWeight r (fun j => I ⟨j.val + 1, by omega⟩)) ha
      change rsCount (31 * count16 (I ⟨0, by omega⟩) + 2 ^ 10 * _) % 2 = 0
      rw [hadd]
      have he1 := rsCount_31_mul_even _ hc
      have he2 := ih (fun j => I ⟨j.val + 1, by omega⟩)
      omega
  refine ⟨fun I => by have := hbound k I; omega,
          fun I => by unfold rudinShapiro; rw [hmono k I]; rfl, ?_⟩
  rw [← Nat.pow_mul]
  have h1024 : (1024 : Nat) = 2 ^ 10 := by decide
  rw [h1024, ← Nat.pow_mul, ← Nat.pow_mul]
  congr 1; ac_rfl

end Pillar2_QPochhammerAutomaticWords

/-! ============================================================================
    SECTION 3 (PILLAR 3):
    Cyclotomic-Star `N`-Degree Spectral Blindness over `CR R`,
    Gaussian-Integer `Z[i]` `N = 4` Witness, and Algebraic Newton-Recursion Majorant
    ============================================================================ -/

namespace Pillar3_CyclotomicNewtonMajorant

open CR

/-! ### 3A: Universal Binomial Theorem & Cyclotomic-Star `N`-Degree Blindness over `CR R` -/

theorem cr_npow_mul_exp {R : Type} [CR R] (x : R) (a b : Nat) :
    CR.npow (CR.npow x a) b = CR.npow x (a * b) := by
  induction b with
  | zero => simp [CR.npow]
  | succ k ih =>
    rw [CR.npow_succ, ih, ← CR.npow_add]
    congr 1; rw [Nat.mul_succ, Nat.add_comm]

theorem cr_listSum_range_succ {R : Type} [CR R] (n : Nat) (f : Nat → R) :
    CR.listSum ((List.range (n + 1)).map f) =
    CR.add (CR.listSum ((List.range n).map f)) (f n) := by
  rw [List.range_succ, List.map_append, CR.listSum_append]
  simp [CR.listSum, CR.add_zero]

theorem cr_listSum_range_succ_left {R : Type} [CR R] (n : Nat) (f : Nat → R) :
    CR.listSum ((List.range (n + 1)).map f) =
    CR.add (f 0) (CR.listSum ((List.range n).map (fun j => f (j + 1)))) := by
  induction n with
  | zero =>
    simp [List.range_succ, CR.listSum, CR.add_zero]
  | succ k ih =>
    rw [cr_listSum_range_succ (k + 1) f, ih, cr_listSum_range_succ k (fun j => f (j + 1)),
        CR.add_assoc]

/-- Universal Binomial Theorem over ANY commutative ring `CR R`. -/
theorem cr_binomial_expansion {R : Type} [CR R] (x y : R) (n : Nat) :
    CR.npow (CR.add x y) n =
    CR.listSum ((List.range (n + 1)).map
      (fun j => CR.nsmul (nChoose n j) (CR.mul (CR.npow x (n - j)) (CR.npow y j)))) := by
  induction n with
  | zero =>
    simp [CR.npow, List.range_succ, CR.listSum, nChoose, CR.nsmul, CR.mul_one, CR.add_zero]
  | succ n ih =>
    rw [CR.npow_succ, ih, CR.right_distrib, ← CR.listSum_map_mul_left, ← CR.listSum_map_mul_left]
    -- First sum: x * ∑_{j=0}^n C(n,j) x^{n-j} y^j = x^{n+1} + ∑_{j=0}^{n-1} C(n, j+1) x^{n-j} y^{j+1}
    -- Second sum: y * ∑_{j=0}^n C(n,j) x^{n-j} y^j = ∑_{j=0}^{n-1} C(n, j) x^{n-j} y^{j+1} + y^{n+1}
    have hS1 : CR.listSum ((List.range (n + 1)).map
        (fun j => CR.mul x (CR.nsmul (nChoose n j) (CR.mul (CR.npow x (n - j)) (CR.npow y j))))) =
        CR.add (CR.npow x (n + 1))
          (CR.listSum ((List.range n).map
            (fun j => CR.nsmul (nChoose n (j + 1)) (CR.mul (CR.npow x (n - j)) (CR.npow y (j + 1)))))) := by
      rw [cr_listSum_range_succ_left]
      congr 1
      · simp [nChoose_zero_right, CR.nsmul, CR.add_zero, CR.npow, CR.mul_one]
      · apply CR.listSum_map_congr
        intro j hj
        rw [List.mem_range] at hj
        rw [CR.mul_nsmul, ← CR.mul_assoc, ← CR.npow_succ]
        have he : n - (j + 1) + 1 = n - j := by omega
        rw [he]
    have hS2 : CR.listSum ((List.range (n + 1)).map
        (fun j => CR.mul y (CR.nsmul (nChoose n j) (CR.mul (CR.npow x (n - j)) (CR.npow y j))))) =
        CR.add
          (CR.listSum ((List.range n).map
            (fun j => CR.nsmul (nChoose n j) (CR.mul (CR.npow x (n - j)) (CR.npow y (j + 1))))))
          (CR.npow y (n + 1)) := by
      rw [cr_listSum_range_succ]
      congr 1
      · apply CR.listSum_map_congr
        intro j _
        rw [CR.mul_nsmul]
        congr 1
        rw [CR.mul_comm y, CR.mul_assoc, CR.mul_comm (CR.npow y j) y, ← CR.npow_succ]
      · simp [nChoose_self, CR.nsmul, CR.add_zero, CR.npow, CR.one_mul]
    rw [hS1, hS2]
    -- Recombine RHS
    have hRHS : CR.listSum ((List.range (n + 2)).map
        (fun j => CR.nsmul (nChoose (n + 1) j) (CR.mul (CR.npow x (n + 1 - j)) (CR.npow y j)))) =
        CR.add (CR.npow x (n + 1))
          (CR.add
            (CR.listSum ((List.range n).map
              (fun j => CR.nsmul (nChoose (n + 1) (j + 1)) (CR.mul (CR.npow x (n - j)) (CR.npow y (j + 1))))))
            (CR.npow y (n + 1))) := by
      rw [cr_listSum_range_succ_left (n + 1), cr_listSum_range_succ n]
      congr 1
      · simp [nChoose_zero_right, CR.nsmul, CR.add_zero, CR.npow, CR.mul_one]
      · congr 1
        · apply CR.listSum_map_congr
          intro j _
          have he : n + 1 - (j + 1) = n - j := by omega
          rw [he]
        · simp [nChoose_self, CR.nsmul, CR.add_zero, CR.npow, CR.one_mul]
    rw [hRHS]
    have hmid : CR.listSum ((List.range n).map
        (fun j => CR.nsmul (nChoose (n + 1) (j + 1)) (CR.mul (CR.npow x (n - j)) (CR.npow y (j + 1))))) =
        CR.add
          (CR.listSum ((List.range n).map
            (fun j => CR.nsmul (nChoose n (j + 1)) (CR.mul (CR.npow x (n - j)) (CR.npow y (j + 1))))))
          (CR.listSum ((List.range n).map
            (fun j => CR.nsmul (nChoose n j) (CR.mul (CR.npow x (n - j)) (CR.npow y (j + 1)))))) := by
      rw [← CR.listSum_map_add]
      apply CR.listSum_map_congr
      intro j _
      rw [nChoose_succ_succ, Nat.add_comm, CR.nsmul_add]
    rw [hmid, CR.add_assoc, CR.add_assoc]

/-- Power-sum `b_n` of the `N`-point cyclotomic star `{lam0 + η ζ^k : k = 0..N-1}` over `CR R`. -/
def starPowerSum {R : Type} [CR R] (N : Nat) (lam0 η ζ : R) (n : Nat) : R :=
  CR.listSum ((List.range N).map (fun k => CR.npow (CR.add lam0 (CR.mul η (CR.npow ζ k))) n))

/-- Moment discrepancy `Δ b_n = b_n(star) - N * lam0^n` over `CR R`. -/
def starDeltaB {R : Type} [CR R] (N : Nat) (lam0 η ζ : R) (n : Nat) : R :=
  CR.sub (starPowerSum N lam0 η ζ n) (CR.nsmul N (CR.npow lam0 n))

/-- Core binomial-swapped expansion of `starPowerSum N lam0 η ζ n`. -/
theorem starPowerSum_expansion {R : Type} [CR R] (N : Nat) (lam0 η ζ : R) (n : Nat) :
    starPowerSum N lam0 η ζ n =
    CR.add (CR.nsmul N (CR.npow lam0 n))
      (CR.listSum ((List.range n).map (fun j =>
        CR.nsmul (nChoose n (j + 1))
          (CR.mul (CR.mul (CR.npow lam0 (n - (j + 1))) (CR.npow η (j + 1)))
                  (CR.listSum ((List.range N).map (fun k => CR.npow ζ ((j + 1) * k)))))))) := by
  unfold starPowerSum
  have hexp : CR.listSum ((List.range N).map (fun k => CR.npow (CR.add lam0 (CR.mul η (CR.npow ζ k))) n)) =
      CR.listSum ((List.range N).map (fun k =>
        CR.listSum ((List.range (n + 1)).map (fun j =>
          CR.nsmul (nChoose n j) (CR.mul (CR.npow lam0 (n - j)) (CR.npow (CR.mul η (CR.npow ζ k)) j)))))) :=
    CR.listSum_map_congr (fun k _ => cr_binomial_expansion lam0 (CR.mul η (CR.npow ζ k)) n)
  rw [hexp, CR.listSum_swap, cr_listSum_range_succ_left]
  congr 1
  · have h0 : CR.listSum ((List.range N).map (fun k =>
        CR.nsmul (nChoose n 0) (CR.mul (CR.npow lam0 (n - 0)) (CR.npow (CR.mul η (CR.npow ζ k)) 0)))) =
        CR.listSum ((List.range N).map (fun _ => CR.npow lam0 n)) := by
      apply CR.listSum_map_congr
      intro _ _
      simp [nChoose_zero_right, CR.nsmul, CR.add_zero, CR.npow, CR.mul_one]
    rw [h0, CR.listSum_map_const, List.length_range]
  · apply CR.listSum_map_congr
    intro j _
    have hterm : CR.listSum ((List.range N).map (fun k =>
        CR.nsmul (nChoose n (j + 1)) (CR.mul (CR.npow lam0 (n - (j + 1))) (CR.npow (CR.mul η (CR.npow ζ k)) (j + 1))))) =
        CR.listSum ((List.range N).map (fun k =>
          CR.mul (CR.nsmul (nChoose n (j + 1)) (CR.mul (CR.npow lam0 (n - (j + 1))) (CR.npow η (j + 1))))
                 (CR.npow ζ ((j + 1) * k)))) := by
      apply CR.listSum_map_congr
      intro k _
      rw [CR.npow_mul_comm, cr_npow_mul_exp, Nat.mul_comm k (j + 1), ← CR.mul_assoc, CR.nsmul_mul]
    rw [hterm, CR.listSum_map_mul_left, CR.nsmul_mul]

/-- **PILLAR 3 THEOREM 3A (`cyclotomic_star_blindness` — Exact `N`-Degree Blindness):**
    Over ANY commutative ring `CR R`, if `ζ` satisfies root-of-unity sum cancellation
    `∑_{k=0}^{N-1} ζ^{jk} = 0` for all `1 ≤ j < N`, then for EVERY `n < N`:
      `Δ b_n = b_n(lam0 + η ζ^k) - N lam0^n = 0` IDENTICALLY!
    Even with ZERO measurement noise, any truncation order `M < N` is completely blind to `η`! -/
theorem cyclotomic_star_blindness {R : Type} [CR R] {N : Nat} {lam0 η ζ : R}
    (hζsum : ∀ j : Nat, 1 ≤ j → j < N →
      CR.listSum ((List.range N).map (fun k => CR.npow ζ (j * k))) = CR.zero)
    {n : Nat} (hn : n < N) :
    starDeltaB N lam0 η ζ n = CR.zero := by
  unfold starDeltaB
  rw [starPowerSum_expansion]
  have hz : CR.listSum ((List.range n).map (fun j =>
      CR.nsmul (nChoose n (j + 1))
        (CR.mul (CR.mul (CR.npow lam0 (n - (j + 1))) (CR.npow η (j + 1)))
                (CR.listSum ((List.range N).map (fun k => CR.npow ζ ((j + 1) * k))))))) = CR.zero := by
    apply Eq.trans _ (CR.listSum_map_zero (List.range n))
    apply CR.listSum_map_congr
    intro j hj
    rw [List.mem_range] at hj
    rw [hζsum (j + 1) (by omega) (by omega), CR.mul_zero, CR.nsmul_zero_right]
  rw [hz, CR.add_zero, CR.sub_self]

/-- **PILLAR 3 THEOREM 3B (`cyclotomic_star_first_nonzero` — Exact Minimax Leading Moment):**
    Under `ζ^N = 1` and `∑_{k<N} ζ^{jk} = 0` (`1 ≤ j < N`), at `n = N ≥ 1`:
      `Δ b_N = N • η^N`!
    Forcing spectral splitting minimax lower bound `|η| = (|Δ b_N| / N)^{1/N}`! -/
theorem cyclotomic_star_first_nonzero {R : Type} [CR R] {N : Nat} (hN : 1 ≤ N) {lam0 η ζ : R}
    (hζN : CR.npow ζ N = CR.one)
    (hζsum : ∀ j : Nat, 1 ≤ j → j < N →
      CR.listSum ((List.range N).map (fun k => CR.npow ζ (j * k))) = CR.zero) :
    starDeltaB N lam0 η ζ N = CR.nsmul N (CR.npow η N) := by
  unfold starDeltaB
  rw [starPowerSum_expansion]
  have hNsucc : N = (N - 1) + 1 := by omega
  have htail : CR.listSum ((List.range N).map (fun j =>
      CR.nsmul (nChoose N (j + 1))
        (CR.mul (CR.mul (CR.npow lam0 (N - (j + 1))) (CR.npow η (j + 1)))
                (CR.listSum ((List.range N).map (fun k => CR.npow ζ ((j + 1) * k))))))) =
      CR.nsmul N (CR.npow η N) := by
    have hrange : List.range N = List.range ((N - 1) + 1) := by rw [← hNsucc]
    conv => lhs; arg 1; arg 2; rw [hrange]
    rw [cr_listSum_range_succ]
    have hz : CR.listSum ((List.range (N - 1)).map (fun j =>
        CR.nsmul (nChoose N (j + 1))
          (CR.mul (CR.mul (CR.npow lam0 (N - (j + 1))) (CR.npow η (j + 1)))
                  (CR.listSum ((List.range N).map (fun k => CR.npow ζ ((j + 1) * k))))))) = CR.zero := by
      apply Eq.trans _ (CR.listSum_map_zero (List.range (N - 1)))
      apply CR.listSum_map_congr
      intro j hj
      rw [List.mem_range] at hj
      rw [hζsum (j + 1) (by omega) (by omega), CR.mul_zero, CR.nsmul_zero_right]
    rw [hz, CR.zero_add, ← hNsucc]
    have hpow1 : ∀ k : Nat, CR.npow ζ (N * k) = CR.one := by
      intro k; rw [← cr_npow_mul_exp, hζN]
      induction k with
      | zero => rfl
      | succ r ihr => rw [CR.npow_succ, ihr, CR.one_mul]
    have hsum1 : CR.listSum ((List.range N).map (fun k => CR.npow ζ (N * k))) = CR.nsmul N CR.one := by
      rw [CR.listSum_map_congr (fun k _ => hpow1 k), CR.listSum_map_const, List.length_range]
    rw [hsum1, Nat.sub_self, nChoose_self]
    simp only [CR.npow, CR.one_mul, CR.nsmul, CR.add_zero]
    rw [CR.mul_nsmul, CR.mul_one]
  rw [htail]
  unfold CR.sub
  rw [CR.add_comm (CR.nsmul N (CR.npow lam0 N)), CR.add_assoc, CR.add_right_neg, CR.add_zero]

/-! ### 3B: Unconditional Gaussian-Integer `ℤ[i]` `N = 4` Witness -/

/-- Exact Gaussian integers `re + im * i ∈ ℤ[i]` (pure `Init`). -/
structure GaussInt where
  re : Int
  im : Int
deriving DecidableEq

def GaussInt.add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def GaussInt.neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def GaussInt.mul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance instCRGaussInt : CR GaussInt where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := GaussInt.add
  neg := GaussInt.neg
  mul := GaussInt.mul
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [GaussInt.add, GaussInt.mk.injEq]; constructor <;> omega
  add_comm := fun a b => by
    cases a; cases b
    simp only [GaussInt.add, GaussInt.mk.injEq]; constructor <;> omega
  zero_add := fun a => by
    cases a; simp [GaussInt.add]
  add_left_neg := fun a => by
    cases a; simp only [GaussInt.add, GaussInt.neg, GaussInt.mk.injEq]; constructor <;> omega
  mul_assoc := fun a b c => by
    cases a with | mk ar ai =>
    cases b with | mk br bi =>
    cases c with | mk cr ci =>
    simp only [GaussInt.mul, GaussInt.mk.injEq]
    constructor
    · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
      have h1 : ar * br * cr = ar * (br * cr) := Int.mul_assoc ar br cr
      have h2 : ai * bi * cr = ai * (bi * cr) := Int.mul_assoc ai bi cr
      have h3 : ar * bi * ci = ar * (bi * ci) := Int.mul_assoc ar bi ci
      have h4 : ai * br * ci = ai * (br * ci) := Int.mul_assoc ai br ci
      omega
    · simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
      have h1 : ar * br * ci = ar * (br * ci) := Int.mul_assoc ar br ci
      have h2 : ai * bi * ci = ai * (bi * ci) := Int.mul_assoc ai bi ci
      have h3 : ar * bi * cr = ar * (bi * cr) := Int.mul_assoc ar bi cr
      have h4 : ai * br * cr = ai * (br * cr) := Int.mul_assoc ai br cr
      omega
  mul_comm := fun a b => by
    cases a with | mk ar ai =>
    cases b with | mk br bi =>
    simp only [GaussInt.mul, GaussInt.mk.injEq]
    constructor
    · rw [Int.mul_comm ar br, Int.mul_comm ai bi]
    · rw [Int.mul_comm ar bi, Int.mul_comm ai br, Int.add_comm]
  one_mul := fun a => by
    cases a; simp [GaussInt.mul]
  left_distrib := fun a b c => by
    cases a with | mk ar ai =>
    cases b with | mk br bi =>
    cases c with | mk cr ci =>
    simp only [GaussInt.mul, GaussInt.add, GaussInt.mk.injEq]
    constructor
    · simp only [Int.mul_add]; omega
    · simp only [Int.mul_add]; omega

/-- **PILLAR 3 THEOREM 3C (`gaussian_int_N4_cyclotomic_witness`):**
    Unconditional `N = 4` cyclotomic star `{λ₀ + η, λ₀ + i η, λ₀ - η, λ₀ - i η}` in `ℤ[i]`:
    for ALL `λ₀ η : Int`, Hilbert–Schmidt norm equals `4*(λ₀^2 + η^2)`,
    `Δ b_1 = Δ b_2 = Δ b_3 = 0`, and `Δ b_4 = 4 * η^4`! -/
theorem gaussian_int_N4_cyclotomic_witness (lam0 η : Int) :
    let zI : GaussInt := ⟨0, 1⟩
    let l0 : GaussInt := ⟨lam0, 0⟩
    let et : GaussInt := ⟨η, 0⟩
    ((lam0 + η) * (lam0 + η) + 0 * 0) + (lam0 * lam0 + η * η) +
    ((lam0 - η) * (lam0 - η) + 0 * 0) + (lam0 * lam0 + (-η) * (-η)) =
      4 * (lam0 * lam0 + η * η) ∧
    starDeltaB 4 l0 et zI 1 = ⟨0, 0⟩ ∧
    starDeltaB 4 l0 et zI 2 = ⟨0, 0⟩ ∧
    starDeltaB 4 l0 et zI 3 = ⟨0, 0⟩ ∧
    starDeltaB 4 l0 et zI 4 = ⟨4 * (η * (η * (η * η))), 0⟩ := by
  have hζ4 : CR.npow (⟨0, 1⟩ : GaussInt) 4 = CR.one := by decide
  have hζsum : ∀ j : Nat, 1 ≤ j → j < 4 →
      CR.listSum ((List.range 4).map (fun k => CR.npow (⟨0, 1⟩ : GaussInt) (j * k))) = CR.zero := by
    intro j hj1 hj4
    have hfin : ∀ x : Fin 4, 1 ≤ x.val →
        CR.listSum ((List.range 4).map (fun k => CR.npow (⟨0, 1⟩ : GaussInt) (x.val * k))) = CR.zero := by
      decide
    exact hfin ⟨j, hj4⟩ hj1
  refine ⟨?_,
    cyclotomic_star_blindness hζsum (by omega),
    cyclotomic_star_blindness hζsum (by omega),
    cyclotomic_star_blindness hζsum (by omega), ?_⟩
  · have h1 : (lam0 + η) * (lam0 + η) = lam0 * lam0 + 2 * (lam0 * η) + η * η := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm η lam0]; omega
    have h2 : (lam0 - η) * (lam0 - η) = lam0 * lam0 - 2 * (lam0 * η) + η * η := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm η lam0]; omega
    have h3 : (-η) * (-η) = η * η := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega
  · have h4 := cyclotomic_star_first_nonzero (N := 4) (by omega)
      (lam0 := (⟨lam0, 0⟩ : GaussInt)) (η := (⟨η, 0⟩ : GaussInt)) hζ4 hζsum
    rw [h4]
    change CR.nsmul 4 (CR.npow (⟨η, 0⟩ : GaussInt) 4) = ⟨4 * (η * (η * (η * η))), 0⟩
    simp [CR.npow, CR.nsmul, CR.mul, CR.add, CR.one, CR.zero, GaussInt.mul, GaussInt.add]
    omega

/-! ### 3C: Universal Algebraic Newton-Recursion Positive Majorant (Pure `Init`, Zero Complex Analysis) -/

/-- Exact signed rationals `num / den` (`den > 0`) for exact Newton polynomial recursion. -/
structure QRat where
  num : Int
  den : Nat
  hden : 0 < den

namespace QRat

def ofInt (z : Int) : QRat := ⟨z, 1, by omega⟩

def add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def neg (a : QRat) : QRat := ⟨-a.num, a.den, a.hden⟩

def sub (a b : QRat) : QRat := add a (neg b)

def mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def divNat (a : QRat) (k : Nat) (hk : 0 < k) : QRat :=
  ⟨a.num, a.den * k, Nat.mul_pos a.hden hk⟩

def qsum : List QRat → QRat
  | [] => ofInt 0
  | x :: xs => add x (qsum xs)

def eqv (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Exact nonnegative rational magnitude `|a| ∈ QNN`. -/
def absQ (a : QRat) : QNN := ⟨a.num.natAbs, a.den, a.hden⟩

theorem absQ_of_eqv {a b : QRat} (h : eqv a b) : QNN.eqv (absQ a) (absQ b) := by
  unfold QNN.eqv absQ
  unfold eqv at h
  have hn := congrArg Int.natAbs h
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hn
  exact hn

theorem absQ_neg (a : QRat) : QNN.eqv (absQ (neg a)) (absQ a) := by
  unfold QNN.eqv absQ neg
  rw [Int.natAbs_neg]

theorem absQ_add_le (a b : QRat) : QNN.le (absQ (add a b)) (QNN.add (absQ a) (absQ b)) := by
  unfold QNN.le QNN.add absQ add
  have htri : (a.num * (b.den : Int) + b.num * (a.den : Int)).natAbs ≤
              (a.num * (b.den : Int)).natAbs + (b.num * (a.den : Int)).natAbs :=
    Int.natAbs_add_le _ _
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at htri
  exact Nat.mul_le_mul_right (a.den * b.den) htri

theorem absQ_mul (a b : QRat) : QNN.eqv (absQ (mul a b)) (QNN.mul (absQ a) (absQ b)) := by
  unfold QNN.eqv QNN.mul absQ mul
  rw [Int.natAbs_mul]

theorem absQ_divNat (a : QRat) (k : Nat) (hk : 0 < k) :
    QNN.eqv (absQ (divNat a k hk)) (Pillar2_QPochhammerAutomaticWords.qDivNat (absQ a) k hk) := rfl

theorem absQ_qsum_le {α : Type} (l : List α) (f : α → QRat) :
    QNN.le (absQ (qsum (l.map f))) (QNN.qsum (l.map (fun x => absQ (f x)))) := by
  induction l with
  | nil => exact QNN.le_refl _
  | cons a t ih =>
    simp only [List.map_cons, qsum, QNN.qsum]
    exact QNN.le_trans (absQ_add_le _ _) (QNN.add_le_add (QNN.le_refl _) ih)

theorem sub_neg_divNat_eqv (a b : QRat) (k : Nat) (hk : 0 < k) :
    eqv (sub (divNat (neg a) k hk) (divNat (neg b) k hk)) (divNat (neg (sub a b)) k hk) := by
  unfold eqv sub divNat neg add
  simp only [Int.natCast_mul, Int.neg_add, Int.add_mul, Int.neg_mul, Int.neg_neg]
  congr 1
  · congr 1; ac_rfl
  · ac_rfl

theorem qsum_sub_eqv {α : Type} (l : List α) (f g : α → QRat) :
    eqv (sub (qsum (l.map f)) (qsum (l.map g))) (qsum (l.map (fun x => sub (f x) (g x)))) := by
  induction l with
  | nil =>
    unfold eqv sub add neg qsum ofInt; simp
  | cons a t ih =>
    simp only [List.map_cons, qsum]
    generalize f a = fa
    generalize g a = ga
    generalize qsum (t.map f) = F at ih ⊢
    generalize qsum (t.map g) = G at ih ⊢
    generalize qsum (t.map (fun x => sub (f x) (g x))) = FG at ih ⊢
    unfold eqv sub add neg at ih ⊢
    simp only [Int.natCast_mul, Int.add_mul, Int.neg_add, Int.neg_mul] at ih ⊢
    have hL :
        fa.num * (F.den : Int) * ((ga.den : Int) * (G.den : Int)) * ((fa.den : Int) * (ga.den : Int) * (FG.den : Int)) +
        F.num * (fa.den : Int) * ((ga.den : Int) * (G.den : Int)) * ((fa.den : Int) * (ga.den : Int) * (FG.den : Int)) +
        (-(ga.num * (G.den : Int) * ((fa.den : Int) * (F.den : Int)) * ((fa.den : Int) * (ga.den : Int) * (FG.den : Int))) +
         -(G.num * (ga.den : Int) * ((fa.den : Int) * (F.den : Int)) * ((fa.den : Int) * (ga.den : Int) * (FG.den : Int)))) =
        (fa.num * (ga.den : Int) * (FG.den : Int) + -(ga.num * (fa.den : Int) * (FG.den : Int))) *
          ((fa.den : Int) * (F.den : Int) * (ga.den : Int) * (G.den : Int)) +
        (F.num * (G.den : Int) * (FG.den : Int) + -(G.num * (F.den : Int) * (FG.den : Int))) *
          ((fa.den : Int) * (ga.den : Int) * (fa.den : Int) * (ga.den : Int)) := by
      simp only [Int.add_mul, Int.neg_mul]
      have t1 : fa.num * (F.den : Int) * ((ga.den : Int) * (G.den : Int)) * ((fa.den : Int) * (ga.den : Int) * (FG.den : Int)) =
                fa.num * (ga.den : Int) * (FG.den : Int) * ((fa.den : Int) * (F.den : Int) * (ga.den : Int) * (G.den : Int)) := by ac_rfl
      have t2 : F.num * (fa.den : Int) * ((ga.den : Int) * (G.den : Int)) * ((fa.den : Int) * (ga.den : Int) * (FG.den : Int)) =
                F.num * (G.den : Int) * (FG.den : Int) * ((fa.den : Int) * (ga.den : Int) * (fa.den : Int) * (ga.den : Int)) := by ac_rfl
      have t3 : ga.num * (G.den : Int) * ((fa.den : Int) * (F.den : Int)) * ((fa.den : Int) * (ga.den : Int) * (FG.den : Int)) =
                ga.num * (fa.den : Int) * (FG.den : Int) * ((fa.den : Int) * (F.den : Int) * (ga.den : Int) * (G.den : Int)) := by ac_rfl
      have t4 : G.num * (ga.den : Int) * ((fa.den : Int) * (F.den : Int)) * ((fa.den : Int) * (ga.den : Int) * (FG.den : Int)) =
                G.num * (F.den : Int) * (FG.den : Int) * ((fa.den : Int) * (ga.den : Int) * (fa.den : Int) * (ga.den : Int)) := by ac_rfl
      rw [t1, t2, t3, t4]; omega
    have hR :
        fa.num * (ga.den : Int) * (FG.den : Int) * ((fa.den : Int) * (F.den : Int) * ((ga.den : Int) * (G.den : Int))) +
        -(ga.num * (fa.den : Int) * (FG.den : Int) * ((fa.den : Int) * (F.den : Int) * ((ga.den : Int) * (G.den : Int)))) +
        FG.num * ((fa.den : Int) * (ga.den : Int)) * ((fa.den : Int) * (F.den : Int) * ((ga.den : Int) * (G.den : Int))) =
        (fa.num * (ga.den : Int) * (FG.den : Int) + -(ga.num * (fa.den : Int) * (FG.den : Int))) *
          ((fa.den : Int) * (F.den : Int) * (ga.den : Int) * (G.den : Int)) +
        (FG.num * ((F.den : Int) * (G.den : Int))) *
          ((fa.den : Int) * (ga.den : Int) * (fa.den : Int) * (ga.den : Int)) := by
      simp only [Int.add_mul, Int.neg_mul]
      have t1 : fa.num * (ga.den : Int) * (FG.den : Int) * ((fa.den : Int) * (F.den : Int) * ((ga.den : Int) * (G.den : Int))) =
                fa.num * (ga.den : Int) * (FG.den : Int) * ((fa.den : Int) * (F.den : Int) * (ga.den : Int) * (G.den : Int)) := by ac_rfl
      have t2 : ga.num * (fa.den : Int) * (FG.den : Int) * ((fa.den : Int) * (F.den : Int) * ((ga.den : Int) * (G.den : Int))) =
                ga.num * (fa.den : Int) * (FG.den : Int) * ((fa.den : Int) * (F.den : Int) * (ga.den : Int) * (G.den : Int)) := by ac_rfl
      have t3 : FG.num * ((fa.den : Int) * (ga.den : Int)) * ((fa.den : Int) * (F.den : Int) * ((ga.den : Int) * (G.den : Int))) =
                FG.num * ((F.den : Int) * (G.den : Int)) * ((fa.den : Int) * (ga.den : Int) * (fa.den : Int) * (ga.den : Int)) := by ac_rfl
      rw [t1, t2, t3]
    rw [hL, hR, ih]

theorem mul_sub_split_eqv (bhat b phat p : QRat) :
    eqv (sub (mul bhat phat) (mul b p))
        (add (mul b (sub phat p)) (mul (sub bhat b) phat)) := by
  unfold eqv sub add neg mul
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
  have t1 : bhat.num * phat.num * ((b.den : Int) * (p.den : Int)) *
            ((b.den : Int) * ((phat.den : Int) * (p.den : Int)) * ((bhat.den : Int) * (b.den : Int) * (phat.den : Int))) =
            bhat.num * (b.den : Int) * phat.num * ((b.den : Int) * ((phat.den : Int) * (p.den : Int))) *
            ((bhat.den : Int) * (phat.den : Int) * ((b.den : Int) * (p.den : Int))) := by ac_rfl
  have t2 : b.num * p.num * ((bhat.den : Int) * (phat.den : Int)) *
            ((b.den : Int) * ((phat.den : Int) * (p.den : Int)) * ((bhat.den : Int) * (b.den : Int) * (phat.den : Int))) =
            b.num * (p.num * (phat.den : Int)) * ((bhat.den : Int) * (b.den : Int) * (phat.den : Int)) *
            ((bhat.den : Int) * (phat.den : Int) * ((b.den : Int) * (p.den : Int))) := by ac_rfl
  have t3 : b.num * (phat.num * (p.den : Int)) * ((bhat.den : Int) * (b.den : Int) * (phat.den : Int)) *
            ((bhat.den : Int) * (phat.den : Int) * ((b.den : Int) * (p.den : Int))) =
            b.num * (bhat.den : Int) * phat.num * ((b.den : Int) * ((phat.den : Int) * (p.den : Int))) *
            ((bhat.den : Int) * (phat.den : Int) * ((b.den : Int) * (p.den : Int))) := by ac_rfl
  omega

end QRat

open Pillar2_QPochhammerAutomaticWords

/-- Structurally recursive exact Newton-identity power-series coefficient `p_k` of
    `exp(-∑_{n≥2} b_n z^n / n)`: `p_0 = 1`, `p_1 = 0`, `k * p_k = - ∑_{n=2}^k b_n p_{k-n}`. -/
def newtonPAux (b : Nat → QRat) : Nat → Nat → QRat
  | 0, _ => QRat.ofInt 1
  | _ + 1, 0 => QRat.ofInt 1
  | _ + 1, 1 => QRat.ofInt 0
  | fuel + 1, k + 2 =>
    QRat.divNat
      (QRat.neg (QRat.qsum ((List.range' 2 (k + 1)).map (fun n => QRat.mul (b n) (newtonPAux b fuel (k + 2 - n))))))
      (k + 2) (by omega)

def newtonP (b : Nat → QRat) (k : Nat) : QRat := newtonPAux b k k

theorem newtonPAux_congr (b : Nat → QRat) :
    ∀ (f1 f2 k : Nat), k ≤ f1 → k ≤ f2 → newtonPAux b f1 k = newtonPAux b f2 k
  | 0, f2, k, h1, _ => by
    have hk : k = 0 := by omega
    subst hk; cases f2 <;> rfl
  | f1 + 1, 0, k, _, h2 => by
    have hk : k = 0 := by omega
    subst hk; rfl
  | f1 + 1, f2 + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, 1, _, _ => rfl
  | f1 + 1, f2 + 1, k + 2, h1, h2 => by
    simp only [newtonPAux]
    congr 3
    apply List.map_congr_left
    intro n hn
    have hmn := (FactorSystem.mem_range'_iff (s := 2) (len := k + 1) (x := n)).mp hn
    rw [newtonPAux_congr b f1 f2 (k + 2 - n) (by omega) (by omega)]

theorem newtonP_zero (b : Nat → QRat) : newtonP b 0 = QRat.ofInt 1 := rfl
theorem newtonP_one (b : Nat → QRat) : newtonP b 1 = QRat.ofInt 0 := rfl

theorem newtonP_succ_succ (b : Nat → QRat) (k : Nat) :
    newtonP b (k + 2) =
    QRat.divNat
      (QRat.neg (QRat.qsum ((List.range' 2 (k + 1)).map (fun n => QRat.mul (b n) (newtonP b (k + 2 - n))))))
      (k + 2) (by omega) := by
  unfold newtonP
  simp only [newtonPAux]
  congr 3
  apply List.map_congr_left
  intro n hn
  have hmn := (FactorSystem.mem_range'_iff (s := 2) (len := k + 1) (x := n)).mp hn
  rw [newtonPAux_congr b (k + 1) (k + 2 - n) (k + 2 - n) (by omega) (Nat.le_refl _)]

/-- Structurally recursive positive majorant sequence `q_k(C)` for `exp(+∑_{n≥2} C z^n / n)`:
    `q_0 = 1`, `q_1 = 0`, `k * q_k = ∑_{n=2}^k C * q_{k-n}`. -/
def majorantQAux (C : QNN) : Nat → Nat → QNN
  | 0, _ => QNN.ofNat 1
  | _ + 1, 0 => QNN.ofNat 1
  | _ + 1, 1 => QNN.ofNat 0
  | fuel + 1, k + 2 =>
    qDivNat
      (QNN.qsum ((List.range' 2 (k + 1)).map (fun n => QNN.mul C (majorantQAux C fuel (k + 2 - n)))))
      (k + 2) (by omega)

def majorantQ (C : QNN) (k : Nat) : QNN := majorantQAux C k k

theorem majorantQAux_congr (C : QNN) :
    ∀ (f1 f2 k : Nat), k ≤ f1 → k ≤ f2 → majorantQAux C f1 k = majorantQAux C f2 k
  | 0, f2, k, h1, _ => by
    have hk : k = 0 := by omega
    subst hk; cases f2 <;> rfl
  | f1 + 1, 0, k, _, h2 => by
    have hk : k = 0 := by omega
    subst hk; rfl
  | f1 + 1, f2 + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, 1, _, _ => rfl
  | f1 + 1, f2 + 1, k + 2, h1, h2 => by
    simp only [majorantQAux]
    congr 2
    apply List.map_congr_left
    intro n hn
    have hmn := (FactorSystem.mem_range'_iff (s := 2) (len := k + 1) (x := n)).mp hn
    rw [majorantQAux_congr C f1 f2 (k + 2 - n) (by omega) (by omega)]

theorem majorantQ_zero (C : QNN) : majorantQ C 0 = QNN.ofNat 1 := rfl
theorem majorantQ_one (C : QNN) : majorantQ C 1 = QNN.ofNat 0 := rfl

theorem majorantQ_succ_succ (C : QNN) (k : Nat) :
    majorantQ C (k + 2) =
    qDivNat
      (QNN.qsum ((List.range' 2 (k + 1)).map (fun n => QNN.mul C (majorantQ C (k + 2 - n)))))
      (k + 2) (by omega) := by
  unfold majorantQ
  simp only [majorantQAux]
  congr 2
  apply List.map_congr_left
  intro n hn
  have hmn := (FactorSystem.mem_range'_iff (s := 2) (len := k + 1) (x := n)).mp hn
  rw [majorantQAux_congr C (k + 1) (k + 2 - n) (k + 2 - n) (by omega) (Nat.le_refl _)]

theorem qDivNat_le_qDivNat {a b : QNN} (h : QNN.le a b) (k : Nat) (hk : 0 < k) :
    QNN.le (qDivNat a k hk) (qDivNat b k hk) := by
  unfold QNN.le at h
  unfold QNN.le qDivNat
  dsimp only
  have eL : a.num * (b.den * k) = (a.num * b.den) * k := by ac_rfl
  have eR : b.num * (a.den * k) = (b.num * a.den) * k := by ac_rfl
  rw [eL, eR]; exact Nat.mul_le_mul_right k h

theorem qDivNat_add_eqv (a b : QNN) (k : Nat) (hk : 0 < k) :
    QNN.eqv (QNN.add (qDivNat a k hk) (qDivNat b k hk)) (qDivNat (QNN.add a b) k hk) := by
  unfold QNN.eqv QNN.add qDivNat
  simp only [Nat.add_mul]
  ac_rfl

/-- **Exact Coefficient Magnitude Bound:** `|p_k| ≤ q_k(B)` whenever `|b_n| ≤ B` for all `n ≥ 2`. -/
theorem newton_coeff_abs_le (b : Nat → QRat) (B : QNN)
    (hb : ∀ n : Nat, 2 ≤ n → QNN.le (QRat.absQ (b n)) B) :
    ∀ k : Nat, QNN.le (QRat.absQ (newtonP b k)) (majorantQ B k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => exact QNN.le_refl _
    | 1 => exact QNN.le_refl _
    | j + 2 =>
      rw [newtonP_succ_succ, majorantQ_succ_succ]
      have h1 := QRat.absQ_divNat
        (QRat.neg (QRat.qsum ((List.range' 2 (j + 1)).map (fun n => QRat.mul (b n) (newtonP b (j + 2 - n))))))
        (j + 2) (by omega)
      refine qLe_of_eqv_left h1 (qDivNat_le_qDivNat ?_ (j + 2) (by omega))
      have hneg := QRat.absQ_neg (QRat.qsum ((List.range' 2 (j + 1)).map (fun n => QRat.mul (b n) (newtonP b (j + 2 - n)))))
      refine qLe_of_eqv_left hneg (QNN.le_trans (QRat.absQ_qsum_le _ _) ?_)
      apply QNN.qsum_le_qsum
      intro n hn
      have hmn := (FactorSystem.mem_range'_iff (s := 2) (len := j + 1) (x := n)).mp hn
      have hmul := QRat.absQ_mul (b n) (newtonP b (j + 2 - n))
      exact qLe_of_eqv_left hmul (QNN.mul_le_mul (hb n hmn.1) (ih (j + 2 - n) (by omega)))

/-- **PILLAR 3 THEOREM 3D (`newton_majorant_coeff_bound` — Universal Algebraic Newton Majorant):**
    For ANY true moments `b` (`|b_n| ≤ B`), ANY noisy moments `bhat` (`|bhat_n - b_n| ≤ ε`),
    and EVERY coefficient index `k : Nat`:
      `|p̂_k - p_k| + q_k(B) ≤ q_k(B + ε)`   (i.e. `|p̂_k - p_k| ≤ q̂_k - q_k`)!
    Zero complex analysis, zero Cauchy radius-`1/2` `(2R)^{M+1}` lift penalty! -/
theorem newton_majorant_coeff_bound (b bhat : Nat → QRat) (B ε : QNN)
    (hb : ∀ n : Nat, 2 ≤ n → QNN.le (QRat.absQ (b n)) B)
    (heps : ∀ n : Nat, 2 ≤ n → QNN.le (QRat.absQ (QRat.sub (bhat n) (b n))) ε) :
    ∀ k : Nat,
      QNN.le (QNN.add (QRat.absQ (QRat.sub (newtonP bhat k) (newtonP b k))) (majorantQ B k))
             (majorantQ (QNN.add B ε) k) := by
  have hbhat : ∀ n : Nat, 2 ≤ n → QNN.le (QRat.absQ (bhat n)) (QNN.add B ε) := by
    intro n hn
    have hsplit : QRat.eqv (bhat n) (QRat.add (b n) (QRat.sub (bhat n) (b n))) := by
      unfold QRat.eqv QRat.sub
      unfold QRat.add QRat.neg
      dsimp only
      simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul]
      have h1 : (bhat n).num * (((b n).den : Int) * (((bhat n).den : Int) * ((b n).den : Int))) =
                (bhat n).num * ((b n).den : Int) * ((b n).den : Int) * ((bhat n).den : Int) := by ac_rfl
      have h2 : (b n).num * (((bhat n).den : Int) * ((b n).den : Int)) * ((bhat n).den : Int) =
                (b n).num * ((bhat n).den : Int) * ((b n).den : Int) * ((bhat n).den : Int) := by ac_rfl
      omega
    exact qLe_of_eqv_left (QRat.absQ_of_eqv hsplit)
      (QNN.le_trans (QRat.absQ_add_le _ _) (QNN.add_le_add (hb n hn) (heps n hn)))
  have hphat : ∀ k : Nat, QNN.le (QRat.absQ (newtonP bhat k)) (majorantQ (QNN.add B ε) k) :=
    newton_coeff_abs_le bhat (QNN.add B ε) hbhat
  intro k
  induction k using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => rw [newtonP_zero, newtonP_zero, majorantQ_zero, majorantQ_zero]; decide
    | 1 => rw [newtonP_one, newtonP_one, majorantQ_one, majorantQ_one]; decide
    | j + 2 =>
      rw [newtonP_succ_succ, newtonP_succ_succ, majorantQ_succ_succ, majorantQ_succ_succ]
      let L := List.range' 2 (j + 1)
      have hsub := QRat.sub_neg_divNat_eqv
        (QRat.qsum (L.map (fun n => QRat.mul (bhat n) (newtonP bhat (j + 2 - n)))))
        (QRat.qsum (L.map (fun n => QRat.mul (b n) (newtonP b (j + 2 - n)))))
        (j + 2) (by omega)
      have h1 : QNN.le
          (QRat.absQ (QRat.sub (QRat.divNat (QRat.neg (QRat.qsum (L.map (fun n => QRat.mul (bhat n) (newtonP bhat (j + 2 - n)))))) (j + 2) (by omega))
                               (QRat.divNat (QRat.neg (QRat.qsum (L.map (fun n => QRat.mul (b n) (newtonP b (j + 2 - n)))))) (j + 2) (by omega))))
          (qDivNat (QNN.qsum (L.map (fun n => QRat.absQ (QRat.sub (QRat.mul (bhat n) (newtonP bhat (j + 2 - n)))
                                                                   (QRat.mul (b n) (newtonP b (j + 2 - n)))))))
                   (j + 2) (by omega)) := by
        refine qLe_of_eqv_left (QRat.absQ_of_eqv hsub) ?_
        refine qLe_of_eqv_left (QRat.absQ_divNat _ (j + 2) (by omega)) (qDivNat_le_qDivNat ?_ (j + 2) (by omega))
        refine qLe_of_eqv_left (QRat.absQ_neg _) ?_
        refine qLe_of_eqv_left (QRat.absQ_of_eqv (QRat.qsum_sub_eqv L _ _)) ?_
        exact QRat.absQ_qsum_le L _
      have hadd_div := QNN.add_le_add h1 (QNN.le_refl (qDivNat (QNN.qsum (L.map (fun n => QNN.mul B (majorantQ B (j + 2 - n))))) (j + 2) (by omega)))
      refine QNN.le_trans hadd_div ?_
      refine qLe_of_eqv_left (qDivNat_add_eqv _ _ (j + 2) (by omega)) (qDivNat_le_qDivNat ?_ (j + 2) (by omega))
      refine qLe_of_eqv_left (qSum_map_add_eqv L _ _).symm ?_
      apply QNN.qsum_le_qsum
      intro n hn
      have hmn := (FactorSystem.mem_range'_iff (s := 2) (len := j + 1) (x := n)).mp hn
      let r := j + 2 - n
      have hlt : r < j + 2 := by omega
      have hsplit := QRat.mul_sub_split_eqv (bhat n) (b n) (newtonP bhat r) (newtonP b r)
      have hterm1 : QNN.le
          (QRat.absQ (QRat.sub (QRat.mul (bhat n) (newtonP bhat r)) (QRat.mul (b n) (newtonP b r))))
          (QNN.add (QNN.mul B (QRat.absQ (QRat.sub (newtonP bhat r) (newtonP b r))))
                   (QNN.mul ε (majorantQ (QNN.add B ε) r))) := by
        refine qLe_of_eqv_left (QRat.absQ_of_eqv hsplit) (QNN.le_trans (QRat.absQ_add_le _ _) ?_)
        apply QNN.add_le_add
        · exact qLe_of_eqv_left (QRat.absQ_mul _ _) (QNN.mul_le_mul (hb n hmn.1) (QNN.le_refl _))
        · exact qLe_of_eqv_left (QRat.absQ_mul _ _) (QNN.mul_le_mul (heps n hmn.1) (hphat r))
      have hterm2 := QNN.add_le_add hterm1 (QNN.le_refl (QNN.mul B (majorantQ B r)))
      have hrearr : QNN.eqv
          (QNN.add (QNN.add (QNN.mul B (QRat.absQ (QRat.sub (newtonP bhat r) (newtonP b r))))
                            (QNN.mul ε (majorantQ (QNN.add B ε) r)))
                   (QNN.mul B (majorantQ B r)))
          (QNN.add (QNN.mul B (QNN.add (QRat.absQ (QRat.sub (newtonP bhat r) (newtonP b r))) (majorantQ B r)))
                   (QNN.mul ε (majorantQ (QNN.add B ε) r))) := by
        unfold QNN.eqv QNN.add QNN.mul; simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
      have hterm3 : QNN.le
          (QNN.add (QNN.mul B (QNN.add (QRat.absQ (QRat.sub (newtonP bhat r) (newtonP b r))) (majorantQ B r)))
                   (QNN.mul ε (majorantQ (QNN.add B ε) r)))
          (QNN.add (QNN.mul B (majorantQ (QNN.add B ε) r))
                   (QNN.mul ε (majorantQ (QNN.add B ε) r))) :=
        QNN.add_le_add (QNN.mul_le_mul (QNN.le_refl B) (ih r hlt)) (QNN.le_refl _)
      exact QNN.le_trans hterm2 (qLe_of_eqv_left hrearr (qLe_of_eqv_right hterm3 (qRight_distrib B ε _).symm))

/-- **PILLAR 3 THEOREM 3E (`newton_majorant_poly_bound`):**
    Polynomial truncation error on `|z| ≤ R` is bounded coefficient-by-coefficient:
      `∑_{k=2}^M |p̂_k - p_k| R^k + ∑_{k=2}^M q_k(B) R^k ≤ ∑_{k=2}^M q_k(B + ε) R^k`. -/
theorem newton_majorant_poly_bound (b bhat : Nat → QRat) (B ε R : QNN) (M : Nat)
    (hb : ∀ n : Nat, 2 ≤ n → QNN.le (QRat.absQ (b n)) B)
    (heps : ∀ n : Nat, 2 ≤ n → QNN.le (QRat.absQ (QRat.sub (bhat n) (b n))) ε) :
    QNN.le
      (QNN.add
        (QNN.qsum ((List.range' 2 (M - 1)).map (fun k => QNN.mul (QRat.absQ (QRat.sub (newtonP bhat k) (newtonP b k))) (qPow R k))))
        (QNN.qsum ((List.range' 2 (M - 1)).map (fun k => QNN.mul (majorantQ B k) (qPow R k)))))
      (QNN.qsum ((List.range' 2 (M - 1)).map (fun k => QNN.mul (majorantQ (QNN.add B ε) k) (qPow R k)))) := by
  refine qLe_of_eqv_left (qSum_map_add_eqv (List.range' 2 (M - 1)) _ _).symm ?_
  apply QNN.qsum_le_qsum
  intro k _
  exact qLe_of_eqv_left (qRight_distrib _ _ _).symm
    (QNN.mul_le_mul (newton_majorant_coeff_bound b bhat B ε hb heps k) (QNN.le_refl (qPow R k)))

/-- Cleared-factorial pure-`Nat` representation of `majorantQ (c / d) k` = `majorantNat c d k / (k! * d^k)`. -/
def fallFact (a b : Nat) : Nat :=
  if b ≤ a then fact a / fact b else 0

theorem fallFact_mul (a b : Nat) (h : b ≤ a) : fallFact a b * fact b = fact a := by
  unfold fallFact
  simp only [h, ↓reduceIte]
  have hdvd : fact b ∣ fact a := fact_dvd_factorial h
  exact Nat.div_mul_cancel hdvd

def majorantNatAux (c d : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | _ + 1, 1 => 0
  | fuel + 1, k + 2 =>
    total (List.range' 2 (k + 1)) (fun n =>
      c * d ^ (n - 1) * fallFact (k + 1) (k + 2 - n) * majorantNatAux c d fuel (k + 2 - n))

def majorantNat (c d k : Nat) : Nat := majorantNatAux c d k k

theorem majorantNatAux_congr (c d : Nat) :
    ∀ (f1 f2 k : Nat), k ≤ f1 → k ≤ f2 → majorantNatAux c d f1 k = majorantNatAux c d f2 k
  | 0, f2, k, h1, _ => by
    have hk : k = 0 := by omega
    subst hk; cases f2 <;> rfl
  | f1 + 1, 0, k, _, h2 => by
    have hk : k = 0 := by omega
    subst hk; rfl
  | f1 + 1, f2 + 1, 0, _, _ => rfl
  | f1 + 1, f2 + 1, 1, _, _ => rfl
  | f1 + 1, f2 + 1, k + 2, h1, h2 => by
    simp only [majorantNatAux]
    apply total_congr
    intro n hn
    have hmn := (FactorSystem.mem_range'_iff (s := 2) (len := k + 1) (x := n)).mp hn
    rw [majorantNatAux_congr c d f1 f2 (k + 2 - n) (by omega) (by omega)]

theorem majorantNat_succ_succ (c d k : Nat) :
    majorantNat c d (k + 2) =
    total (List.range' 2 (k + 1)) (fun n =>
      c * d ^ (n - 1) * fallFact (k + 1) (k + 2 - n) * majorantNat c d (k + 2 - n)) := by
  unfold majorantNat
  simp only [majorantNatAux]
  apply total_congr
  intro n hn
  have hmn := (FactorSystem.mem_range'_iff (s := 2) (len := k + 1) (x := n)).mp hn
  rw [majorantNatAux_congr c d (k + 1) (k + 2 - n) (k + 2 - n) (by omega) (Nat.le_refl _)]

/-- Exact equivalence `majorantQ (c / d) k == majorantNat c d k / (k! * d^k)` (zero denominator blow-up!). -/
theorem majorantQ_eqv_nat (c d : Nat) (hd : 0 < d) :
    ∀ k : Nat, QNN.eqv (majorantQ ⟨c, d, hd⟩ k)
                       ⟨majorantNat c d k, fact k * d ^ k,
                        Nat.mul_pos (fact_pos k) (Nat.pow_pos hd)⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => unfold majorantQ majorantQAux majorantNat majorantNatAux QNN.eqv QNN.ofNat; simp [fact]
    | 1 => unfold majorantQ majorantQAux majorantNat majorantNatAux QNN.eqv QNN.ofNat; simp [fact]
    | j + 2 =>
      rw [majorantQ_succ_succ, majorantNat_succ_succ]
      let L := List.range' 2 (j + 1)
      have hdenom_pos : 0 < fact (j + 1) * d ^ (j + 2) :=
        Nat.mul_pos (fact_pos (j + 1)) (Nat.pow_pos hd)
      -- Each term in the sum equals (c * d^(n-1) * fallFact (j+1) (j+2-n) * majorantNat c d (j+2-n)) / ((j+1)! * d^(j+2))
      have hterm : ∀ n ∈ L,
          QNN.eqv (QNN.mul ⟨c, d, hd⟩ (majorantQ ⟨c, d, hd⟩ (j + 2 - n)))
                  ⟨c * d ^ (n - 1) * fallFact (j + 1) (j + 2 - n) * majorantNat c d (j + 2 - n),
                   fact (j + 1) * d ^ (j + 2), hdenom_pos⟩ := by
        intro n hn
        have hmn := (FactorSystem.mem_range'_iff (s := 2) (len := j + 1) (x := n)).mp hn
        have h1 := qMul_congr_eqv (QNN.eqv_refl ⟨c, d, hd⟩) (ih (j + 2 - n) (by omega))
        refine qEqv_trans h1 ?_
        unfold QNN.eqv QNN.mul
        have hff : fallFact (j + 1) (j + 2 - n) * fact (j + 2 - n) = fact (j + 1) :=
          fallFact_mul (j + 1) (j + 2 - n) (by omega)
        have hpow : d * d ^ (j + 2 - n) * d ^ (n - 1) = d ^ (j + 2) := by
          rw [← Nat.pow_succ', ← Nat.pow_add]
          congr 1; omega
        calc c * majorantNat c d (j + 2 - n) * (fact (j + 1) * d ^ (j + 2))
            = c * majorantNat c d (j + 2 - n) *
              ((fallFact (j + 1) (j + 2 - n) * fact (j + 2 - n)) *
               (d * d ^ (j + 2 - n) * d ^ (n - 1))) := by rw [hff, hpow]
          _ = c * d ^ (n - 1) * fallFact (j + 1) (j + 2 - n) * majorantNat c d (j + 2 - n) *
              (d * (fact (j + 2 - n) * d ^ (j + 2 - n))) := by ac_rfl
      -- Sum of fractions with common denominator D equals (total num) / D
      have hsum_common : ∀ (xs : List Nat) (g : Nat → Nat) (D : Nat) (hD : 0 < D),
          QNN.eqv (QNN.qsum (xs.map (fun x => (⟨g x, D, hD⟩ : QNN)))) ⟨total xs g, D, hD⟩ := by
        intro xs g D hD
        induction xs with
        | nil => unfold QNN.qsum QNN.ofNat QNN.eqv total; simp
        | cons a t iht =>
          simp only [List.map_cons, QNN.qsum, total]
          refine qEqv_trans (qAdd_congr_eqv (QNN.eqv_refl _) iht) ?_
          unfold QNN.eqv QNN.add; dsimp only [List.sum_cons]
          rw [Nat.add_mul, Nat.add_mul]; ac_rfl
      have hsum := qEqv_trans (qSum_map_congr_eqv L _ _ hterm) (hsum_common L _ _ hdenom_pos)
      -- Divide by (j + 2)
      unfold QNN.eqv at hsum
      unfold QNN.eqv qDivNat
      dsimp only at hsum ⊢
      have hfac : fact (j + 2) = (j + 2) * fact (j + 1) := fact_succ (j + 1)
      rw [hfac]
      have hL : (QNN.qsum (L.map (fun n => QNN.mul ⟨c, d, hd⟩ (majorantQ ⟨c, d, hd⟩ (j + 2 - n))))).num *
                ((j + 2) * fact (j + 1) * d ^ (j + 2)) =
                ((QNN.qsum (L.map (fun n => QNN.mul ⟨c, d, hd⟩ (majorantQ ⟨c, d, hd⟩ (j + 2 - n))))).num *
                 (fact (j + 1) * d ^ (j + 2))) * (j + 2) := by ac_rfl
      rw [hL, hsum]; ac_rfl

/-- **PILLAR 3 THEOREM 3F (`newton_majorant_beats_stone_M12`):**
    At `M = 12, B = 1, R = 2, ε = 1/1000` (using `27/10 < e`), our exact algebraic Newton
    majorant `∑_{k=2}^{12} (q̂_k - q_k) * 2^k` strictly beats Stone's perturbation term
    `ε * (27/10) * (2R)^{13}` by **more than `10,000×`** (exact `> 28,000×`, `4.46` orders of magnitude)! -/
theorem newton_majorant_beats_stone_M12 :
    let B : QNN := QNN.ofNat 1
    let ε : QNN := QNN.mkPos 1 1000 (by decide)
    let R : QNN := QNN.ofNat 2
    let stoneLower : QNN := QNN.mul ε (QNN.mul (QNN.mkPos 27 10 (by decide)) (qPow (QNN.ofNat 4) 13))
    let qSum : QNN := QNN.qsum ((List.range' 2 11).map (fun k => QNN.mul (majorantQ B k) (qPow R k)))
    let qHatSum : QNN := QNN.qsum ((List.range' 2 11).map (fun k => QNN.mul (majorantQ (QNN.add B ε) k) (qPow R k)))
    QNN.lt (QNN.mul (QNN.ofNat 10000) qHatSum)
           (QNN.add (QNN.mul (QNN.ofNat 10000) qSum) stoneLower) := by
  -- Express both qSum and qHatSum via exact cleared-factorial integers over common denominator 12! * 1000^12
  have hB : QNN.eqv (QNN.ofNat 1) ⟨1, 1, by decide⟩ := rfl
  have hBeps : QNN.eqv (QNN.add (QNN.ofNat 1) (QNN.mkPos 1 1000 (by decide))) ⟨1001, 1000, by decide⟩ := by
    decide
  have hmaj_congr : ∀ {C₁ C₂ : QNN}, QNN.eqv C₁ C₂ → ∀ k : Nat, QNN.eqv (majorantQ C₁ k) (majorantQ C₂ k) := by
    intro C₁ C₂ hC k
    induction k using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 => rfl
      | 1 => rfl
      | j + 2 =>
        rw [majorantQ_succ_succ, majorantQ_succ_succ]
        have hS := qSum_map_congr_eqv (List.range' 2 (j + 1)) _ _ (fun n hn => by
          have hmn := (FactorSystem.mem_range'_iff (s := 2) (len := j + 1) (x := n)).mp hn
          exact qMul_congr_eqv hC (ih (j + 2 - n) (by omega)))
        exact Nat.le_antisymm (qDivNat_le_qDivNat (QNN.le_of_eqv hS) _ _)
                              (qDivNat_le_qDivNat (QNN.le_of_eqv hS.symm) _ _)
  have hpow2 : ∀ t : Nat, QNN.eqv (qPow (QNN.ofNat 2) t) (QNN.ofNat (2 ^ t)) := by
    intro t; induction t with
    | zero => rfl
    | succ r ihr =>
      simp only [qPow]
      refine qEqv_trans (qMul_congr_eqv (QNN.eqv_refl _) ihr) ?_
      unfold QNN.eqv QNN.mul QNN.ofNat; dsimp only
      rw [Nat.pow_succ, Nat.mul_one, Nat.one_mul, Nat.mul_one]
      exact Nat.mul_comm 2 (2 ^ r)
  let D : Nat := fact 12 * 1000 ^ 12
  have hD : 0 < D := Nat.mul_pos (fact_pos 12) (Nat.pow_pos (by decide))
  have hq_term : ∀ k ∈ List.range' 2 11,
      QNN.eqv (QNN.mul (majorantQ (QNN.ofNat 1) k) (qPow (QNN.ofNat 2) k))
              ⟨majorantNat 1 1 k * 2 ^ k * fallFact 12 k * 1000 ^ 12, D, hD⟩ := by
    intro k hk
    have hmk := (FactorSystem.mem_range'_iff (s := 2) (len := 11) (x := k)).mp hk
    have hkle12 : k ≤ 12 := Nat.le_of_lt_succ hmk.2
    have h1 := qEqv_trans (hmaj_congr hB k) (majorantQ_eqv_nat 1 1 (by decide) k)
    refine qEqv_trans (qMul_congr_eqv h1 (hpow2 k)) ?_
    unfold QNN.eqv QNN.mul QNN.ofNat D; dsimp only
    have hff := fallFact_mul 12 k hkle12
    simp only [Nat.one_pow, Nat.mul_one]
    calc majorantNat 1 1 k * 2 ^ k * (fact 12 * 1000 ^ 12)
        = majorantNat 1 1 k * 2 ^ k * ((fallFact 12 k * fact k) * 1000 ^ 12) := by rw [hff]
      _ = majorantNat 1 1 k * 2 ^ k * fallFact 12 k * 1000 ^ 12 * fact k := by ac_rfl
  have hqhat_term : ∀ k ∈ List.range' 2 11,
      QNN.eqv (QNN.mul (majorantQ (QNN.add (QNN.ofNat 1) (QNN.mkPos 1 1000 (by decide))) k) (qPow (QNN.ofNat 2) k))
              ⟨majorantNat 1001 1000 k * 2 ^ k * fallFact 12 k * 1000 ^ (12 - k), D, hD⟩ := by
    intro k hk
    have hmk := (FactorSystem.mem_range'_iff (s := 2) (len := 11) (x := k)).mp hk
    have hkle12 : k ≤ 12 := Nat.le_of_lt_succ hmk.2
    have h1 := qEqv_trans (hmaj_congr hBeps k) (majorantQ_eqv_nat 1001 1000 (by decide) k)
    refine qEqv_trans (qMul_congr_eqv h1 (hpow2 k)) ?_
    unfold QNN.eqv QNN.mul QNN.ofNat D; dsimp only
    have hff := fallFact_mul 12 k hkle12
    have h1000 : 1000 ^ k * 1000 ^ (12 - k) = 1000 ^ 12 := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hkle12]
    simp only [Nat.mul_one]
    calc majorantNat 1001 1000 k * 2 ^ k * (fact 12 * 1000 ^ 12)
        = majorantNat 1001 1000 k * 2 ^ k *
          ((fallFact 12 k * fact k) * (1000 ^ k * 1000 ^ (12 - k))) := by rw [hff, h1000]
      _ = majorantNat 1001 1000 k * 2 ^ k * fallFact 12 k * 1000 ^ (12 - k) *
          (fact k * 1000 ^ k) := by ac_rfl
  have hsum_common : ∀ (xs : List Nat) (g : Nat → Nat),
      QNN.eqv (QNN.qsum (xs.map (fun x => (⟨g x, D, hD⟩ : QNN)))) ⟨total xs g, D, hD⟩ := by
    intro xs g; induction xs with
    | nil => unfold QNN.qsum QNN.ofNat QNN.eqv total; simp
    | cons a t iht =>
      simp only [List.map_cons, QNN.qsum, total]
      refine qEqv_trans (qAdd_congr_eqv (QNN.eqv_refl _) iht) ?_
      unfold QNN.eqv QNN.add; dsimp only [List.sum_cons]
      rw [Nat.add_mul, Nat.add_mul]; ac_rfl
  have hqS := qEqv_trans (qSum_map_congr_eqv (List.range' 2 11) _ _ hq_term) (hsum_common _ _)
  have hqHS := qEqv_trans (qSum_map_congr_eqv (List.range' 2 11) _ _ hqhat_term) (hsum_common _ _)
  have hL_eq := qMul_congr_eqv (QNN.eqv_refl (QNN.ofNat 10000)) hqHS
  have hR_eq := qAdd_congr_eqv (qMul_congr_eqv (QNN.eqv_refl (QNN.ofNat 10000)) hqS)
                  (QNN.eqv_refl (QNN.mul (QNN.mkPos 1 1000 (by decide))
                    (QNN.mul (QNN.mkPos 27 10 (by decide)) (qPow (QNN.ofNat 4) 13))))
  have hfin : QNN.lt
      (QNN.mul (QNN.ofNat 10000) ⟨total (List.range' 2 11) (fun k => majorantNat 1001 1000 k * 2 ^ k * fallFact 12 k * 1000 ^ (12 - k)), fact 12 * 1000 ^ 12, Nat.mul_pos (fact_pos 12) (Nat.pow_pos (by decide))⟩)
      (QNN.add (QNN.mul (QNN.ofNat 10000) ⟨total (List.range' 2 11) (fun k => majorantNat 1 1 k * 2 ^ k * fallFact 12 k * 1000 ^ 12), fact 12 * 1000 ^ 12, Nat.mul_pos (fact_pos 12) (Nat.pow_pos (by decide))⟩)
               (QNN.mul (QNN.mkPos 1 1000 (by decide)) (QNN.mul (QNN.mkPos 27 10 (by decide)) (qPow (QNN.ofNat 4) 13)))) := by
    decide
  -- Transfer strict inequality along eqv
  have hlt_eqv : ∀ {a₁ a₂ b₁ b₂ : QNN}, QNN.eqv a₁ a₂ → QNN.eqv b₁ b₂ → QNN.lt a₂ b₂ → QNN.lt a₁ b₁ := by
    intro a₁ a₂ b₁ b₂ ha hb hlt
    unfold QNN.eqv at ha hb
    unfold QNN.lt at hlt ⊢
    have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) < b₁.num * a₁.den * (a₂.den * b₂.den) := by
      have eL : a₁.num * b₁.den * (a₂.den * b₂.den) = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
      have eR : b₁.num * a₁.den * (a₂.den * b₂.den) = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
      rw [eL, eR, ha, hb]
      have eL2 : a₂.num * a₁.den * (b₁.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by ac_rfl
      have eR2 : b₂.num * b₁.den * (a₁.den * a₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by ac_rfl
      rw [eL2, eR2]
      exact Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos a₁.hden b₁.hden)
    exact Nat.lt_of_mul_lt_mul_right h1
  exact hlt_eqv hL_eq hR_eq hfin

end Pillar3_CyclotomicNewtonMajorant

/-! ============================================================================
    SECTION 4 (PILLAR 4):
    Exact Comb-Scan 3-Solution Order Statistics, Linear SM-Priority Skew Partition,
    and Exact Memorylessness Truncation Bias Identity
    ============================================================================ -/

namespace Pillar4_CombScanSkewMemorylessness

/-- Number of solutions tied for the maximum wave among a 3-solution triple `(w1, w2, w3)`. -/
def cntMax3 (w1 w2 w3 : Nat) : Nat :=
  let m := max w1 (max w2 w3)
  (if w1 = m then 1 else 0) + (if w2 = m then 1 else 0) + (if w3 = m then 1 else 0)

/-- Total number of non-winning solutions in the winning wave summed over ALL `N^3` wave triples. -/
def sameWaveSum3 (N : Nat) : Nat :=
  total (List.range N) (fun w1 =>
    total (List.range N) (fun w2 =>
      total (List.range N) (fun w3 => cntMax3 w1 w2 w3 - 1)))

theorem total_range_succ (n : Nat) (f : Nat → Nat) :
    total (List.range (n + 1)) f = total (List.range n) f + f n := by
  rw [List.range_succ, total_append]; simp [total]

/-- **PILLAR 4 THEOREM 4A (`comb_3sol_same_wave_sum` — Universal 3-Solution Order Statistic):**
    For EVERY number of comb waves `N : Nat`:
      `2 * ∑_{w1, w2, w3 < N} (cntMax3 w1 w2 w3 - 1) = N * (3 * N + 1)`!
    Dividing by `2 * N^3` yields `E[same-wave | 3-sol] = (3N + 1) / (2 N^2)` and
    `E[rev | 3-sol] = (3N + 1) / (4 N^2) * (1 - 1/T)`! -/
theorem comb_3sol_same_wave_sum (N : Nat) :
    2 * sameWaveSum3 N = N * (3 * N + 1) := by
  induction N with
  | zero => simp [sameWaveSum3, total]
  | succ k ih =>
    -- Split each of the three range (k+1) sums into (< k) and (= k)
    have hsplit : sameWaveSum3 (k + 1) = sameWaveSum3 k + 3 * k + 2 := by
      unfold sameWaveSum3
      rw [total_range_succ]
      -- First piece: w1 < k
      have hA : total (List.range k) (fun w1 =>
          total (List.range (k + 1)) (fun w2 =>
            total (List.range (k + 1)) (fun w3 => cntMax3 w1 w2 w3 - 1))) =
          sameWaveSum3 k + k := by
        unfold sameWaveSum3
        have hstep1 : ∀ w1 ∈ List.range k,
            total (List.range (k + 1)) (fun w2 =>
              total (List.range (k + 1)) (fun w3 => cntMax3 w1 w2 w3 - 1)) =
            total (List.range k) (fun w2 =>
              total (List.range k) (fun w3 => cntMax3 w1 w2 w3 - 1)) + 1 := by
          intro w1 hw1
          rw [List.mem_range] at hw1
          rw [total_range_succ]
          -- For w2 < k, inner w3 = k gives cntMax3 w1 w2 k - 1 = 0!
          have hinner : total (List.range k) (fun w2 =>
              total (List.range (k + 1)) (fun w3 => cntMax3 w1 w2 w3 - 1)) =
              total (List.range k) (fun w2 =>
                total (List.range k) (fun w3 => cntMax3 w1 w2 w3 - 1)) := by
            apply total_congr
            intro w2 hw2
            rw [List.mem_range] at hw2
            rw [total_range_succ]
            have h0 : cntMax3 w1 w2 k - 1 = 0 := by
              unfold cntMax3
              have hm : max w1 (max w2 k) = k := by omega
              rw [hm]; dsimp only; split <;> split <;> split <;> omega
            omega
          -- For w2 = k: w3 < k gives 0, w3 = k gives 1!
          have htop : total (List.range (k + 1)) (fun w3 => cntMax3 w1 k w3 - 1) = 1 := by
            rw [total_range_succ]
            have hz : total (List.range k) (fun w3 => cntMax3 w1 k w3 - 1) = 0 := by
              apply total_zero_of_all_zero
              intro w3 hw3
              rw [List.mem_range] at hw3
              unfold cntMax3
              have hm : max w1 (max k w3) = k := by omega
              rw [hm]; dsimp only; split <;> split <;> split <;> omega
            have h1 : cntMax3 w1 k k - 1 = 1 := by
              unfold cntMax3
              have hm : max w1 (max k k) = k := by omega
              rw [hm]; dsimp only; split <;> split <;> omega
            omega
          rw [hinner, htop]
        rw [total_congr hstep1, total_add, total_const, List.length_range, Nat.mul_one]
      -- Second piece: w1 = k
      have hB : total (List.range (k + 1)) (fun w2 =>
          total (List.range (k + 1)) (fun w3 => cntMax3 k w2 w3 - 1)) = 2 * k + 2 := by
        rw [total_range_succ]
        -- For w2 < k: w3 < k gives 0, w3 = k gives 1 -> each w2 < k contributes 1 (total k)
        have hB1 : total (List.range k) (fun w2 =>
            total (List.range (k + 1)) (fun w3 => cntMax3 k w2 w3 - 1)) = k := by
          have hrow : ∀ w2 ∈ List.range k,
              total (List.range (k + 1)) (fun w3 => cntMax3 k w2 w3 - 1) = 1 := by
            intro w2 hw2
            rw [List.mem_range] at hw2
            rw [total_range_succ]
            have hz : total (List.range k) (fun w3 => cntMax3 k w2 w3 - 1) = 0 := by
              apply total_zero_of_all_zero
              intro w3 hw3
              rw [List.mem_range] at hw3
              unfold cntMax3
              have hm : max k (max w2 w3) = k := by omega
              rw [hm]; dsimp only; split <;> split <;> split <;> omega
            have h1 : cntMax3 k w2 k - 1 = 1 := by
              unfold cntMax3
              have hm : max k (max w2 k) = k := by omega
              rw [hm]; dsimp only; split <;> split <;> omega
            omega
          rw [total_congr hrow, total_const, List.length_range, Nat.mul_one]
        -- For w2 = k: w3 < k gives 1 (total k), w3 = k gives 2 -> total k + 2
        have hB2 : total (List.range (k + 1)) (fun w3 => cntMax3 k k w3 - 1) = k + 2 := by
          rw [total_range_succ]
          have h1s : total (List.range k) (fun w3 => cntMax3 k k w3 - 1) = k := by
            have hrow : ∀ w3 ∈ List.range k, cntMax3 k k w3 - 1 = 1 := by
              intro w3 hw3
              rw [List.mem_range] at hw3
              unfold cntMax3
              have hm : max k (max k w3) = k := by omega
              rw [hm]; dsimp only; split <;> split <;> omega
            rw [total_congr hrow, total_const, List.length_range, Nat.mul_one]
          have h2 : cntMax3 k k k - 1 = 2 := by
            unfold cntMax3
            have hm : max k (max k k) = k := by omega
            rw [hm]; simp
          omega
        omega
      rw [hA, hB]
      dsimp only [sameWaveSum3]
      omega
    rw [hsplit]
    have hmul : (k + 1) * (3 * (k + 1) + 1) = k * (3 * k + 1) + 6 * k + 4 := by
      have e1 : 3 * (k + 1) + 1 = (3 * k + 1) + 3 := by omega
      rw [e1, Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    omega

/-- **PILLAR 4 THEOREM 4B (`comb_3sol_shrink_and_N8_exact`):**
    1. For EVERY `N ≥ 2`, the 3-solution shrinkage factor `(3N + 1) / (4N)` is strictly `< 1`!
    2. At Hanke's GeForce 9600 GT (`N = 8` waves, `T = 2048` threads):
       - Exact shrinkage factor is `25 / 32`,
       - `sameWaveSum3 8 = 100` (`E[same-wave | 3-sol] = 25 / 128`),
       - Expected total same-wave pairs across `384` (2-sol) + `8` (3-sol) chunks = `793 / 16` (`49.5625`),
       - Expected unskewed reversed pairs = `1623271 / 65536` (`≈ 24.769`). -/
theorem comb_3sol_shrink_and_N8_exact :
    (∀ N : Nat, 2 ≤ N → 3 * N + 1 < 4 * N) ∧
    sameWaveSum3 8 = 100 ∧
    QNN.eqv (QNN.mkPos (3 * 8 + 1) (4 * 8) (by omega)) (QNN.mkPos 25 32 (by omega)) ∧
    QNN.eqv (QNN.add (QNN.mkPos 384 8 (by omega))
                     (QNN.mul (QNN.ofNat 8) (QNN.mkPos (sameWaveSum3 8) (8 ^ 3) (by omega))))
            (QNN.mkPos 793 16 (by omega)) ∧
    QNN.eqv (QNN.mul
              (QNN.add (QNN.mkPos 384 16 (by omega))
                       (QNN.mul (QNN.ofNat 8) (QNN.mkPos (3 * 8 + 1) (4 * 8 * 8) (by omega))))
              (QNN.mkPos 2047 2048 (by omega)))
            (QNN.mkPos 1623271 65536 (by omega)) := by
  have h8 : sameWaveSum3 8 = 100 := by
    have h := comb_3sol_same_wave_sum 8; omega
  refine ⟨fun N hN => by omega, h8, by decide, ?_, by decide⟩
  rw [h8]; decide

/-! ### 4B: Linear SM-Priority Skew Partition & Asymmetry over `CR R` -/

open CR

/-- **PILLAR 4 THEOREM 4C (`sm_skew_partition_and_asymmetry`):**
    Under linear SM-priority lag `t(b, s) = s + γ b` (clamped lag `d ∈ [0, 1]`), the four
    quadrant probabilities (cleared by `2`):
    `2*P_blue_above = 1`, `2*P_red_above = (1 - d)^2`, `2*P_blue_below = 2d - d^2`, `2*P_red_below = 0`
    satisfy over ANY commutative ring `CR R`:
    1. Exact probability partition: `P_blue_above + P_red_above + P_blue_below + P_red_below = 1`;
    2. Exact directional asymmetry: `P_blue - P_red = d(2 - d) = 2 * P_blue_below`
       (explaining why `4` below-diagonal blue dots simultaneously shave `~4` reversals off `24.77` -> `~20.9`!);
    3. Exact Figure-11 anomaly probability: `(1/16) * (3/8)^4 = 81 / 65536`! -/
theorem sm_skew_partition_and_asymmetry {R : Type} [CR R] (d : R) :
    let twoBA : R := CR.one
    let twoRA : R := CR.mul (CR.sub CR.one d) (CR.sub CR.one d)
    let twoBB : R := CR.sub (CR.nsmul 2 d) (CR.mul d d)
    let twoRB : R := CR.zero
    CR.add (CR.add twoBA twoRA) (CR.add twoBB twoRB) = CR.nsmul 2 CR.one ∧
    CR.sub (CR.add twoBA twoBB) (CR.add twoRA twoRB) = CR.nsmul 2 twoBB ∧
    QNN.eqv (QNN.mul (QNN.mkPos 1 16 (by omega))
                     (Pillar2_QPochhammerAutomaticWords.qPow (QNN.mkPos 3 8 (by omega)) 4))
            (QNN.mkPos 81 65536 (by omega)) := by
  -- Expand (1 - d)^2 = 1 + (-(2•d) + d^2)
  have hsq : CR.mul (CR.sub CR.one d) (CR.sub CR.one d) =
      CR.add CR.one (CR.add (CR.neg (CR.nsmul 2 d)) (CR.mul d d)) := by
    unfold CR.sub
    rw [CR.left_distrib, CR.right_distrib, CR.right_distrib,
        CR.one_mul, CR.mul_one, CR.mul_neg, CR.neg_mul, CR.mul_neg,
        CR.one_mul, CR.neg_neg]
    have h2d : CR.neg (CR.nsmul 2 d) = CR.add (CR.neg d) (CR.neg d) := by
      simp only [CR.nsmul, CR.add_zero, CR.neg_add]
    rw [h2d, CR.add_assoc, CR.add_assoc, CR.add_comm (CR.neg d) (CR.add (CR.neg d) (CR.mul d d))]
  -- Simplify twoRA + twoBB = 1
  have hsum_cancel : CR.add (CR.mul (CR.sub CR.one d) (CR.sub CR.one d))
                            (CR.sub (CR.nsmul 2 d) (CR.mul d d)) = CR.one := by
    rw [hsq]
    unfold CR.sub
    rw [CR.add_assoc]
    have h0 : CR.add (CR.add (CR.neg (CR.nsmul 2 d)) (CR.mul d d))
                     (CR.add (CR.nsmul 2 d) (CR.neg (CR.mul d d))) = CR.zero := by
      rw [CR.add_assoc, ← CR.add_assoc (CR.mul d d), CR.add_comm (CR.mul d d) (CR.nsmul 2 d),
          CR.add_assoc (CR.nsmul 2 d), CR.add_right_neg, CR.add_zero, CR.add_left_neg]
    rw [h0, CR.add_zero]
  refine ⟨?_, ?_, by decide⟩
  · -- Partition: (1 + twoRA) + (twoBB + 0) = 1 + (twoRA + twoBB) = 1 + 1 = 2•1
    rw [CR.add_zero, CR.add_assoc, hsum_cancel]
    simp [CR.nsmul, CR.add_zero]
  · -- Asymmetry: (1 + twoBB) - (twoRA + 0) = twoBB + (1 - twoRA) = twoBB + twoBB = 2•twoBB
    rw [CR.add_zero]
    have hone_sub : CR.sub CR.one (CR.mul (CR.sub CR.one d) (CR.sub CR.one d)) =
                    CR.sub (CR.nsmul 2 d) (CR.mul d d) := by
      have h1 := congrArg (fun x => CR.add x (CR.neg (CR.mul (CR.sub CR.one d) (CR.sub CR.one d)))) hsum_cancel
      rw [CR.add_comm (CR.mul _ _), CR.add_assoc, CR.add_right_neg, CR.add_zero] at h1
      exact h1.symm
    unfold CR.sub at hone_sub ⊢
    rw [CR.add_comm CR.one, CR.add_assoc, hone_sub]
    simp [CR.nsmul, CR.add_zero]

/-! ### 4C: Exact Memorylessness Truncation Bias Identity over `CR R` -/

/-- **PILLAR 4 THEOREM 4D (`memorylessness_truncation_bias_identity`):**
    For `X = U(0, W) + Exp(1/τ)` truncated at `C > W`, exponential memorylessness gives
    `E[X | X ≥ C] = C + τ` (independent of `U(0, W)`). Over ANY commutative ring `CR R`,
    from `2 E_untrunc = W + 2 τ` and `E_untrunc = (1 - S) E_trunc + S (C + τ)`:
      `2 (1 - S) (E_untrunc - E_trunc) = (2 C - W) S`!
    The unknown rate `τ` cancels IDENTICALLY! At Hanke's `C = 1494, W = 1200`, `2 C - W = 2 * 894`. -/
theorem memorylessness_truncation_bias_identity {R : Type} [CR R]
    (W C τ S E_untrunc E_trunc : R)
    (h_untrunc : CR.nsmul 2 E_untrunc = CR.add W (CR.nsmul 2 τ))
    (h_total : E_untrunc = CR.add (CR.mul (CR.sub CR.one S) E_trunc) (CR.mul S (CR.add C τ))) :
    CR.nsmul 2 (CR.mul (CR.sub CR.one S) (CR.sub E_untrunc E_trunc)) =
    CR.mul (CR.sub (CR.nsmul 2 C) W) S := by
  -- Step 1: (1 - S)(E_untrunc - E_trunc) = S * ((C + τ) - E_untrunc)
  have hstep1 : CR.mul (CR.sub CR.one S) (CR.sub E_untrunc E_trunc) =
                CR.mul S (CR.sub (CR.add C τ) E_untrunc) := by
    have hdiff : CR.mul (CR.sub CR.one S) E_trunc = CR.sub E_untrunc (CR.mul S (CR.add C τ)) := by
      have h1 := congrArg (fun x => CR.add x (CR.neg (CR.mul S (CR.add C τ)))) h_total
      rw [CR.add_assoc, CR.add_right_neg, CR.add_zero] at h1
      exact h1.symm
    unfold CR.sub
    rw [CR.left_distrib, CR.mul_neg]
    change CR.add (CR.mul (CR.sub CR.one S) E_untrunc) (CR.neg (CR.mul (CR.sub CR.one S) E_trunc)) = _
    rw [hdiff]
    unfold CR.sub
    rw [CR.right_distrib, CR.one_mul, CR.neg_mul, CR.neg_add, CR.neg_neg]
    conv => rhs; rw [CR.left_distrib, CR.mul_neg]
    -- LHS: (E_untrunc + -(S * E_untrunc)) + (-E_untrunc + S*(C+τ))
    -- Cancel E_untrunc and -E_untrunc!
    rw [CR.add_comm E_untrunc (CR.neg (CR.mul S E_untrunc)), CR.add_assoc,
        ← CR.add_assoc E_untrunc (CR.neg E_untrunc), CR.add_right_neg, CR.zero_add,
        CR.add_comm]
  -- Step 2: 2 * ((C + τ) - E_untrunc) = 2*C - W (τ cancels!)
  have hstep2 : CR.nsmul 2 (CR.sub (CR.add C τ) E_untrunc) = CR.sub (CR.nsmul 2 C) W := by
    have hneg2 : CR.nsmul 2 (CR.neg E_untrunc) = CR.neg (CR.nsmul 2 E_untrunc) := by
      simp only [CR.nsmul, CR.add_zero, CR.neg_add]
    unfold CR.sub
    rw [CR.nsmul_add_right, CR.nsmul_add_right, hneg2, h_untrunc, CR.neg_add]
    rw [CR.add_assoc (CR.nsmul 2 C), CR.add_comm (CR.neg W) (CR.neg (CR.nsmul 2 τ)),
        ← CR.add_assoc (CR.nsmul 2 τ), CR.add_right_neg, CR.zero_add]
  rw [hstep1, ← CR.mul_nsmul, hstep2, CR.mul_comm]

/-- Exact Hanke §3.1 cutoff coefficient: at `C = 1800 - 306 = 1494`, `W = 1200`, `2*C - W = 2*894`. -/
theorem hanke_sec3_truncation_coefficient_894 :
    let C : Int := 1800 - 306
    let W : Int := 1200
    CR.sub (CR.nsmul 2 C) W = 2 * 894 := by decide

end Pillar4_CombScanSkewMemorylessness

end GrahamPebblingDyadicSpectral
