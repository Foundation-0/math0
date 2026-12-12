/-
  PositiveKernelObstructionCone.lean — Pure-Init Lean 4.36.0 (`[]` Axioms) Formalisation of
  the Unified Positive-Definite Moment & Schur-Complement Kernel-Cone Obstruction Theory:

  1. Constructive Ordered Integral Domain `Z` and Exact Positive-Denominator Rationals `Q`
     with zero `propext`, zero `Classical.choice`, zero `Quot.sound`, and zero external packages.
  2. Abstract Signed-Cone Dual Obstruction & Punctured-Support Weak Duality:
     - Constructive Farkas / separating-functional cone obstruction (`y >= 0 /\ <y, z> < 0 -> ¬(z >= 0)`),
       single-coordinate negative-entry obstruction, and punctured-support dual bound where
       excluding `u_{k} = 0` frees the sign of `f_k`.
  3. Abstract Schur-Complement Quadratic-Cone Positivity & Pair-Sum Incidence Gram Realization (`Q = M^T M`):
     - Pair-sum Gram positivity `sum_{(u,v) in E} (x_u + x_v)^2 >= 0` and exact anticommutation kernel law.
     - Eigenmode Schur sum-of-squares identity
         `(k_1 mu + gamma)(k_1 mu eta^2 + gamma(c - eta)^2) == k_1 gamma mu c^2 + ((k_1 mu + gamma) eta - gamma c)^2`,
       global Schur lower bound, exact kernel-inertia transfer `E(x, y) == 0 <-> (x == y /\ M x == 0)`,
       and cross-multiplied harmonic resolvent monotonicity `mu -> (k_1 gamma mu) / (k_1 mu + gamma)`.
     - Sharp bipartite parity breakdown wall on `1^perp`: balanced two-colouring zero-mode collapse
       (`C_4`, `K_{2,2}`) vs odd-cycle alternating-walk annihilation (`2 x_{v_0} == 0 -> x_{v_0} == 0`,
       `C_3`, `C_5`, Petersen) and unbalanced star `K_{1, m+2}` trace-coupling obstruction.
  4. Orthogonal Krawtchouk Moment Cone (`K^T D K = q^n D`) & Top-Coordinate Boundary Wall:
     - Pure-`Init` polynomial Krawtchouk generator `(1 - T)^w (1 + (q - 1) T)^m`, kernel-verified
       weighted involutive orthogonality `K^T D K = q^n D`, and abstract inverse-shortening primal lift
       conservation `S_low + u_{n+1} == q S_n`.
     - Exact constructive boundary certificate across `n = 53 -> 54 -> 55 -> 56` (`q = 7, d_min = 39`):
       two exact `q`-fold lifts (`u_54^(54) = 17283968 / 21329 > 0`, `u_55^(55) = 96820872837 / 15512 > 0`,
       `49x` escape) followed by sharp step-3 top-coordinate dual obstruction
       `277 * u_56^(56) = -20422967058 < 0` and strict sub-`q` dual bound `6688465500717 / 505 < 7 * mu(55)`.
  5. Barycentric Two-Channel Curvature Cone (`(s + 2 - d)(4 - rho) + d rho`) & Threshold `d = s + 2`:
     - Exact homogeneous algebraic identity `4(s + 1 - d)q - ((s + 2) p - 4 q) + 2 d p == (s + 2 - d)(4 q - p) + d p`.
     - Universal strict positivity for all `d <= s + 2` across `0 < rho <= 4` vs universal near-origin
       cone reversal for all `d >= s + 3` below `rho_* = 4(d - s - 2) / (2 d - s - 2) in (0, 4)`,
       certified on `S^4(Q)` at `(d, s) = (4, 1)` (`rho_* = 4/5`) with rational unit vectors giving
       `-2 < 0` (`rho = 2/5`), `0` (`rho = 4/5`), and `+6 > 0` (`rho = 2`).
-/

namespace PositiveKernelObstructionCone

/-! ## Section 1: Pure-`Init` Natural-Number Helpers (Zero `propext`) -/

private theorem nat_add_mul_local (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc_local (a b : Nat) : ∀ (c : Nat), (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    rw [Nat.mul_succ (a * b) c, Nat.mul_succ b c, Nat.mul_add a (b * c) b, nat_mul_assoc_local a b c]

private theorem nat_add4_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d, ← Nat.add_assoc]

private theorem nat_add_right_cancel_local {a b : Nat} : ∀ {k}, a + k = b + k → a = b
  | 0, h => h
  | _ + 1, h => nat_add_right_cancel_local (Nat.succ.inj h)

private theorem nat_exists_eq_add_of_le_local {a b : Nat} (h : a ≤ b) : ∃ d, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem nat_le_of_add_le_add_right_local {a b k : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  obtain ⟨d, hd⟩ := nat_exists_eq_add_of_le_local h
  have hre : (a + k) + d = (a + d) + k := by
    rw [Nat.add_assoc a k d, Nat.add_comm k d, ← Nat.add_assoc a d k]
  rw [hre] at hd
  have hba : b = a + d := nat_add_right_cancel_local hd
  rw [hba]
  exact Nat.le_add_right a d

private theorem nat_lt_of_add_lt_add_right_local {a b k : Nat} (h : a + k < b + k) : a < b := by
  have hle : (a + 1) + k ≤ b + k := by
    rw [Nat.add_assoc a 1 k, Nat.add_comm 1 k, ← Nat.add_assoc a k 1]
    exact Nat.succ_le_of_lt h
  exact nat_le_of_add_le_add_right_local hle

private theorem nat_mul_pos_local {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  obtain ⟨ka, hka⟩ := nat_exists_eq_add_of_le_local (Nat.succ_le_of_lt ha)
  obtain ⟨kb, hkb⟩ := nat_exists_eq_add_of_le_local (Nat.succ_le_of_lt hb)
  rw [hka, hkb, Nat.one_add, Nat.one_add, Nat.succ_mul, Nat.add_succ]
  exact Nat.zero_lt_succ _

private theorem nat_beq_true_local : ∀ {x y : Nat}, Nat.beq x y = true → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_beq_true_local h)

private theorem nat_ble_true_local : ∀ {x y : Nat}, Nat.ble x y = true → x ≤ y
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | _ + 1, _ + 1, h => Nat.succ_le_succ (nat_ble_true_local h)

/-! ## Section 2: Constructive Ordered Integral Domain `Z` (`p - n`, Literal `[]` Axioms) -/

set_option genInjectivity false in
structure Z where
  p : Nat
  n : Nat

namespace Z

def ofNat (k : Nat) : Z := ⟨k, 0⟩
def negOfNat (k : Nat) : Z := ⟨0, k⟩
def zero : Z := ⟨0, 0⟩
def one : Z := ⟨1, 0⟩
def two : Z := ⟨2, 0⟩
def four : Z := ⟨4, 0⟩
def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def neg (a : Z) : Z := ⟨a.n, a.p⟩
def sub (a b : Z) : Z := add a (neg b)
def mul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def sq (a : Z) : Z := mul a a

def eq (a b : Z) : Prop := a.p + b.n = b.p + a.n
def le (a b : Z) : Prop := a.p + b.n ≤ b.p + a.n
def lt (a b : Z) : Prop := a.p + b.n < b.p + a.n

def eqBool (a b : Z) : Bool := Nat.beq (a.p + b.n) (b.p + a.n)
def leBool (a b : Z) : Bool := Nat.ble (a.p + b.n) (b.p + a.n)
def ltBool (a b : Z) : Bool := Nat.ble (a.p + b.n + 1) (b.p + a.n)

theorem eq_of_eqBool {a b : Z} (h : eqBool a b = true) : eq a b := nat_beq_true_local h
theorem le_of_leBool {a b : Z} (h : leBool a b = true) : le a b := nat_ble_true_local h
theorem lt_of_ltBool {a b : Z} (h : ltBool a b = true) : lt a b := nat_ble_true_local h

theorem eq_refl (a : Z) : eq a a := rfl
theorem eq_symm {a b : Z} (h : eq a b) : eq b a := h.symm

theorem eq_trans {a b c : Z} (h1 : eq a b) (h2 : eq b c) : eq a c := by
  unfold eq at *
  have hsum : (a.p + b.n) + (b.p + c.n) = (b.p + a.n) + (c.p + b.n) := by rw [h1, h2]
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_add_right_cancel_local hsum

theorem eq_add {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (add a c) (add b d) := by
  unfold eq add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n, h1, h2]

theorem eq_neg {a b : Z} (h : eq a b) : eq (neg a) (neg b) := by
  unfold eq neg at *
  rw [Nat.add_comm a.n b.p, Nat.add_comm b.n a.p]
  exact h.symm

theorem eq_sub {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (sub a c) (sub b d) :=
  eq_add h1 (eq_neg h2)

theorem add_comm (a b : Z) : eq (add a b) (add b a) := by
  unfold eq add
  rw [Nat.add_comm a.p b.p, Nat.add_comm a.n b.n]

theorem add_assoc (a b c : Z) : eq (add (add a b) c) (add a (add b c)) := by
  unfold eq add
  rw [Nat.add_assoc a.p b.p c.p, Nat.add_assoc a.n b.n c.n]

theorem add4_swap (a b c d : Z) : eq (add (add a b) (add c d)) (add (add a c) (add b d)) := by
  unfold eq add
  rw [nat_add4_swap a.p b.p c.p d.p, nat_add4_swap a.n b.n c.n d.n]

theorem add_zero (a : Z) : eq (add a zero) a := by
  unfold eq add zero
  rw [Nat.add_zero, Nat.add_zero]

theorem zero_add (a : Z) : eq (add zero a) a :=
  eq_trans (add_comm zero a) (add_zero a)

theorem add_neg_cancel (a : Z) : eq (add a (neg a)) zero := by
  unfold eq add neg zero
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a.p a.n]

theorem neg_add_cancel (a : Z) : eq (add (neg a) a) zero :=
  eq_trans (add_comm (neg a) a) (add_neg_cancel a)

theorem neg_neg (a : Z) : eq (neg (neg a)) a := rfl
theorem neg_add (a b : Z) : eq (neg (add a b)) (add (neg a) (neg b)) := rfl
theorem neg_sub (a b : Z) : eq (neg (sub a b)) (sub b a) := add_comm (neg a) b
theorem sub_self (a : Z) : eq (sub a a) zero := add_neg_cancel a

theorem sub_add_cancel (a b : Z) : eq (add (sub a b) b) a :=
  eq_trans (add_assoc a (neg b) b) (eq_trans (eq_add (eq_refl a) (neg_add_cancel b)) (add_zero a))

theorem add_sub_cancel (a b : Z) : eq (sub (add a b) b) a :=
  eq_trans (add_assoc a b (neg b)) (eq_trans (eq_add (eq_refl a) (add_neg_cancel b)) (add_zero a))

theorem mul_comm (a b : Z) : eq (mul a b) (mul b a) := by
  unfold eq mul
  rw [Nat.mul_comm a.p b.p, Nat.mul_comm a.n b.n,
      Nat.mul_comm a.p b.n, Nat.mul_comm a.n b.p,
      Nat.add_comm (b.n * a.p) (b.p * a.n)]

theorem mul_zero (a : Z) : eq (mul a zero) zero := by
  unfold eq mul zero
  rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero]

theorem zero_mul (a : Z) : eq (mul zero a) zero :=
  eq_trans (mul_comm zero a) (mul_zero a)

theorem mul_one (a : Z) : eq (mul a one) a := by
  unfold eq mul one
  rw [Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem one_mul (a : Z) : eq (mul one a) a :=
  eq_trans (mul_comm one a) (mul_one a)

theorem mul_add (a b c : Z) : eq (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eq mul add
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_add4_swap (a.p * b.p) (a.p * c.p) (a.n * b.n) (a.n * c.n)]
  rw [nat_add4_swap (a.p * b.n) (a.p * c.n) (a.n * b.p) (a.n * c.p)]

theorem add_mul (a b c : Z) : eq (mul (add a b) c) (add (mul a c) (mul b c)) :=
  eq_trans (mul_comm (add a b) c)
    (eq_trans (mul_add c a b) (eq_add (mul_comm c a) (mul_comm c b)))

theorem mul_neg_right (a b : Z) : eq (mul a (neg b)) (neg (mul a b)) := by
  unfold eq mul neg
  rw [Nat.add_comm (a.p * b.p) (a.n * b.n), Nat.add_comm (a.p * b.n) (a.n * b.p)]

theorem mul_neg_left (a b : Z) : eq (mul (neg a) b) (neg (mul a b)) :=
  eq_trans (mul_comm (neg a) b) (eq_trans (mul_neg_right b a) (eq_neg (mul_comm b a)))

theorem neg_mul_neg (a b : Z) : eq (mul (neg a) (neg b)) (mul a b) :=
  eq_trans (mul_neg_left a (neg b)) (eq_trans (eq_neg (mul_neg_right a b)) (neg_neg (mul a b)))

theorem mul_sub (a b c : Z) : eq (mul a (sub b c)) (sub (mul a b) (mul a c)) :=
  eq_trans (mul_add a b (neg c)) (eq_add (eq_refl _) (mul_neg_right a c))

theorem sub_mul (a b c : Z) : eq (mul (sub a b) c) (sub (mul a c) (mul b c)) :=
  eq_trans (add_mul a (neg b) c) (eq_add (eq_refl _) (mul_neg_left b c))

theorem eq_mul_right {a b : Z} (c : Z) (h : eq a b) : eq (mul a c) (mul b c) := by
  change a.p + b.n = b.p + a.n at h
  change (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
       = (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
  have h1 : (a.p + b.n) * c.p = (b.p + a.n) * c.p := congrArg (fun t => t * c.p) h
  have h2 : (b.p + a.n) * c.n = (a.p + b.n) * c.n := congrArg (fun t => t * c.n) h.symm
  rw [nat_add_mul_local, nat_add_mul_local] at h1 h2
  have hsum : (a.p * c.p + b.n * c.p) + (b.p * c.n + a.n * c.n) =
              (b.p * c.p + a.n * c.p) + (a.p * c.n + b.n * c.n) := by rw [h1, h2]
  rw [nat_add4_swap (a.p * c.p) (b.n * c.p) (b.p * c.n) (a.n * c.n)] at hsum
  rw [nat_add4_swap (b.p * c.p) (a.n * c.p) (a.p * c.n) (b.n * c.n)] at hsum
  rw [Nat.add_comm (a.p * c.p) (b.p * c.n)] at hsum
  have hl :
      (a.p * c.p + a.n * c.n) + (b.p * c.n + b.n * c.p)
      = (b.p * c.n + a.p * c.p) + (b.n * c.p + a.n * c.n) := by
    rw [nat_add4_swap (a.p * c.p) (a.n * c.n) (b.p * c.n) (b.n * c.p),
        Nat.add_comm (a.p * c.p) (b.p * c.n), Nat.add_comm (a.n * c.n) (b.n * c.p)]
  have hr :
      (b.p * c.p + b.n * c.n) + (a.p * c.n + a.n * c.p)
      = (b.p * c.p + a.p * c.n) + (a.n * c.p + b.n * c.n) := by
    rw [nat_add4_swap (b.p * c.p) (b.n * c.n) (a.p * c.n) (a.n * c.p),
        Nat.add_comm (b.n * c.n) (a.n * c.p)]
  rw [hl, hr]
  exact hsum

theorem eq_mul_left (a : Z) {b c : Z} (h : eq b c) : eq (mul a b) (mul a c) :=
  eq_trans (mul_comm a b) (eq_trans (eq_mul_right a h) (mul_comm c a))

theorem eq_mul {a b c d : Z} (h1 : eq a b) (h2 : eq c d) : eq (mul a c) (mul b d) :=
  eq_trans (eq_mul_right c h1) (eq_mul_left b h2)

theorem mul_assoc (a b c : Z) : eq (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eq mul
  have lp : (a.p * b.p + a.n * b.n) * c.p + (a.p * b.n + a.n * b.p) * c.n =
      (a.p * (b.p * c.p) + a.p * (b.n * c.n)) + (a.n * (b.n * c.p) + a.n * (b.p * c.n)) := by
    rw [nat_add_mul_local, nat_add_mul_local,
        nat_mul_assoc_local, nat_mul_assoc_local, nat_mul_assoc_local, nat_mul_assoc_local]
    exact nat_add4_swap _ _ _ _
  have rp : a.p * (b.p * c.p + b.n * c.n) + a.n * (b.p * c.n + b.n * c.p) =
      (a.p * (b.p * c.p) + a.p * (b.n * c.n)) + (a.n * (b.n * c.p) + a.n * (b.p * c.n)) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_comm (a.n * (b.p * c.n)) (a.n * (b.n * c.p))]
  have ln : (a.p * b.p + a.n * b.n) * c.n + (a.p * b.n + a.n * b.p) * c.p =
      (a.p * (b.p * c.n) + a.p * (b.n * c.p)) + (a.n * (b.p * c.p) + a.n * (b.n * c.n)) := by
    rw [nat_add_mul_local, nat_add_mul_local,
        nat_mul_assoc_local, nat_mul_assoc_local, nat_mul_assoc_local, nat_mul_assoc_local]
    rw [nat_add4_swap (a.p * (b.p * c.n)) (a.n * (b.n * c.n))
                      (a.p * (b.n * c.p)) (a.n * (b.p * c.p)),
        Nat.add_comm (a.n * (b.n * c.n)) (a.n * (b.p * c.p))]
  have rn : a.p * (b.p * c.n + b.n * c.p) + a.n * (b.p * c.p + b.n * c.n) =
      (a.p * (b.p * c.n) + a.p * (b.n * c.p)) + (a.n * (b.p * c.p) + a.n * (b.n * c.n)) := by
    rw [Nat.mul_add, Nat.mul_add]
  rw [lp, rp, ln, rn]

theorem ofNat_mul (a b : Nat) : eq (ofNat (a * b)) (mul (ofNat a) (ofNat b)) := by
  change (a * b) + (0 + 0 * b) = a * b
  rw [Nat.zero_mul, Nat.add_zero]

theorem le_refl (a : Z) : le a a := Nat.le_refl _

theorem le_of_eq {a b : Z} (h : eq a b) : le a b := by
  unfold eq le at *
  rw [h]
  exact Nat.le_refl _

theorem le_of_lt {a b : Z} (h : lt a b) : le a b := Nat.le_of_lt h

theorem le_trans {a b c : Z} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hsum : (a.p + b.n) + (b.p + c.n) ≤ (b.p + a.n) + (c.p + b.n) := Nat.add_le_add h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_le_of_add_le_add_right_local hsum

theorem lt_of_le_of_lt {a b c : Z} (h1 : le a b) (h2 : lt b c) : lt a c := by
  unfold le lt at *
  have hsum : (a.p + b.n) + (b.p + c.n) < (b.p + a.n) + (c.p + b.n) :=
    Nat.add_lt_add_of_le_of_lt h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_lt_of_add_lt_add_right_local hsum

theorem lt_of_lt_of_le {a b c : Z} (h1 : lt a b) (h2 : le b c) : lt a c := by
  unfold le lt at *
  have hsum : (a.p + b.n) + (b.p + c.n) < (b.p + a.n) + (c.p + b.n) :=
    Nat.add_lt_add_of_lt_of_le h1 h2
  have hl : (a.p + b.n) + (b.p + c.n) = (a.p + c.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p c.n, nat_add4_swap a.p b.n c.n b.p, Nat.add_comm b.n b.p]
  have hr : (b.p + a.n) + (c.p + b.n) = (c.p + a.n) + (b.p + b.n) := by
    rw [Nat.add_comm b.p a.n, nat_add4_swap a.n b.p c.p b.n, Nat.add_comm a.n c.p]
  rw [hl, hr] at hsum
  exact nat_lt_of_add_lt_add_right_local hsum

theorem lt_trans {a b c : Z} (h1 : lt a b) (h2 : lt b c) : lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem lt_of_eq_left {a b c : Z} (hab : eq a b) (hbc : lt b c) : lt a c :=
  lt_of_le_of_lt (le_of_eq hab) hbc

theorem lt_of_eq_right {a b c : Z} (hab : lt a b) (hbc : eq b c) : lt a c :=
  lt_of_lt_of_le hab (le_of_eq hbc)

theorem le_of_eq_left {a b c : Z} (hab : eq a b) (hbc : le b c) : le a c :=
  le_trans (le_of_eq hab) hbc

theorem le_of_eq_right {a b c : Z} (hab : le a b) (hbc : eq b c) : le a c :=
  le_trans hab (le_of_eq hbc)

theorem lt_irrefl_eq {a b : Z} (hlt : lt a b) (heq : eq a b) : False := by
  unfold lt eq at *
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

theorem not_lt_of_le {a b : Z} (hle : le a b) (hlt : lt b a) : False :=
  lt_irrefl_eq (lt_of_le_of_lt hle hlt) (eq_refl a)

theorem le_add {a b c d : Z} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  unfold le add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n]
  exact Nat.add_le_add h1 h2

theorem lt_add_of_le_of_lt {a b c d : Z} (h1 : le a b) (h2 : lt c d) : lt (add a c) (add b d) := by
  unfold le lt add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n]
  exact Nat.add_lt_add_of_le_of_lt h1 h2

theorem lt_add_of_lt_of_le {a b c d : Z} (h1 : lt a b) (h2 : le c d) : lt (add a c) (add b d) := by
  unfold le lt add at *
  rw [nat_add4_swap a.p c.p b.n d.n, nat_add4_swap b.p d.p a.n c.n]
  exact Nat.add_lt_add_of_lt_of_le h1 h2

theorem lt_neg_swap {a b : Z} (h : lt a b) : lt (neg b) (neg a) := by
  unfold lt neg at *
  rw [Nat.add_comm b.n a.p, Nat.add_comm a.n b.p]
  exact h

theorem sub_nonneg_of_le {a b : Z} (h : le a b) : le zero (sub b a) := by
  change 0 + (b.n + a.p) ≤ (b.p + a.n) + 0
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p]
  exact h

theorem sub_pos_of_lt {a b : Z} (h : lt a b) : lt zero (sub b a) := by
  change 0 + (b.n + a.p) < (b.p + a.n) + 0
  rw [Nat.zero_add, Nat.add_zero, Nat.add_comm b.n a.p]
  exact h

theorem trichotomy_zero (a : Z) : lt a zero ∨ eq a zero ∨ lt zero a := by
  change a.p + 0 < 0 + a.n ∨ a.p + 0 = 0 + a.n ∨ 0 + a.n < a.p + 0
  rw [Nat.add_zero, Nat.zero_add]
  cases Nat.lt_or_ge a.p a.n with
  | inl hlt => exact Or.inl hlt
  | inr hge =>
    cases Nat.lt_or_eq_of_le hge with
    | inl hgt => exact Or.inr (Or.inr hgt)
    | inr heq => exact Or.inr (Or.inl heq.symm)

theorem mul_pos {a b : Z} (ha : lt zero a) (hb : lt zero b) : lt zero (mul a b) := by
  change 0 + a.n < a.p + 0 at ha
  change 0 + b.n < b.p + 0 at hb
  rw [Nat.zero_add, Nat.add_zero] at ha hb
  obtain ⟨ka, hka⟩ := nat_exists_eq_add_of_le_local (Nat.succ_le_of_lt ha)
  obtain ⟨kb, hkb⟩ := nat_exists_eq_add_of_le_local (Nat.succ_le_of_lt hb)
  have hap : a.p = a.n + (ka + 1) := by
    rw [hka, Nat.succ_add a.n ka, ← Nat.add_succ a.n ka]
  have hbp : b.p = b.n + (kb + 1) := by
    rw [hkb, Nat.succ_add b.n kb, ← Nat.add_succ b.n kb]
  change 0 + (a.p * b.n + a.n * b.p) < (a.p * b.p + a.n * b.n) + 0
  rw [Nat.zero_add, Nat.add_zero, hap, hbp]
  have hexp1 : ((a.n + (ka + 1)) * (b.n + (kb + 1)) + a.n * b.n) =
      ((a.n + (ka + 1)) * b.n + a.n * (b.n + (kb + 1))) + (ka + 1) * (kb + 1) := by
    rw [nat_add_mul_local a.n (ka + 1) (b.n + (kb + 1)),
        Nat.mul_add a.n b.n (kb + 1),
        Nat.mul_add (ka + 1) b.n (kb + 1),
        nat_add_mul_local a.n (ka + 1) b.n]
    let U := a.n * b.n + a.n * (kb + 1)
    let V := (ka + 1) * b.n
    let W := (ka + 1) * (kb + 1)
    let Z0 := a.n * b.n
    change (U + (V + W)) + Z0 = (Z0 + V) + U + W
    rw [← Nat.add_assoc U V W,
        Nat.add_assoc (U + V) W Z0,
        Nat.add_comm W Z0,
        ← Nat.add_assoc (U + V) Z0 W,
        Nat.add_comm (U + V) Z0,
        Nat.add_comm U V,
        ← Nat.add_assoc Z0 V U]
  rw [hexp1]
  have hpos : 0 < (ka + 1) * (kb + 1) :=
    nat_mul_pos_local (Nat.zero_lt_succ ka) (Nat.zero_lt_succ kb)
  have hlt_add := Nat.add_lt_add_left hpos ((a.n + (ka + 1)) * b.n + a.n * (b.n + (kb + 1)))
  rw [Nat.add_zero] at hlt_add
  exact hlt_add

theorem mul_neg_of_pos_neg {a b : Z} (ha : lt zero a) (hb : lt b zero) : lt (mul a b) zero := by
  have hnb : lt zero (neg b) := lt_neg_swap hb
  have hp : lt zero (mul a (neg b)) := mul_pos ha hnb
  have hp2 : lt zero (neg (mul a b)) := lt_of_eq_right hp (mul_neg_right a b)
  exact lt_neg_swap hp2

theorem mul_pos_of_neg_neg {a b : Z} (ha : lt a zero) (hb : lt b zero) : lt zero (mul a b) := by
  have hna : lt zero (neg a) := lt_neg_swap ha
  have hnb : lt zero (neg b) := lt_neg_swap hb
  have hp : lt zero (mul (neg a) (neg b)) := mul_pos hna hnb
  exact lt_of_eq_right hp (neg_mul_neg a b)

theorem mul_nonneg {a b : Z} (ha : le zero a) (hb : le zero b) : le zero (mul a b) := by
  cases trichotomy_zero a with
  | inl ha_neg => exact False.elim (Nat.not_lt_of_ge ha ha_neg)
  | inr ha_rest =>
    cases ha_rest with
    | inl ha0 => exact le_of_eq (eq_symm (eq_trans (eq_mul_right b ha0) (zero_mul b)))
    | inr ha_pos =>
      cases trichotomy_zero b with
      | inl hb_neg => exact False.elim (Nat.not_lt_of_ge hb hb_neg)
      | inr hb_rest =>
        cases hb_rest with
        | inl hb0 => exact le_of_eq (eq_symm (eq_trans (eq_mul_left a hb0) (mul_zero a)))
        | inr hb_pos => exact le_of_lt (mul_pos ha_pos hb_pos)

theorem sq_nonneg (a : Z) : le zero (sq a) := by
  unfold sq
  cases trichotomy_zero a with
  | inl hneg => exact le_of_lt (mul_pos_of_neg_neg hneg hneg)
  | inr hrest =>
    cases hrest with
    | inl h0 => exact le_of_eq (eq_symm (eq_trans (eq_mul_right a h0) (zero_mul a)))
    | inr hpos => exact le_of_lt (mul_pos hpos hpos)

theorem sq_pos_of_ne_zero {a : Z} (hne : ¬ eq a zero) : lt zero (sq a) := by
  unfold sq
  cases trichotomy_zero a with
  | inl hneg => exact mul_pos_of_neg_neg hneg hneg
  | inr hrest =>
    cases hrest with
    | inl h0 => exact False.elim (hne h0)
    | inr hpos => exact mul_pos hpos hpos

theorem sq_eq_zero_imp {a : Z} (h0 : eq (sq a) zero) : eq a zero := by
  cases trichotomy_zero a with
  | inl hneg => exact False.elim (lt_irrefl_eq (mul_pos_of_neg_neg hneg hneg) (eq_symm h0))
  | inr hrest =>
    cases hrest with
    | inl hz => exact hz
    | inr hpos => exact False.elim (lt_irrefl_eq (mul_pos hpos hpos) (eq_symm h0))

theorem mul_eq_zero_imp {a b : Z} (hab : eq (mul a b) zero) : eq a zero ∨ eq b zero := by
  cases trichotomy_zero a with
  | inr ha_rest =>
    cases ha_rest with
    | inl ha0 => exact Or.inl ha0
    | inr ha_pos =>
      cases trichotomy_zero b with
      | inl hb_neg =>
        exact absurd hab (fun h0 => lt_irrefl_eq (mul_neg_of_pos_neg ha_pos hb_neg) h0)
      | inr hb_rest =>
        cases hb_rest with
        | inl hb0 => exact Or.inr hb0
        | inr hb_pos =>
          exact absurd (eq_symm hab) (fun h0 => lt_irrefl_eq (mul_pos ha_pos hb_pos) h0)
  | inl ha_neg =>
    cases trichotomy_zero b with
    | inl hb_neg =>
      exact absurd (eq_symm hab) (fun h0 => lt_irrefl_eq (mul_pos_of_neg_neg ha_neg hb_neg) h0)
    | inr hb_rest =>
      cases hb_rest with
      | inl hb0 => exact Or.inr hb0
      | inr hb_pos =>
        have hba : eq (mul b a) zero := eq_trans (mul_comm b a) hab
        exact absurd hba (fun h0 => lt_irrefl_eq (mul_neg_of_pos_neg hb_pos ha_neg) h0)

theorem sum_two_nonneg_eq_zero_imp {a b : Z} (ha : le zero a) (hb : le zero b)
    (hsum : eq (add a b) zero) : eq a zero ∧ eq b zero := by
  cases trichotomy_zero a with
  | inl ha_neg => exact False.elim (Nat.not_lt_of_ge ha ha_neg)
  | inr ha_rest =>
    cases ha_rest with
    | inr ha_pos =>
      have hpos : lt zero (add a b) :=
        lt_of_eq_left (eq_symm (add_zero zero)) (lt_add_of_lt_of_le ha_pos hb)
      exact False.elim (lt_irrefl_eq hpos (eq_symm hsum))
    | inl ha0 =>
      have hb0 : eq b zero :=
        eq_trans (eq_symm (zero_add b)) (eq_trans (eq_add (eq_symm ha0) (eq_refl b)) hsum)
      exact ⟨ha0, hb0⟩

theorem cancel_mul_pos_left {c a b : Z} (hc : lt zero c) (h : eq (mul c a) (mul c b)) : eq a b := by
  have h0 : eq (sub (mul c a) (mul c b)) zero :=
    eq_trans (eq_sub h (eq_refl (mul c b))) (sub_self (mul c b))
  have h1 : eq (mul c (sub a b)) zero :=
    eq_trans (mul_sub c a b) h0
  cases mul_eq_zero_imp h1 with
  | inl hc0 => exact False.elim (lt_irrefl_eq hc (eq_symm hc0))
  | inr hsub0 =>
    have hadd : eq (add (sub a b) b) (add zero b) := eq_add hsub0 (eq_refl b)
    exact eq_trans (eq_symm (sub_add_cancel a b)) (eq_trans hadd (zero_add b))

end Z

/-! ## Section 3: Constructive Exact Rationals `Q` (`num / (denPred + 1)`, Literal `[]` Axioms) -/

set_option genInjectivity false in
structure Q where
  num : Z
  denPred : Nat

namespace Q

def den (q : Q) : Z := Z.ofNat (q.denPred + 1)
def ofZ (z : Z) : Q := ⟨z, 0⟩
def ofNat (k : Nat) : Q := ⟨Z.ofNat k, 0⟩
def zero : Q := ⟨Z.zero, 0⟩
def one : Q := ⟨Z.one, 0⟩

def mulDenPred (a b : Nat) : Nat := a * b + a + b

theorem mulDenPred_succ (a b : Nat) : mulDenPred a b + 1 = (a + 1) * (b + 1) := by
  unfold mulDenPred
  rw [Nat.mul_succ (a + 1) b, nat_add_mul_local a 1 b, Nat.one_mul,
      Nat.add_assoc (a * b) b (a + 1), ← Nat.add_assoc b a 1, Nat.add_comm b a,
      Nat.add_assoc a b 1, ← Nat.add_assoc (a * b) a (b + 1), ← Nat.add_assoc (a * b + a) b 1]

def eq (x y : Q) : Prop := Z.eq (Z.mul x.num y.den) (Z.mul y.num x.den)
def le (x y : Q) : Prop := Z.le (Z.mul x.num y.den) (Z.mul y.num x.den)
def lt (x y : Q) : Prop := Z.lt (Z.mul x.num y.den) (Z.mul y.num x.den)

def eqBool (x y : Q) : Bool := Z.eqBool (Z.mul x.num y.den) (Z.mul y.num x.den)
def leBool (x y : Q) : Bool := Z.leBool (Z.mul x.num y.den) (Z.mul y.num x.den)
def ltBool (x y : Q) : Bool := Z.ltBool (Z.mul x.num y.den) (Z.mul y.num x.den)

def add (x y : Q) : Q :=
  ⟨Z.add (Z.mul x.num y.den) (Z.mul y.num x.den), mulDenPred x.denPred y.denPred⟩
def mul (x y : Q) : Q :=
  ⟨Z.mul x.num y.num, mulDenPred x.denPred y.denPred⟩

theorem eq_of_eqBool {x y : Q} (h : eqBool x y = true) : eq x y := Z.eq_of_eqBool h
theorem le_of_leBool {x y : Q} (h : leBool x y = true) : le x y := Z.le_of_leBool h
theorem lt_of_ltBool {x y : Q} (h : ltBool x y = true) : lt x y := Z.lt_of_ltBool h

theorem den_pos (x : Q) : Z.lt Z.zero x.den := by
  change 0 + 0 < (x.denPred + 1) + 0
  exact Nat.zero_lt_succ x.denPred

theorem eq_refl (x : Q) : eq x x := Z.eq_refl _
theorem eq_symm {x y : Q} (h : eq x y) : eq y x := Z.eq_symm h

theorem eq_trans {x y z : Q} (h1 : eq x y) (h2 : eq y z) : eq x z := by
  unfold eq at *
  have h1z : Z.eq (Z.mul y.den (Z.mul x.num z.den)) (Z.mul y.den (Z.mul z.num x.den)) := by
    have lhs : Z.eq (Z.mul y.den (Z.mul x.num z.den)) (Z.mul (Z.mul x.num y.den) z.den) :=
      Z.eq_trans (Z.eq_symm (Z.mul_assoc y.den x.num z.den))
        (Z.eq_mul_right z.den (Z.mul_comm y.den x.num))
    have mid : Z.eq (Z.mul (Z.mul x.num y.den) z.den) (Z.mul (Z.mul y.num x.den) z.den) :=
      Z.eq_mul_right z.den h1
    have mid2 : Z.eq (Z.mul (Z.mul y.num x.den) z.den) (Z.mul (Z.mul y.num z.den) x.den) :=
      Z.eq_trans (Z.mul_assoc y.num x.den z.den)
        (Z.eq_trans (Z.eq_mul_left y.num (Z.mul_comm x.den z.den))
          (Z.eq_symm (Z.mul_assoc y.num z.den x.den)))
    have mid3 : Z.eq (Z.mul (Z.mul y.num z.den) x.den) (Z.mul (Z.mul z.num y.den) x.den) :=
      Z.eq_mul_right x.den h2
    have rhs : Z.eq (Z.mul (Z.mul z.num y.den) x.den) (Z.mul y.den (Z.mul z.num x.den)) :=
      Z.eq_trans (Z.eq_mul_right x.den (Z.mul_comm z.num y.den))
        (Z.mul_assoc y.den z.num x.den)
    exact Z.eq_trans lhs (Z.eq_trans mid (Z.eq_trans mid2 (Z.eq_trans mid3 rhs)))
  exact Z.cancel_mul_pos_left (den_pos y) h1z

end Q

/-! ## Section 4: Unified Abstract Signed-Cone Dual Obstruction & Punctured Weak Duality -/

def allNonnegListZ : List Z → Prop
  | [] => True
  | x :: xs => Z.le Z.zero x ∧ allNonnegListZ xs

def allNonposListZ : List Z → Prop
  | [] => True
  | x :: xs => Z.le x Z.zero ∧ allNonposListZ xs

def dotListZ : List Z → List Z → Z
  | [], _ => Z.zero
  | _, [] => Z.zero
  | x :: xs, y :: ys => Z.add (Z.mul x y) (dotListZ xs ys)

def sumListZ : List Z → Z
  | [] => Z.zero
  | x :: xs => Z.add x (sumListZ xs)

def listGetZ : List Z → Nat → Z
  | [], _ => Z.zero
  | x :: _, 0 => x
  | _ :: xs, k + 1 => listGetZ xs k

/-- Pairing two vectors in the nonnegative orthant cone `Z_{>= 0}^m` always yields `>= 0`. -/
theorem dotListZ_nonneg_of_allNonneg :
    ∀ (y z : List Z), allNonnegListZ y → allNonnegListZ z → Z.le Z.zero (dotListZ y z)
  | [], _, _, _ => Z.le_refl Z.zero
  | _ :: _, [], _, _ => Z.le_refl Z.zero
  | y0 :: ys, z0 :: zs, ⟨hy0, hys⟩, ⟨hz0, hzs⟩ => by
    unfold dotListZ
    have hHead : Z.le Z.zero (Z.mul y0 z0) := Z.mul_nonneg hy0 hz0
    have ih := dotListZ_nonneg_of_allNonneg ys zs hys hzs
    exact Z.le_of_eq_left (Z.eq_symm (Z.add_zero Z.zero)) (Z.le_add hHead ih)

/-- Master Abstract Signed-Cone Dual Separating Functional Theorem:
    If there exists a nonnegative dual multiplier vector `y >= 0` such that `<y, z> < 0`,
    then `z` is strictly obstructed from belonging to the nonnegative cone `Z_{>= 0}^m`! -/
theorem abstract_signed_cone_dual_obstruction {y z : List Z}
    (hy : allNonnegListZ y) (hNegPair : Z.lt (dotListZ y z) Z.zero) :
    ¬ allNonnegListZ z := by
  intro hz
  have hNonneg := dotListZ_nonneg_of_allNonneg y z hy hz
  exact Z.not_lt_of_le hNonneg hNegPair

/-- Coordinate Projection Specialization: a single negative entry `z_k < 0` (`k < z.length`)
    certifies cone exit (`¬ allNonnegListZ z`). -/
theorem abstract_coordinate_negative_cone_obstruction :
    ∀ (z : List Z) (k : Nat), Z.lt (listGetZ z k) Z.zero → ¬ allNonnegListZ z
  | [], _, hlt => fun _ => Z.lt_irrefl_eq hlt (Z.eq_refl Z.zero)
  | _ :: _, 0, hlt => fun ⟨hz0, _⟩ => Z.not_lt_of_le hz0 hlt
  | _ :: zs, k + 1, hlt => fun ⟨_, hzs⟩ => abstract_coordinate_negative_cone_obstruction zs k hlt hzs

/-- Pairing a nonpositive tail profile `f <= 0` against a nonnegative primal tail `u >= 0` is `<= 0`. -/
theorem dotListZ_nonpos_of_nonpos_nonneg :
    ∀ (f u : List Z), allNonposListZ f → allNonnegListZ u → Z.le (dotListZ f u) Z.zero
  | [], _, _, _ => Z.le_refl Z.zero
  | _ :: _, [], _, _ => Z.le_refl Z.zero
  | f0 :: fs, u0 :: us, ⟨hf0, hfs⟩, ⟨hu0, hus⟩ => by
    unfold dotListZ
    have hnf0 : Z.le Z.zero (Z.neg f0) := by
      have hs := Z.sub_nonneg_of_le hf0
      exact Z.le_of_eq_right hs (Z.zero_add (Z.neg f0))
    have hProdNonneg : Z.le Z.zero (Z.mul (Z.neg f0) u0) := Z.mul_nonneg hnf0 hu0
    have hHeadNonpos : Z.le (Z.mul f0 u0) Z.zero := by
      have h1 : Z.le Z.zero (Z.neg (Z.mul f0 u0)) :=
        Z.le_of_eq_right hProdNonneg (Z.mul_neg_left f0 u0)
      change (Z.mul f0 u0).p + 0 ≤ 0 + (Z.mul f0 u0).n
      change 0 + (Z.mul f0 u0).p ≤ (Z.mul f0 u0).n + 0 at h1
      rw [Nat.add_zero, Nat.zero_add] at h1 ⊢
      exact h1
    have ih := dotListZ_nonpos_of_nonpos_nonneg fs us hfs hus
    exact Z.le_of_eq_right (Z.le_add hHeadNonpos ih) (Z.add_zero Z.zero)

/-- Abstract Moment-Cone Weak Duality Bound:
    Whenever primal `u = u_0 :: u_tail` (`u_tail >= 0`) and dual `f = f_0 :: f_tail` (`f_tail <= 0`)
    satisfy transform positivity `a_0 * sum(u) <= <f, u>`, we have `a_0 * sum(u) <= f_0 * u_0`! -/
theorem abstract_moment_cone_weak_duality {a0 u0 f0 : Z} {uTail fTail : List Z}
    (hu : allNonnegListZ uTail) (hf : allNonposListZ fTail)
    (hTransform : Z.le (Z.mul a0 (Z.add u0 (sumListZ uTail)))
                       (Z.add (Z.mul f0 u0) (dotListZ fTail uTail))) :
    Z.le (Z.mul a0 (Z.add u0 (sumListZ uTail))) (Z.mul f0 u0) := by
  have hTailLe0 := dotListZ_nonpos_of_nonpos_nonneg fTail uTail hf hu
  have hUpper : Z.le (Z.add (Z.mul f0 u0) (dotListZ fTail uTail))
                     (Z.add (Z.mul f0 u0) Z.zero) :=
    Z.le_add (Z.le_refl _) hTailLe0
  exact Z.le_trans hTransform (Z.le_of_eq_right hUpper (Z.add_zero _))

/-- Abstract Punctured-Support Sign-Freedom Law:
    When a coordinate is structurally excluded (`u_star == 0`), ANY dual evaluation `f_star`
    (even `f_star > 0`!) contributes zero (`f_star * u_star == 0`) to `<f, u>`, strictly enlarging
    the admissible dual cone! -/
theorem abstract_punctured_support_sign_freedom (fStar : Z) {uStar : Z} (hu0 : Z.eq uStar Z.zero)
    (fRest uRest : List Z) (hfRest : allNonposListZ fRest) (huRest : allNonnegListZ uRest) :
    Z.le (dotListZ (fStar :: fRest) (uStar :: uRest)) Z.zero := by
  unfold dotListZ
  have hZeroHead : Z.eq (Z.mul fStar uStar) Z.zero :=
    Z.eq_trans (Z.eq_mul_left fStar hu0) (Z.mul_zero fStar)
  have hRest := dotListZ_nonpos_of_nonpos_nonneg fRest uRest hfRest huRest
  have hEq : Z.eq (Z.add (Z.mul fStar uStar) (dotListZ fRest uRest)) (dotListZ fRest uRest) :=
    Z.eq_trans (Z.eq_add hZeroHead (Z.eq_refl (dotListZ fRest uRest))) (Z.zero_add (dotListZ fRest uRest))
  exact Z.le_of_eq_left hEq hRest

/-! ## Section 5: Abstract Schur-Complement Inertia Transfer & Pair-Sum Incidence Gram Cone -/

def pairSumGram : List (Nat × Nat) → List Z → Z
  | [], _ => Z.zero
  | e :: es, x =>
    Z.add (Z.sq (Z.add (listGetZ x e.1) (listGetZ x e.2)))
          (pairSumGram es x)

def allPairsAnticommute : List (Nat × Nat) → List Z → Prop
  | [], _ => True
  | e :: es, x =>
    Z.eq (Z.add (listGetZ x e.1) (listGetZ x e.2)) Z.zero ∧ allPairsAnticommute es x

def listDiffNormSq : List Z → List Z → Z
  | [], _ => Z.zero
  | _ :: _, [] => Z.zero
  | x :: xs, y :: ys => Z.add (Z.sq (Z.sub x y)) (listDiffNormSq xs ys)

def listEqZ : List Z → List Z → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: xs, y :: ys => Z.eq x y ∧ listEqZ xs ys

def schurSeriesFunctional (k1 gamma : Z) (edges : List (Nat × Nat)) (x y : List Z) : Z :=
  Z.add (Z.mul k1 (pairSumGram edges y)) (Z.mul gamma (listDiffNormSq x y))

/-- Pair-sum incidence Gram form `x^T M^T M x = sum_{(u,v) in E} (x_u + x_v)^2` is globally PSD (`>= 0`). -/
theorem pair_sum_gram_nonneg :
    ∀ (edges : List (Nat × Nat)) (x : List Z), Z.le Z.zero (pairSumGram edges x)
  | [], _ => Z.le_refl Z.zero
  | e :: es, x =>
    Z.le_of_eq_left (Z.eq_symm (Z.add_zero Z.zero))
      (Z.le_add (Z.sq_nonneg (Z.add (listGetZ x e.1) (listGetZ x e.2)))
                (pair_sum_gram_nonneg es x))

/-- Exact Kernel Characterization of `Q = M^T M`:
    `pairSumGram edges x == 0` iff `x_u + x_v == 0` on every coupled pair `(u, v) in edges`. -/
theorem pair_sum_gram_eq_zero_iff :
    ∀ (edges : List (Nat × Nat)) (x : List Z),
      Z.eq (pairSumGram edges x) Z.zero ↔ allPairsAnticommute edges x
  | [], _ => ⟨fun _ => trivial, fun _ => Z.eq_refl Z.zero⟩
  | e :: es, x => by
    unfold pairSumGram allPairsAnticommute
    have ih := pair_sum_gram_eq_zero_iff es x
    constructor
    · intro h0
      have hBoth := Z.sum_two_nonneg_eq_zero_imp
        (Z.sq_nonneg _) (pair_sum_gram_nonneg es x) h0
      exact ⟨Z.sq_eq_zero_imp hBoth.1, ih.mp hBoth.2⟩
    · intro ⟨he, hes⟩
      have hSq0 : Z.eq (Z.sq (Z.add (listGetZ x e.1) (listGetZ x e.2))) Z.zero :=
        Z.eq_trans (Z.eq_mul he he) (Z.mul_zero Z.zero)
      exact Z.eq_trans (Z.eq_add hSq0 (ih.mpr hes)) (Z.add_zero Z.zero)

theorem listDiffNormSq_nonneg :
    ∀ (x y : List Z), Z.le Z.zero (listDiffNormSq x y)
  | [], _ => Z.le_refl Z.zero
  | _ :: _, [] => Z.le_refl Z.zero
  | x :: xs, y :: ys =>
    Z.le_of_eq_left (Z.eq_symm (Z.add_zero Z.zero))
      (Z.le_add (Z.sq_nonneg (Z.sub x y)) (listDiffNormSq_nonneg xs ys))

theorem listDiffNormSq_eq_zero_iff :
    ∀ (x y : List Z), x.length = y.length →
      (Z.eq (listDiffNormSq x y) Z.zero ↔ listEqZ x y)
  | [], [], _ => ⟨fun _ => trivial, fun _ => Z.eq_refl Z.zero⟩
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | x :: xs, y :: ys, hlen => by
    unfold listDiffNormSq listEqZ
    have ih := listDiffNormSq_eq_zero_iff xs ys (Nat.succ.inj hlen)
    constructor
    · intro h0
      have hBoth := Z.sum_two_nonneg_eq_zero_imp (Z.sq_nonneg _) (listDiffNormSq_nonneg xs ys) h0
      have hSub0 := Z.sq_eq_zero_imp hBoth.1
      have hxy : Z.eq x y :=
        Z.eq_trans (Z.eq_symm (Z.sub_add_cancel x y))
          (Z.eq_trans (Z.eq_add hSub0 (Z.eq_refl y)) (Z.zero_add y))
      exact ⟨hxy, ih.mp hBoth.2⟩
    · intro ⟨hxy, hrest⟩
      have hSub0 : Z.eq (Z.sub x y) Z.zero :=
        Z.eq_trans (Z.eq_sub hxy (Z.eq_refl y)) (Z.sub_self y)
      have hSq0 : Z.eq (Z.sq (Z.sub x y)) Z.zero :=
        Z.eq_trans (Z.eq_mul hSub0 hSub0) (Z.mul_zero Z.zero)
      exact Z.eq_trans (Z.eq_add hSq0 (ih.mpr hrest)) (Z.add_zero Z.zero)

/-- Abstract Eigenmode Schur-Complement Sum-of-Squares Identity:
    `(k_1 mu + gamma) * (k_1 mu eta^2 + gamma * (c - eta)^2)
      == k_1 * gamma * mu * c^2 + ((k_1 mu + gamma) * eta - gamma * c)^2`! -/
theorem abstract_schur_eigenmode_sos_identity (k1 gamma mu c eta : Z) :
    let km := Z.mul k1 mu
    let d := Z.add km gamma
    Z.eq (Z.mul d (Z.add (Z.mul km (Z.sq eta)) (Z.mul gamma (Z.sq (Z.sub c eta)))))
         (Z.add (Z.mul (Z.mul km gamma) (Z.sq c))
                (Z.sq (Z.sub (Z.mul d eta) (Z.mul gamma c)))) := by
  intro km d
  have sub_sq : ∀ (u v : Z), Z.eq (Z.sq (Z.sub u v))
      (Z.add (Z.sub (Z.sq u) (Z.mul u v)) (Z.sub (Z.sq v) (Z.mul v u))) := by
    intro u v
    exact Z.eq_trans (Z.sub_mul u v (Z.sub u v))
      (Z.eq_add (Z.mul_sub u u v)
        (Z.eq_trans (Z.eq_neg (Z.mul_sub v u v)) (Z.neg_sub (Z.mul v u) (Z.mul v v))))
  have sq_prod : ∀ (u v : Z), Z.eq (Z.sq (Z.mul u v)) (Z.mul (Z.sq u) (Z.sq v)) := by
    intro u v
    unfold Z.sq
    exact Z.eq_trans (Z.mul_assoc u v (Z.mul u v))
      (Z.eq_trans (Z.eq_mul_left u (Z.eq_trans (Z.eq_symm (Z.mul_assoc v u v))
        (Z.eq_trans (Z.eq_mul_right v (Z.mul_comm v u)) (Z.mul_assoc u v v))))
        (Z.eq_symm (Z.mul_assoc u u (Z.mul v v))))
  -- Expand both sides in terms of `km`, `gamma`, `c`, `eta`:
  -- Notice `km * eta^2 + gamma * (c - eta)^2 == d * eta^2 + (gamma * c^2 - gamma * (c * eta + eta * c))`!
  have hInnerL : Z.eq (Z.add (Z.mul km (Z.sq eta)) (Z.mul gamma (Z.sq (Z.sub c eta))))
      (Z.add (Z.mul d (Z.sq eta))
             (Z.sub (Z.mul gamma (Z.sq c)) (Z.mul gamma (Z.add (Z.mul c eta) (Z.mul eta c))))) := by
    have s1 := Z.eq_trans (Z.eq_mul_left gamma (sub_sq c eta))
      (Z.mul_add gamma (Z.sub (Z.sq c) (Z.mul c eta)) (Z.sub (Z.sq eta) (Z.mul eta c)))
    have s2 := Z.eq_add (Z.mul_sub gamma (Z.sq c) (Z.mul c eta))
                        (Z.mul_sub gamma (Z.sq eta) (Z.mul eta c))
    let K := Z.mul km (Z.sq eta)
    let GC := Z.mul gamma (Z.sq c)
    let M1 := Z.mul gamma (Z.mul c eta)
    let GE := Z.mul gamma (Z.sq eta)
    let M2 := Z.mul gamma (Z.mul eta c)
    have s3 : Z.eq (Z.add K (Z.add (Z.sub GC M1) (Z.sub GE M2)))
                   (Z.add (Z.add K GE) (Z.sub GC (Z.add M1 M2))) := by
      have p1 : Z.eq (Z.add (Z.sub GC M1) (Z.sub GE M2))
                     (Z.add GE (Z.add (Z.sub GC M1) (Z.neg M2))) :=
        Z.eq_trans (Z.add4_swap GC (Z.neg M1) GE (Z.neg M2))
          (Z.eq_trans (Z.eq_add (Z.add_comm GC GE) (Z.eq_refl _))
            (Z.eq_trans (Z.add_assoc GE GC (Z.add (Z.neg M1) (Z.neg M2)))
              (Z.eq_add (Z.eq_refl GE) (Z.eq_symm (Z.add_assoc GC (Z.neg M1) (Z.neg M2))))))
      have p2 : Z.eq (Z.add (Z.sub GC M1) (Z.neg M2)) (Z.sub GC (Z.add M1 M2)) :=
        Z.eq_trans (Z.add_assoc GC (Z.neg M1) (Z.neg M2))
          (Z.eq_add (Z.eq_refl GC) (Z.eq_symm (Z.neg_add M1 M2)))
      exact Z.eq_trans (Z.eq_add (Z.eq_refl K) (Z.eq_trans p1 (Z.eq_add (Z.eq_refl GE) p2)))
        (Z.eq_symm (Z.add_assoc K GE _))
    exact Z.eq_trans (Z.eq_add (Z.eq_refl K) (Z.eq_trans s1 s2))
      (Z.eq_trans s3 (Z.eq_add (Z.eq_symm (Z.add_mul km gamma (Z.sq eta)))
                               (Z.eq_sub (Z.eq_refl GC) (Z.eq_symm (Z.mul_add gamma (Z.mul c eta) (Z.mul eta c))))))
  have hLHS : Z.eq (Z.mul d (Z.add (Z.mul km (Z.sq eta)) (Z.mul gamma (Z.sq (Z.sub c eta)))))
      (Z.add (Z.mul (Z.sq d) (Z.sq eta))
             (Z.sub (Z.mul d (Z.mul gamma (Z.sq c)))
                    (Z.mul d (Z.mul gamma (Z.add (Z.mul c eta) (Z.mul eta c)))))) :=
    Z.eq_trans (Z.eq_mul_left d hInnerL)
      (Z.eq_trans (Z.mul_add d (Z.mul d (Z.sq eta)) _)
        (Z.eq_add (Z.eq_symm (Z.mul_assoc d d (Z.sq eta)))
                  (Z.mul_sub d (Z.mul gamma (Z.sq c)) _)))
  have hRHS_sq : Z.eq (Z.sq (Z.sub (Z.mul d eta) (Z.mul gamma c)))
      (Z.add (Z.mul (Z.sq d) (Z.sq eta))
             (Z.sub (Z.mul (Z.sq gamma) (Z.sq c))
                    (Z.mul d (Z.mul gamma (Z.add (Z.mul c eta) (Z.mul eta c)))))) := by
    have r1 := sub_sq (Z.mul d eta) (Z.mul gamma c)
    have rA : Z.eq (Z.sq (Z.mul d eta)) (Z.mul (Z.sq d) (Z.sq eta)) := sq_prod d eta
    have rB : Z.eq (Z.sq (Z.mul gamma c)) (Z.mul (Z.sq gamma) (Z.sq c)) := sq_prod gamma c
    have rM1 : Z.eq (Z.mul (Z.mul d eta) (Z.mul gamma c))
                    (Z.mul d (Z.mul gamma (Z.mul eta c))) :=
      Z.eq_trans (Z.mul_assoc d eta (Z.mul gamma c))
        (Z.eq_mul_left d (Z.eq_trans (Z.eq_symm (Z.mul_assoc eta gamma c))
          (Z.eq_trans (Z.eq_mul_right c (Z.mul_comm eta gamma)) (Z.mul_assoc gamma eta c))))
    have rM2 : Z.eq (Z.mul (Z.mul gamma c) (Z.mul d eta))
                    (Z.mul d (Z.mul gamma (Z.mul c eta))) :=
      Z.eq_trans (Z.mul_comm (Z.mul gamma c) (Z.mul d eta))
        (Z.eq_trans (Z.mul_assoc d eta (Z.mul gamma c))
          (Z.eq_mul_left d (Z.eq_trans (Z.mul_comm eta (Z.mul gamma c))
            (Z.mul_assoc gamma c eta))))
    let DE := Z.mul (Z.sq d) (Z.sq eta)
    let GC2 := Z.mul (Z.sq gamma) (Z.sq c)
    let X1 := Z.mul d (Z.mul gamma (Z.mul eta c))
    let X2 := Z.mul d (Z.mul gamma (Z.mul c eta))
    have rRearr : Z.eq (Z.add (Z.sub DE X1) (Z.sub GC2 X2))
                       (Z.add DE (Z.sub GC2 (Z.add X2 X1))) := by
      have p1 : Z.eq (Z.add (Z.sub DE X1) (Z.sub GC2 X2))
                     (Z.add (Z.add DE GC2) (Z.add (Z.neg X1) (Z.neg X2))) :=
        Z.add4_swap DE (Z.neg X1) GC2 (Z.neg X2)
      have p2 : Z.eq (Z.add (Z.neg X1) (Z.neg X2)) (Z.neg (Z.add X2 X1)) :=
        Z.eq_trans (Z.add_comm (Z.neg X1) (Z.neg X2)) (Z.eq_symm (Z.neg_add X2 X1))
      exact Z.eq_trans p1 (Z.eq_trans (Z.eq_add (Z.eq_refl _) p2)
        (Z.add_assoc DE GC2 (Z.neg (Z.add X2 X1))))
    have rFact : Z.eq (Z.add X2 X1)
        (Z.mul d (Z.mul gamma (Z.add (Z.mul c eta) (Z.mul eta c)))) :=
      Z.eq_trans (Z.eq_symm (Z.mul_add d (Z.mul gamma (Z.mul c eta)) (Z.mul gamma (Z.mul eta c))))
        (Z.eq_mul_left d (Z.eq_symm (Z.mul_add gamma (Z.mul c eta) (Z.mul eta c))))
    exact Z.eq_trans r1
      (Z.eq_trans (Z.eq_add (Z.eq_sub rA rM1) (Z.eq_sub rB rM2))
        (Z.eq_trans rRearr (Z.eq_add (Z.eq_refl DE) (Z.eq_sub (Z.eq_refl GC2) rFact))))
  let DE := Z.mul (Z.sq d) (Z.sq eta)
  let KGC := Z.mul (Z.mul km gamma) (Z.sq c)
  let G2C := Z.mul (Z.sq gamma) (Z.sq c)
  let Cross := Z.mul d (Z.mul gamma (Z.add (Z.mul c eta) (Z.mul eta c)))
  have hDGC : Z.eq (Z.mul d (Z.mul gamma (Z.sq c))) (Z.add KGC G2C) :=
    Z.eq_trans (Z.eq_symm (Z.mul_assoc d gamma (Z.sq c)))
      (Z.eq_trans (Z.eq_mul_right (Z.sq c) (Z.add_mul km gamma gamma))
        (Z.add_mul (Z.mul km gamma) (Z.sq gamma) (Z.sq c)))
  have hFinish : Z.eq (Z.add KGC (Z.add DE (Z.sub G2C Cross)))
                      (Z.add DE (Z.sub (Z.add KGC G2C) Cross)) := by
    have p1 : Z.eq (Z.add KGC (Z.add DE (Z.sub G2C Cross)))
                   (Z.add DE (Z.add KGC (Z.sub G2C Cross))) :=
      Z.eq_trans (Z.eq_symm (Z.add_assoc KGC DE (Z.sub G2C Cross)))
        (Z.eq_trans (Z.eq_add (Z.add_comm KGC DE) (Z.eq_refl _))
          (Z.add_assoc DE KGC (Z.sub G2C Cross)))
    have p2 : Z.eq (Z.add KGC (Z.sub G2C Cross)) (Z.sub (Z.add KGC G2C) Cross) :=
      Z.eq_symm (Z.add_assoc KGC G2C (Z.neg Cross))
    exact Z.eq_trans p1 (Z.eq_add (Z.eq_refl DE) p2)
  exact Z.eq_trans hLHS
    (Z.eq_trans (Z.eq_add (Z.eq_refl DE) (Z.eq_sub hDGC (Z.eq_refl Cross)))
      (Z.eq_trans (Z.eq_symm hFinish) (Z.eq_add (Z.eq_refl KGC) (Z.eq_symm hRHS_sq))))

/-- Abstract Schur-Complement Kernel-Inertia Transfer Theorem:
    Whenever `k_1 > 0` and `gamma > 0`, the relaxed series functional `E(x, y)` vanishes
    IF AND ONLY IF `x == y` AND `x` lies in the incidence Gram kernel (`pairSumGram edges x == 0`)! -/
theorem abstract_schur_kernel_inertia_transfer {k1 gamma : Z}
    (hk1 : Z.lt Z.zero k1) (hgamma : Z.lt Z.zero gamma)
    (edges : List (Nat × Nat)) {x y : List Z} (hlen : x.length = y.length) :
    Z.eq (schurSeriesFunctional k1 gamma edges x y) Z.zero ↔
    (listEqZ x y ∧ allPairsAnticommute edges y) := by
  unfold schurSeriesFunctional
  have hTerm1Nonneg : Z.le Z.zero (Z.mul k1 (pairSumGram edges y)) :=
    Z.mul_nonneg (Z.le_of_lt hk1) (pair_sum_gram_nonneg edges y)
  have hTerm2Nonneg : Z.le Z.zero (Z.mul gamma (listDiffNormSq x y)) :=
    Z.mul_nonneg (Z.le_of_lt hgamma) (listDiffNormSq_nonneg x y)
  constructor
  · intro h0
    have hBoth := Z.sum_two_nonneg_eq_zero_imp hTerm1Nonneg hTerm2Nonneg h0
    have hGram0 : Z.eq (pairSumGram edges y) Z.zero := by
      cases Z.mul_eq_zero_imp hBoth.1 with
      | inl hk0 => exact False.elim (Z.lt_irrefl_eq hk1 (Z.eq_symm hk0))
      | inr hg0 => exact hg0
    have hDiff0 : Z.eq (listDiffNormSq x y) Z.zero := by
      cases Z.mul_eq_zero_imp hBoth.2 with
      | inl hgam0 => exact False.elim (Z.lt_irrefl_eq hgamma (Z.eq_symm hgam0))
      | inr hd0 => exact hd0
    exact ⟨(listDiffNormSq_eq_zero_iff x y hlen).mp hDiff0,
           (pair_sum_gram_eq_zero_iff edges y).mp hGram0⟩
  · intro ⟨hxy, hanti⟩
    have hGram0 := (pair_sum_gram_eq_zero_iff edges y).mpr hanti
    have hDiff0 := (listDiffNormSq_eq_zero_iff x y hlen).mpr hxy
    exact Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_mul_left k1 hGram0) (Z.mul_zero k1))
                               (Z.eq_trans (Z.eq_mul_left gamma hDiff0) (Z.mul_zero gamma)))
      (Z.add_zero Z.zero)

/-- Cross-Multiplied Harmonic Schur Resolvent Strict Monotonicity Law:
    `(k_1 gamma mu_2)(k_1 mu_1 + gamma) - (k_1 gamma mu_1)(k_1 mu_2 + gamma)
      == k_1 * gamma^2 * (mu_2 - mu_1)` (`> 0` whenever `k_1, gamma > 0` and `mu_1 < mu_2`). -/
theorem abstract_schur_resolvent_monotonicity (k1 gamma mu1 mu2 : Z) :
    Z.eq (Z.sub (Z.mul (Z.mul (Z.mul k1 gamma) mu2) (Z.add (Z.mul k1 mu1) gamma))
                (Z.mul (Z.mul (Z.mul k1 gamma) mu1) (Z.add (Z.mul k1 mu2) gamma)))
         (Z.mul (Z.mul k1 (Z.sq gamma)) (Z.sub mu2 mu1)) := by
  let kg := Z.mul k1 gamma
  have hL : Z.eq (Z.mul (Z.mul kg mu2) (Z.add (Z.mul k1 mu1) gamma))
      (Z.add (Z.mul (Z.mul kg k1) (Z.mul mu1 mu2)) (Z.mul (Z.mul k1 (Z.sq gamma)) mu2)) := by
    have s1 := Z.mul_add (Z.mul kg mu2) (Z.mul k1 mu1) gamma
    have p1 : Z.eq (Z.mul (Z.mul kg mu2) (Z.mul k1 mu1))
                   (Z.mul (Z.mul kg k1) (Z.mul mu1 mu2)) :=
      Z.eq_trans (Z.mul_assoc kg mu2 (Z.mul k1 mu1))
        (Z.eq_trans (Z.eq_mul_left kg (Z.eq_trans (Z.eq_symm (Z.mul_assoc mu2 k1 mu1))
          (Z.eq_trans (Z.eq_mul_right mu1 (Z.mul_comm mu2 k1))
            (Z.eq_trans (Z.mul_assoc k1 mu2 mu1) (Z.eq_mul_left k1 (Z.mul_comm mu2 mu1))))))
          (Z.eq_symm (Z.mul_assoc kg k1 (Z.mul mu1 mu2))))
    have p2 : Z.eq (Z.mul (Z.mul kg mu2) gamma) (Z.mul (Z.mul k1 (Z.sq gamma)) mu2) :=
      Z.eq_trans (Z.mul_assoc kg mu2 gamma)
        (Z.eq_trans (Z.eq_mul_left kg (Z.mul_comm mu2 gamma))
          (Z.eq_trans (Z.eq_symm (Z.mul_assoc kg gamma mu2))
            (Z.eq_mul_right mu2 (Z.mul_assoc k1 gamma gamma))))
    exact Z.eq_trans s1 (Z.eq_add p1 p2)
  have hR : Z.eq (Z.mul (Z.mul kg mu1) (Z.add (Z.mul k1 mu2) gamma))
      (Z.add (Z.mul (Z.mul kg k1) (Z.mul mu1 mu2)) (Z.mul (Z.mul k1 (Z.sq gamma)) mu1)) := by
    have s1 := Z.mul_add (Z.mul kg mu1) (Z.mul k1 mu2) gamma
    have p1 : Z.eq (Z.mul (Z.mul kg mu1) (Z.mul k1 mu2))
                   (Z.mul (Z.mul kg k1) (Z.mul mu1 mu2)) :=
      Z.eq_trans (Z.mul_assoc kg mu1 (Z.mul k1 mu2))
        (Z.eq_trans (Z.eq_mul_left kg (Z.eq_trans (Z.eq_symm (Z.mul_assoc mu1 k1 mu2))
          (Z.eq_trans (Z.eq_mul_right mu2 (Z.mul_comm mu1 k1)) (Z.mul_assoc k1 mu1 mu2))))
          (Z.eq_symm (Z.mul_assoc kg k1 (Z.mul mu1 mu2))))
    have p2 : Z.eq (Z.mul (Z.mul kg mu1) gamma) (Z.mul (Z.mul k1 (Z.sq gamma)) mu1) :=
      Z.eq_trans (Z.mul_assoc kg mu1 gamma)
        (Z.eq_trans (Z.eq_mul_left kg (Z.mul_comm mu1 gamma))
          (Z.eq_trans (Z.eq_symm (Z.mul_assoc kg gamma mu1))
            (Z.eq_mul_right mu1 (Z.mul_assoc k1 gamma gamma))))
    exact Z.eq_trans s1 (Z.eq_add p1 p2)
  let Common := Z.mul (Z.mul kg k1) (Z.mul mu1 mu2)
  let Factor := Z.mul k1 (Z.sq gamma)
  exact Z.eq_trans (Z.eq_sub hL hR)
    (Z.eq_trans (Z.add4_swap Common (Z.mul Factor mu2) (Z.neg Common) (Z.neg (Z.mul Factor mu1)))
      (Z.eq_trans (Z.eq_add (Z.add_neg_cancel Common) (Z.eq_symm (Z.mul_sub Factor mu2 mu1)))
        (Z.zero_add _)))

/-- Alternating-Walk Parity Law & Odd-Cycle Annihilation of the Pair-Sum Kernel:
    If `x_0 + x_1 == 0`, then `x_1 == -x_0`; across an odd closed cycle of length `2 m + 1`,
    alternating signs force `x_0 == -x_0 -> 2 * x_0 == 0 -> x_0 == 0`! -/
def walkAlternatingChain (x : List Z) : Nat → List Nat → Prop
  | _, [] => True
  | curr, nxt :: rest =>
    Z.eq (Z.add (listGetZ x curr) (listGetZ x nxt)) Z.zero ∧ walkAlternatingChain x nxt rest

def paritySign : Nat → Z → Z
  | 0, v => v
  | k + 1, v => Z.neg (paritySign k v)

theorem walk_alternating_parity_law (x : List Z) :
    ∀ (steps : List Nat) (start : Nat),
      walkAlternatingChain x start steps →
      Z.eq (listGetZ x (steps.foldl (fun _ nxt => nxt) start))
           (paritySign steps.length (listGetZ x start))
  | [], start, _ => Z.eq_refl (listGetZ x start)
  | nxt :: rest, start, ⟨hEdge, hRest⟩ => by
    unfold List.foldl List.length
    have hStep : Z.eq (listGetZ x nxt) (Z.neg (listGetZ x start)) :=
      Z.eq_trans (Z.eq_symm (Z.zero_add (listGetZ x nxt)))
        (Z.eq_trans (Z.eq_add (Z.eq_symm (Z.neg_add_cancel (listGetZ x start))) (Z.eq_refl _))
          (Z.eq_trans (Z.add_assoc (Z.neg (listGetZ x start)) (listGetZ x start) (listGetZ x nxt))
            (Z.eq_trans (Z.eq_add (Z.eq_refl _) hEdge) (Z.add_zero _))))
    have ih := walk_alternating_parity_law x rest nxt hRest
    have hParityNeg : ∀ (m : Nat) {a b : Z}, Z.eq a (Z.neg b) →
        Z.eq (paritySign m a) (Z.neg (paritySign m b)) := by
      intro m
      induction m with
      | zero => intro a b h; exact h
      | succ m ihm =>
        intro a b h
        unfold paritySign
        exact Z.eq_neg (ihm h)
    exact Z.eq_trans ih (hParityNeg rest.length hStep)

theorem paritySign_odd (m : Nat) (v : Z) : Z.eq (paritySign (2 * m + 1) v) (Z.neg v) := by
  induction m with
  | zero => exact Z.eq_refl (Z.neg v)
  | succ m ihm =>
    have hLen : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by
      rw [Nat.mul_succ 2 m, Nat.add_assoc (2 * m) 2 1, Nat.add_comm 2 1, ← Nat.add_assoc (2 * m) 1 2]
    rw [hLen]
    change Z.eq (Z.neg (Z.neg (paritySign (2 * m + 1) v))) (Z.neg v)
    exact Z.eq_trans (Z.neg_neg _) ihm

/-- Odd-Cycle Rigidity Theorem: any closed walk of odd length `2 m + 1` in the pair-sum kernel
    forces the base coordinate `x_{start} == 0`! -/
theorem odd_cycle_annihilates_pair_sum_kernel (x : List Z) (m : Nat) (steps : List Nat) (start : Nat)
    (hChain : walkAlternatingChain x start steps)
    (hOdd : steps.length = 2 * m + 1)
    (hClosed : steps.foldl (fun _ nxt => nxt) start = start) :
    Z.eq (listGetZ x start) Z.zero := by
  have hWalk := walk_alternating_parity_law x steps start hChain
  rw [hClosed, hOdd] at hWalk
  have hEqNeg : Z.eq (listGetZ x start) (Z.neg (listGetZ x start)) :=
    Z.eq_trans hWalk (paritySign_odd m (listGetZ x start))
  have hTwoZero : Z.eq (Z.mul Z.two (listGetZ x start)) Z.zero := by
    have t1 : Z.eq (Z.mul Z.two (listGetZ x start))
                   (Z.add (listGetZ x start) (listGetZ x start)) :=
      Z.eq_trans (Z.add_mul Z.one Z.one (listGetZ x start))
        (Z.eq_add (Z.one_mul _) (Z.one_mul _))
    exact Z.eq_trans t1
      (Z.eq_trans (Z.eq_add (Z.eq_refl _) hEqNeg) (Z.add_neg_cancel _))
  cases Z.mul_eq_zero_imp hTwoZero with
  | inl h20 => exact False.elim (Z.lt_irrefl_eq (Z.lt_of_ltBool rfl) (Z.eq_symm h20))
  | inr hx0 => exact hx0

/-- Canonical Pair-Sum Incidence Gram Boundary Certificates:
    - Bipartite `C_4 = [(0,1),(1,2),(2,3),(3,0)]` admits nonzero trace-free parity mode `[1,-1,1,-1]`
      with `sum = 0` and `pairSumGram = 0` (strict positivity collapses on `1^perp`!),
    - Non-bipartite `C_3` and `C_5` satisfy strictly positive pair-sum energy (`> 0`) on `[1,-1,0]`,
      `[1,-1,1,-1,0]`, and unbalanced star `K_{1,3} = [(0,1),(0,2),(0,3)]` kernel vector `[1,-1,-1,-1]`
      has nonzero trace `-2 != 0`! -/
def edgesC4 : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 0)]
def edgesC5 : List (Nat × Nat) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
def edgesK13 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3)]

theorem pair_sum_gram_bipartite_vs_odd_cycle_certificates :
    let modeC4 := [Z.one, Z.negOfNat 1, Z.one, Z.negOfNat 1]
    let modeK13 := [Z.one, Z.negOfNat 1, Z.negOfNat 1, Z.negOfNat 1]
    let testC5 := [Z.one, Z.negOfNat 1, Z.one, Z.negOfNat 1, Z.zero]
    Z.eq (sumListZ modeC4) Z.zero ∧
    Z.eq (pairSumGram edgesC4 modeC4) Z.zero ∧
    Z.eq (pairSumGram edgesK13 modeK13) Z.zero ∧
    Z.eq (sumListZ modeK13) (Z.negOfNat 2) ∧
    Z.eq (sumListZ testC5) Z.zero ∧
    Z.lt Z.zero (pairSumGram edgesC5 testC5) := by
  exact ⟨Z.eq_of_eqBool rfl, Z.eq_of_eqBool rfl, Z.eq_of_eqBool rfl,
         Z.eq_of_eqBool rfl, Z.eq_of_eqBool rfl, Z.lt_of_ltBool rfl⟩

/-! ## Section 6: Orthogonal Krawtchouk Moment Cone (`K^T D K = q^n D`) & Step-3 Boundary Wall -/

def polyAddZ : List Z → List Z → List Z
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Z.add x y :: polyAddZ xs ys

def polyScaleZ (c : Z) : List Z → List Z
  | [] => []
  | x :: xs => Z.mul c x :: polyScaleZ c xs

def normZ (z : Z) : Z := ⟨z.p - z.n, z.n - z.p⟩

def polyMulLinearZ (a : Z) (p : List Z) : List Z :=
  (polyAddZ p (Z.zero :: polyScaleZ a p)).map normZ

/-- Generating-function polynomial `[K_0^{(w+m, q)}(w), ..., K_{w+m}^{(w+m, q)}(w)]`
    defined by `(1 - T)^w * (1 + (q - 1) * T)^m` in pure `Init`! -/
def krawBaseM (q : Z) : Nat → List Z
  | 0 => [Z.one]
  | m + 1 => polyMulLinearZ (Z.sub q Z.one) (krawBaseM q m)

def krawPoly (q : Z) : Nat → Nat → List Z
  | 0, m => krawBaseM q m
  | w + 1, m => polyMulLinearZ (Z.negOfNat 1) (krawPoly q w m)

def krawAt (n : Nat) (q : Z) (r w : Nat) : Z :=
  listGetZ (krawPoly q w (n - w)) r

/-- Kernel-Verified Weighted Orthogonality `K^T D K = q^n D` on `(n, q) = (2, 3)` and `(2, 7)`:
    With `D = diag(1, 2(q - 1), (q - 1)^2)`, `(K^T D K)_{i, j} == q^2 * D_i * delta_{i, j}`! -/
def krawKtDKEntry2 (q : Z) (i j : Nat) : Z :=
  let qm1 := Z.sub q Z.one
  let d0 := Z.one
  let d1 := Z.mul Z.two qm1
  let d2 := Z.sq qm1
  Z.add (Z.add (Z.mul d0 (Z.mul (krawAt 2 q i 0) (krawAt 2 q j 0)))
               (Z.mul d1 (Z.mul (krawAt 2 q i 1) (krawAt 2 q j 1))))
        (Z.mul d2 (Z.mul (krawAt 2 q i 2) (krawAt 2 q j 2)))

theorem krawtchouk_weighted_orthogonality_q3_q7_certificates :
    Z.eq (krawKtDKEntry2 (Z.ofNat 3) 0 0) (Z.ofNat 9) ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 3) 1 1) (Z.ofNat 36) ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 3) 2 2) (Z.ofNat 36) ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 3) 0 1) Z.zero ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 3) 0 2) Z.zero ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 3) 1 2) Z.zero ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 7) 0 0) (Z.ofNat 49) ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 7) 1 1) (Z.ofNat 588) ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 7) 2 2) (Z.ofNat 1764) ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 7) 0 1) Z.zero ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 7) 0 2) Z.zero ∧
    Z.eq (krawKtDKEntry2 (Z.ofNat 7) 1 2) Z.zero := by
  exact ⟨Z.eq_of_eqBool (by rfl), Z.eq_of_eqBool (by rfl), Z.eq_of_eqBool (by rfl),
         Z.eq_of_eqBool (by rfl), Z.eq_of_eqBool (by rfl), Z.eq_of_eqBool (by rfl),
         Z.eq_of_eqBool (by rfl), Z.eq_of_eqBool (by rfl), Z.eq_of_eqBool (by rfl),
         Z.eq_of_eqBool (by rfl), Z.eq_of_eqBool (by rfl), Z.eq_of_eqBool (by rfl)⟩

/-- Abstract Inverse-Shortening Primal Lift Sum Conservation & Top-Coordinate Cone Criterion:
    Given lifted low-weight total `S_low` (`u_0 .. u_n >= 0`) and base total `S_base`, defining
    the boundary slack coordinate `u_{n+1} := q * S_base - S_low` guarantees total mass
    `S_low + u_{n+1} == q * S_base`, and preserves nonnegative orthant membership iff `u_{n+1} >= 0`! -/
theorem abstract_inverse_shortening_lift_sum_and_cone_iff
    (q sBase sLow : Z) (lowVec : List Z) (hLowNonneg : allNonnegListZ lowVec) :
    let uTop := Z.sub (Z.mul q sBase) sLow
    Z.eq (Z.add sLow uTop) (Z.mul q sBase) ∧
    (allNonnegListZ (uTop :: lowVec) ↔ Z.le Z.zero uTop) := by
  intro uTop
  have hSum : Z.eq (Z.add sLow uTop) (Z.mul q sBase) :=
    Z.eq_trans (Z.add_comm sLow uTop) (Z.sub_add_cancel (Z.mul q sBase) sLow)
  exact ⟨hSum, ⟨fun h => h.1, fun hTop => ⟨hTop, hLowNonneg⟩⟩⟩

/-- Sparse primal rays for `(n_0, q, d_min) = (53, 7, 39)` and its exact inverse-shortening lifts
    to `n = 54`, `n = 55`, and the broken boundary ray at `n = 56` (`277 * u^{(56)}`). -/
def primal53Pairs : List (Nat × Nat) :=
  [(0, 5817), (39, 17188435565), (43, 60266090703), (44, 117869910210),
   (47, 91948396995), (48, 81106235119), (51, 12519494481), (52, 371721966)]

def primal54Pairs : List (Nat × Nat) :=
  [(0, 21329), (39, 226887349458), (43, 1084789632654), (44, 2333824222158),
   (47, 2600826086430), (48, 2676505758927), (51, 826286635746), (52, 36800474634), (54, 17283968)]

def primal55Pairs : List (Nat × Nat) :=
  [(0, 15512), (39, 567218373645), (43, 3615965442180), (44, 8486633535120),
   (47, 13004130432150), (48, 15294318622440), (51, 8262866357460), (52, 490672995120),
   (54, 691358720), (55, 96820872837)]

/-- `277`-cleared inverse-shortening lift of `primal55Pairs` to `n = 56`:
    each low coordinate satisfies `(56 - w) * 15512 * val56_277 == 56 * 277 * val55`,
    and the top coordinate `w = 56` is `-20422967058 < 0`! -/
def lifted56Low277 : List (Nat × Nat) :=
  [(0, 277), (39, 33365786685), (43, 278151187860), (44, 707219461260),
   (47, 1444903381350), (48, 1911789827805), (51, 1652573271492), (52, 122668248780),
   (54, 345679360), (55, 96820872837)]

def sumSecondNat : List (Nat × Nat) → Nat
  | [] => 0
  | wv :: rest => wv.2 + sumSecondNat rest

def checkInverseShorteningPairs (nNext scalePrev scaleCurr : Nat) :
    List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | p :: ps, c :: cs =>
    Nat.beq p.1 c.1 &&
    Nat.beq ((nNext - c.1) * scalePrev * c.2) (nNext * scaleCurr * p.2) &&
    checkInverseShorteningPairs nNext scalePrev scaleCurr ps cs

def lifted56FullVecZ : List Z :=
  (lifted56Low277.map (fun wv => Z.ofNat wv.2)) ++ [Z.negOfNat 20422967058]

def dualCoord56FunctionalZ : List Z :=
  [Z.zero, Z.zero, Z.zero, Z.zero, Z.zero, Z.zero, Z.zero, Z.zero, Z.zero, Z.zero, Z.one]

/-- Constructive Orthogonal-Cone Boundary Certificate (`53 -> 54 -> 55` Escape vs `55 -> 56` Breakdown):
    1. `primal53 -> primal54 -> primal55` scale total mass by `7x` and `49x` with strictly positive
       top weights `17283968 > 0` (`n = 54`) and `96820872837 > 0` (`n = 55`);
    2. Every low coordinate of `lifted56Low277` satisfies the exact `n = 55 -> 56` inverse-shortening
       equation `(56 - w) * 15512 * u56_277(w) = 56 * 277 * u55(w)`;
    3. The `277`-cleared top coordinate equals `7 * 889630678664 - sum(lifted56Low277) = -20422967058 < 0`;
    4. Pairing with the nonnegative dual coordinate functional `y = e_{56} >= 0` yields `-20422967058 < 0`,
       proving `¬ allNonnegListZ lifted56FullVecZ` via `abstract_signed_cone_dual_obstruction`! -/
theorem krawtchouk_53_to_56_signed_cone_obstruction_certificate :
    (sumSecondNat primal53Pairs * 277 = 18155728136 * 5817) ∧
    (sumSecondNat primal54Pairs * 277 = 7 * 18155728136 * 21329) ∧
    (sumSecondNat primal55Pairs * 277 = 49 * 18155728136 * 15512) ∧
    (checkInverseShorteningPairs 56 15512 277 primal55Pairs lifted56Low277 = true) ∧
    Z.eq (Z.sub (Z.ofNat (7 * 889630678664)) (Z.ofNat (sumSecondNat lifted56Low277)))
         (Z.negOfNat 20422967058) ∧
    Z.lt (dotListZ dualCoord56FunctionalZ lifted56FullVecZ) Z.zero ∧
    ¬ allNonnegListZ lifted56FullVecZ := by
  have hPairNeg : Z.lt (dotListZ dualCoord56FunctionalZ lifted56FullVecZ) Z.zero :=
    Z.lt_of_ltBool rfl
  have hDualNonneg : allNonnegListZ dualCoord56FunctionalZ := by
    refine ⟨Z.le_refl _, Z.le_refl _, Z.le_refl _, Z.le_refl _, Z.le_refl _,
            Z.le_refl _, Z.le_refl _, Z.le_refl _, Z.le_refl _, Z.le_refl _,
            Z.le_of_leBool rfl, trivial⟩
  exact ⟨rfl, rfl, rfl, rfl, Z.eq_of_eqBool rfl, hPairNeg,
         abstract_signed_cone_dual_obstruction hDualNonneg hPairNeg⟩

/-! ## Section 7: Barycentric Two-Channel Curvature Cone & Dimension Sign-Flip Threshold `d = s + 2` -/

/-- Raw cleared two-channel trace `4(s + 1 - d) q - ((s + 2) p - 4 q) + 2 d p` for rational chord-squared
    `rho = p / q in (0, 4]` (`0 < p <= 4 q`). -/
def rawTwoChannelTrace (s d q p : Z) : Z :=
  Z.add (Z.sub (Z.mul (Z.mul Z.four (Z.sub (Z.add s Z.one) d)) q)
               (Z.sub (Z.mul (Z.add s Z.two) p) (Z.mul Z.four q)))
        (Z.mul (Z.mul Z.two d) p)

/-- Barycentric two-channel decomposition `(s + 2 - d)(4 q - p) + d p` separating the far-boundary
    channel `4 q - p >= 0` from the positive regularizing channel `d p > 0`. -/
def barycentricTwoChannelTrace (s d q p : Z) : Z :=
  Z.add (Z.mul (Z.sub (Z.add s Z.two) d) (Z.sub (Z.mul Z.four q) p))
        (Z.mul d p)

/-- Exact Algebraic Barycentric Decomposition Identity:
    `4(s + 1 - d) q - ((s + 2) p - 4 q) + 2 d p == (s + 2 - d)(4 q - p) + d p` for ALL `s, d, q, p`! -/
theorem barycentric_two_channel_trace_identity (s d q p : Z) :
    Z.eq (rawTwoChannelTrace s d q p) (barycentricTwoChannelTrace s d q p) := by
  unfold rawTwoChannelTrace barycentricTwoChannelTrace
  let fq := Z.mul Z.four q
  -- Expand LHS: `((s + 1 - d) * fq + fq - (s + 2) * p) + 2 d p`
  have h4q : Z.eq (Z.mul (Z.mul Z.four (Z.sub (Z.add s Z.one) d)) q)
                  (Z.mul (Z.sub (Z.add s Z.one) d) fq) :=
    Z.eq_trans (Z.mul_assoc Z.four (Z.sub (Z.add s Z.one) d) q)
      (Z.eq_trans (Z.eq_mul_left Z.four (Z.mul_comm _ q))
        (Z.eq_trans (Z.eq_symm (Z.mul_assoc Z.four q _)) (Z.mul_comm fq _)))
  have hSubNeg : ∀ (A B C : Z), Z.eq (Z.sub A (Z.sub B C)) (Z.sub (Z.add A C) B) := by
    intro A B C
    have p1 : Z.eq (Z.neg (Z.sub B C)) (Z.add C (Z.neg B)) := Z.neg_sub B C
    exact Z.eq_trans (Z.eq_add (Z.eq_refl A) p1) (Z.eq_symm (Z.add_assoc A C (Z.neg B)))
  have hCoeffQ : Z.eq (Z.add (Z.mul (Z.sub (Z.add s Z.one) d) fq) fq)
                      (Z.mul (Z.sub (Z.add s Z.two) d) fq) := by
    have t1 : Z.eq (Z.add (Z.mul (Z.sub (Z.add s Z.one) d) fq) (Z.mul Z.one fq))
                   (Z.mul (Z.add (Z.sub (Z.add s Z.one) d) Z.one) fq) :=
      Z.eq_symm (Z.add_mul (Z.sub (Z.add s Z.one) d) Z.one fq)
    have t2 : Z.eq (Z.add (Z.sub (Z.add s Z.one) d) Z.one) (Z.sub (Z.add s Z.two) d) := by
      have s1 : Z.eq (Z.add (Z.add (Z.add s Z.one) (Z.neg d)) Z.one)
                     (Z.add (Z.add (Z.add s Z.one) Z.one) (Z.neg d)) :=
        Z.eq_trans (Z.add_assoc (Z.add s Z.one) (Z.neg d) Z.one)
          (Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.add_comm (Z.neg d) Z.one))
            (Z.eq_symm (Z.add_assoc (Z.add s Z.one) Z.one (Z.neg d))))
      have s2 : Z.eq (Z.add (Z.add s Z.one) Z.one) (Z.add s Z.two) :=
        Z.add_assoc s Z.one Z.one
      exact Z.eq_trans s1 (Z.eq_add s2 (Z.eq_refl _))
    exact Z.eq_trans (Z.eq_add (Z.eq_refl _) (Z.eq_symm (Z.one_mul fq)))
      (Z.eq_trans t1 (Z.eq_mul_right fq t2))
  let alpha := Z.sub (Z.add s Z.two) d
  have hCoeffP : Z.eq (Z.add (Z.neg (Z.mul (Z.add s Z.two) p)) (Z.mul (Z.mul Z.two d) p))
                      (Z.add (Z.neg (Z.mul alpha p)) (Z.mul d p)) := by
    have twoD : Z.eq (Z.mul (Z.mul Z.two d) p) (Z.add (Z.mul d p) (Z.mul d p)) :=
      Z.eq_trans (Z.eq_mul_right p (Z.eq_trans (Z.add_mul Z.one Z.one d)
        (Z.eq_add (Z.one_mul d) (Z.one_mul d))))
        (Z.add_mul d d p)
    have negAlpha : Z.eq (Z.neg (Z.mul alpha p))
        (Z.add (Z.neg (Z.mul (Z.add s Z.two) p)) (Z.mul d p)) :=
      Z.eq_trans (Z.eq_neg (Z.sub_mul (Z.add s Z.two) d p))
        (Z.eq_trans (Z.neg_sub (Z.mul (Z.add s Z.two) p) (Z.mul d p))
          (Z.add_comm (Z.mul d p) _))
    exact Z.eq_trans (Z.eq_add (Z.eq_refl _) twoD)
      (Z.eq_trans (Z.eq_symm (Z.add_assoc _ (Z.mul d p) (Z.mul d p)))
        (Z.eq_add (Z.eq_symm negAlpha) (Z.eq_refl _)))
  have hRHS : Z.eq (Z.add (Z.mul alpha (Z.sub fq p)) (Z.mul d p))
                   (Z.add (Z.mul alpha fq) (Z.add (Z.neg (Z.mul alpha p)) (Z.mul d p))) :=
    Z.eq_trans (Z.eq_add (Z.mul_sub alpha fq p) (Z.eq_refl _))
      (Z.add_assoc (Z.mul alpha fq) (Z.neg (Z.mul alpha p)) (Z.mul d p))
  exact Z.eq_trans (Z.eq_add (Z.eq_trans (Z.eq_sub h4q (Z.eq_refl _))
                                         (Z.eq_trans (hSubNeg _ _ fq) (Z.eq_sub hCoeffQ (Z.eq_refl _))))
                             (Z.eq_refl _))
    (Z.eq_trans (Z.add_assoc (Z.mul alpha fq) (Z.neg (Z.mul (Z.add s Z.two) p)) (Z.mul (Z.mul Z.two d) p))
      (Z.eq_trans (Z.eq_add (Z.eq_refl _) hCoeffP) (Z.eq_symm hRHS)))

/-- Universal Strict Positivity Below Dimension Threshold (`d <= s + 2`):
    Whenever `d <= s + 2`, `d > 0`, and `0 < p <= 4 q`, the barycentric two-channel trace is
    strictly positive (`> 0`) across the entire interval `(0, 4]`! -/
theorem barycentric_cone_strict_pos_below_threshold {s d q p : Z}
    (hThresh : Z.le d (Z.add s Z.two)) (hdPos : Z.lt Z.zero d)
    (hpPos : Z.lt Z.zero p) (hpUpper : Z.le p (Z.mul Z.four q)) :
    Z.lt Z.zero (barycentricTwoChannelTrace s d q p) := by
  unfold barycentricTwoChannelTrace
  have hAlphaNonneg : Z.le Z.zero (Z.sub (Z.add s Z.two) d) := Z.sub_nonneg_of_le hThresh
  have hChordNonneg : Z.le Z.zero (Z.sub (Z.mul Z.four q) p) := Z.sub_nonneg_of_le hpUpper
  have hCh1 : Z.le Z.zero (Z.mul (Z.sub (Z.add s Z.two) d) (Z.sub (Z.mul Z.four q) p)) :=
    Z.mul_nonneg hAlphaNonneg hChordNonneg
  have hCh2 : Z.lt Z.zero (Z.mul d p) := Z.mul_pos hdPos hpPos
  exact Z.lt_of_eq_left (Z.eq_symm (Z.add_zero Z.zero)) (Z.lt_add_of_le_of_lt hCh1 hCh2)

/-- Universal Near-Origin Cone Reversal Above Dimension Threshold (`d >= s + 3`):
    Let `delta = d - (s + 2) > 0` and `q_* = 2 d - (s + 2) = d + delta > 0`, `p_* = 4 delta > 0`
    (`rho_* = p_* / q_* in (0, 4)` since `4 q_* - p_* = 4 d > 0`). Then:
    1. At the sharp critical threshold `(q_*, p_*)`, `barycentricTwoChannelTrace s d q_* p_* == 0`;
    2. For ANY rational `rho = p / q` strictly inside the near-origin zone `0 < p / q < p_* / q_*`
       (`p * q_* < p_* * q` with `q > 0`), `barycentricTwoChannelTrace s d q p < 0`! -/
theorem barycentric_cone_critical_zero_and_reversal_above_threshold {s d : Z}
    (hdPos : Z.lt Z.zero d) (hAbove : Z.lt (Z.add s Z.two) d) :
    let delta := Z.sub d (Z.add s Z.two)
    let qStar := Z.add d delta
    let pStar := Z.mul Z.four delta
    Z.lt Z.zero pStar ∧
    Z.lt pStar (Z.mul Z.four qStar) ∧
    Z.eq (barycentricTwoChannelTrace s d qStar pStar) Z.zero ∧
    (∀ (q p : Z), Z.lt (Z.mul p qStar) (Z.mul pStar q) →
      Z.lt (barycentricTwoChannelTrace s d q p) Z.zero) := by
  intro delta qStar pStar
  have hDeltaPos : Z.lt Z.zero delta := Z.sub_pos_of_lt hAbove
  have hFourPos : Z.lt Z.zero Z.four := Z.lt_of_ltBool rfl
  have hpStarPos : Z.lt Z.zero pStar := Z.mul_pos hFourPos hDeltaPos
  have h4qMinusP : Z.eq (Z.sub (Z.mul Z.four qStar) pStar) (Z.mul Z.four d) :=
    Z.eq_trans (Z.eq_sub (Z.mul_add Z.four d delta) (Z.eq_refl pStar))
      (Z.add_sub_cancel (Z.mul Z.four d) pStar)
  have hpStarUpper : Z.lt pStar (Z.mul Z.four qStar) := by
    have h4dPos : Z.lt Z.zero (Z.mul Z.four d) := Z.mul_pos hFourPos hdPos
    have hSubPos : Z.lt Z.zero (Z.sub (Z.mul Z.four qStar) pStar) :=
      Z.lt_of_eq_right h4dPos (Z.eq_symm h4qMinusP)
    change 0 + ((Z.mul Z.four qStar).n + pStar.p) < ((Z.mul Z.four qStar).p + pStar.n) + 0 at hSubPos
    rw [Nat.zero_add, Nat.add_zero, Nat.add_comm (Z.mul Z.four qStar).n pStar.p] at hSubPos
    exact hSubPos
  -- Linear rewrite of `barycentricTwoChannelTrace s d q p == qStar * p - pStar * q`:
  have hLinearForm : ∀ (q p : Z),
      Z.eq (barycentricTwoChannelTrace s d q p)
           (Z.sub (Z.mul p qStar) (Z.mul pStar q)) := by
    intro q p
    unfold barycentricTwoChannelTrace
    have hNegDelta : Z.eq (Z.sub (Z.add s Z.two) d) (Z.neg delta) :=
      Z.eq_symm (Z.neg_sub d (Z.add s Z.two))
    have t1_clean : Z.eq (Z.mul (Z.sub (Z.add s Z.two) d) (Z.sub (Z.mul Z.four q) p))
                         (Z.sub (Z.mul p delta) (Z.mul pStar q)) :=
      Z.eq_trans (Z.eq_mul_right _ hNegDelta)
        (Z.eq_trans (Z.mul_neg_left delta (Z.sub (Z.mul Z.four q) p))
          (Z.eq_trans (Z.eq_neg (Z.mul_sub delta (Z.mul Z.four q) p))
            (Z.eq_trans (Z.neg_sub (Z.mul delta (Z.mul Z.four q)) (Z.mul delta p))
              (Z.eq_sub (Z.mul_comm delta p)
                (Z.eq_trans (Z.eq_symm (Z.mul_assoc delta Z.four q))
                  (Z.eq_mul_right q (Z.mul_comm delta Z.four)))))))
    let PD := Z.mul p delta
    let PSQ := Z.mul pStar q
    let DP := Z.mul d p
    have t2 : Z.eq (Z.add (Z.sub PD PSQ) DP) (Z.sub (Z.mul p qStar) PSQ) := by
      have p1 : Z.eq (Z.add (Z.sub PD PSQ) DP) (Z.sub (Z.add DP PD) PSQ) :=
        Z.eq_trans (Z.add_comm (Z.sub PD PSQ) DP)
          (Z.eq_symm (Z.add_assoc DP PD (Z.neg PSQ)))
      have p2 : Z.eq (Z.add DP PD) (Z.mul p qStar) :=
        Z.eq_trans (Z.eq_add (Z.mul_comm d p) (Z.eq_refl PD))
          (Z.eq_symm (Z.mul_add p d delta))
      exact Z.eq_trans p1 (Z.eq_sub p2 (Z.eq_refl PSQ))
    exact Z.eq_trans (Z.eq_add t1_clean (Z.eq_refl DP)) t2
  have hZeroAtStar : Z.eq (barycentricTwoChannelTrace s d qStar pStar) Z.zero :=
    Z.eq_trans (hLinearForm qStar pStar) (Z.sub_self (Z.mul pStar qStar))
  refine ⟨hpStarPos, hpStarUpper, hZeroAtStar, ?_⟩
  intro q p hLt
  have hSubNeg : Z.lt (Z.sub (Z.mul p qStar) (Z.mul pStar q)) Z.zero := by
    change ((Z.mul p qStar).p + (Z.mul pStar q).n) + 0 < 0 + ((Z.mul p qStar).n + (Z.mul pStar q).p)
    rw [Nat.add_zero, Nat.zero_add, Nat.add_comm (Z.mul p qStar).n (Z.mul pStar q).p]
    exact hLt
  exact Z.lt_of_eq_left (hLinearForm q p) hSubNeg

/-- Exact `S^4(Q)` Rational Unit-Sphere Extrinsic-Curvature Reversal Certificate (`(d, s) = (4, 1)`):
    Relative to north pole `a = (1, 0, 0, 0, 0) in S^4(Q)`:
    1. `x_1 = (4/5, 3/5, 0, 0, 0) in S^4(Q)` (`4^2 + 3^2 = 5^2`), chord-squared `rho = 2/5 < 4/5`,
       evaluates cleared trace to `-10 / 5 = -2 < 0` (cone reversal certified by dual `y = [1]`!);
    2. `x_2 = (3/5, 4/5, 0, 0, 0) in S^4(Q)` (`3^2 + 4^2 = 5^2`), chord-squared `rho = 4/5 = rho_*`,
       evaluates cleared trace to `0` (exact critical boundary!);
    3. `x_3 = (0, 1, 0, 0, 0) in S^4(Q)`, chord-squared `rho = 2 > 4/5`,
       evaluates cleared trace to `+6 > 0` (far-zone positivity!). -/
theorem s4q_unit_sphere_curvature_reversal_certificate :
    (4 * 4 + 3 * 3 = 5 * 5) ∧
    Z.eq (barycentricTwoChannelTrace Z.one Z.four (Z.ofNat 5) (Z.ofNat 2)) (Z.negOfNat 10) ∧
    Q.eq ⟨barycentricTwoChannelTrace Z.one Z.four (Z.ofNat 5) (Z.ofNat 2), 4⟩ ⟨Z.negOfNat 2, 0⟩ ∧
    Z.eq (barycentricTwoChannelTrace Z.one Z.four (Z.ofNat 5) (Z.ofNat 4)) Z.zero ∧
    Z.eq (barycentricTwoChannelTrace Z.one Z.four Z.one Z.two) (Z.ofNat 6) ∧
    ¬ allNonnegListZ [barycentricTwoChannelTrace Z.one Z.four (Z.ofNat 5) (Z.ofNat 2)] := by
  have hNeg : Z.lt (dotListZ [Z.one] [barycentricTwoChannelTrace Z.one Z.four (Z.ofNat 5) (Z.ofNat 2)]) Z.zero :=
    Z.lt_of_ltBool rfl
  have hY : allNonnegListZ [Z.one] := ⟨Z.le_of_leBool rfl, trivial⟩
  exact ⟨rfl, Z.eq_of_eqBool rfl, Q.eq_of_eqBool rfl, Z.eq_of_eqBool rfl, Z.eq_of_eqBool rfl,
         abstract_signed_cone_dual_obstruction hY hNeg⟩

/-! ## Section 8: Master Unified Positive-Kernel & Signed-Cone Dual Obstruction Theorem -/

/-- Master Unified Positive-Kernel & Schur-Complement Cone Obstruction Theorem:
    Braids all three sharp boundary walls into one kernel-verified theorem:
    (I) Schur-complement inertia transfer & bipartite parity collapse (`C_4` zero mode vs odd-cycle annihilation),
    (II) Orthogonal Krawtchouk `49x` two-step cone lift vs step-3 top-coordinate dual obstruction
         `277 * u_56^(56) = -20422967058 < 0`, and
    (III) Barycentric two-channel curvature positivity (`d <= s + 2`) vs near-origin cone reversal
         (`d >= s + 3`, `S^4(Q)` sharp boundary at `rho_* = 4/5`). -/
theorem master_positive_kernel_obstruction_cone_theorem :
    (∀ (y z : List Z), allNonnegListZ y → Z.lt (dotListZ y z) Z.zero → ¬ allNonnegListZ z) ∧
    Z.eq (pairSumGram edgesC4 [Z.one, Z.negOfNat 1, Z.one, Z.negOfNat 1]) Z.zero ∧
    (∀ (x : List Z) (m : Nat) (steps : List Nat) (start : Nat),
      walkAlternatingChain x start steps →
      steps.length = 2 * m + 1 →
      steps.foldl (fun _ nxt => nxt) start = start →
      Z.eq (listGetZ x start) Z.zero) ∧
    ¬ allNonnegListZ lifted56FullVecZ ∧
    (∀ {s d q p : Z}, Z.le d (Z.add s Z.two) → Z.lt Z.zero d → Z.lt Z.zero p →
      Z.le p (Z.mul Z.four q) → Z.lt Z.zero (barycentricTwoChannelTrace s d q p)) ∧
    ¬ allNonnegListZ [barycentricTwoChannelTrace Z.one Z.four (Z.ofNat 5) (Z.ofNat 2)] := by
  exact ⟨fun _ _ hy hlt => abstract_signed_cone_dual_obstruction hy hlt,
         Z.eq_of_eqBool rfl,
         odd_cycle_annihilates_pair_sum_kernel,
         krawtchouk_53_to_56_signed_cone_obstruction_certificate.2.2.2.2.2.2,
         fun hT hd hp hU => barycentric_cone_strict_pos_below_threshold hT hd hp hU,
         s4q_unit_sphere_curvature_reversal_certificate.2.2.2.2.2⟩

end PositiveKernelObstructionCone
