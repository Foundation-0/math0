/-!
# Arithmetic without the axiom of choice

`omega`, `ac_rfl` and the core `Rat` lemmas depend on `Classical.choice` in Lean 4.37.1.
This file supplies a small replacement tactic and every factorial inequality used later.
-/

namespace LubellRigidity

theorem lin_add {a b c d : Nat} (h : a ≤ b) (g : c ≤ d) : a + c ≤ b + d := Nat.add_le_add h g

theorem lin_slack {a b w : Nat} (hw : w = 0) (h : a ≤ b) : a ≤ b + w := by rw [hw]; exact h

/-- `lin_false h` closes the goal when the linear inequality `h` is contradictory. The slack
variable keeps the normaliser from closing the goal itself, which would use choice. -/
syntax "lin_false" term : tactic

macro_rules
  | `(tactic| lin_false $h) => `(tactic|
      (obtain ⟨w, hw⟩ : ∃ w : Nat, w = 0 := ⟨0, rfl⟩
       have hsum := LubellRigidity.lin_slack hw $h
       simp +arith only at hsum
       rw [hw] at hsum
       exact absurd hsum (by simp)))

/-- `lin [h₁, h₂, ...]` proves a linear goal over `Nat` by adding the listed inequalities to the
negated goal and normalising. Repeat a hypothesis to give it a coefficient. -/
syntax "lin" "[" term,* "]" : tactic

macro_rules
  | `(tactic| lin [$hs,*]) => do
    let mut t ← `(Nat.le_refl 0)
    for h in hs.getElems do
      t ← `(LubellRigidity.lin_add $h $t)
    `(tactic|
      first
      | (refine Nat.le_antisymm (Nat.le_of_not_lt fun hneg => ?_)
          (Nat.le_of_not_lt fun hneg => ?_) <;> lin_false (LubellRigidity.lin_add hneg $t); done)
      | (refine Nat.le_of_not_lt fun hneg => ?_; lin_false (LubellRigidity.lin_add hneg $t); done)
      | (refine Nat.lt_of_not_le fun hneg => ?_; lin_false (LubellRigidity.lin_add hneg $t); done))

/-- A choice-free form of `Nat.eq_sub_of_add_eq`. -/
theorem eq_sub {a b c : Nat} (h : a + c = b) : a = b - c := by rw [← h, Nat.add_sub_cancel]

/-- The factorial function. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n, 0 < fact n
  | 0 => Nat.one_pos
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- Binomial coefficients by the Pascal recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero : ∀ (n k : Nat), choose n (n + 1 + k) = 0
  | 0, k => by rw [show 0 + 1 + k = k + 1 from Nat.add_comm _ _]; rfl
  | n + 1, k => by
    rw [show n + 1 + 1 + k = (n + 1 + k) + 1 from Nat.add_right_comm _ _ _]
    show choose n (n + 1 + k) + choose n (n + 1 + k + 1) = 0
    rw [choose_eq_zero n k, Nat.add_assoc (n + 1) k 1, choose_eq_zero n (k + 1)]

theorem choose_self : ∀ n, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    show choose n n + choose n (n + 1) = 1
    rw [choose_self n, show n + 1 = n + 1 + 0 from rfl, choose_eq_zero n 0]

/-- `(p+q choose p) * p! * q! = (p+q)!`. -/
theorem choose_mul_fact : ∀ (s p q : Nat), p + q = s → choose (p + q) p * (fact p * fact q) = fact (p + q)
  | _, 0, q, _ => by
    simp only [Nat.zero_add, fact, Nat.one_mul]
    cases q <;> simp only [choose, Nat.one_mul]
  | _, p + 1, 0, _ => by simp only [Nat.add_zero, choose_self, fact, Nat.mul_one, Nat.one_mul]
  | 0, _ + 1, _ + 1, h => by simp +arith at h
  | s + 1, p + 1, q + 1, h => by
    have h1 : p + (q + 1) = s := by simp +arith at h ⊢; exact h
    have h2 : (p + 1) + q = s := by simp +arith at h ⊢; exact h
    have e1 := choose_mul_fact s p (q + 1) h1
    have e2 := choose_mul_fact s (p + 1) q h2
    rw [h1] at e1
    rw [h2] at e2
    have h3 : p + 1 + (q + 1) = s + 1 := h
    rw [h3]
    show (choose s p + choose s (p + 1)) * (fact (p + 1) * fact (q + 1)) = (s + 1) * fact s
    have a1 : choose s p * (fact (p + 1) * fact (q + 1)) = (p + 1) * fact s := by
      rw [← e1]; simp only [fact, Nat.mul_left_comm]
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    have a2 : choose s (p + 1) * (fact (p + 1) * fact (q + 1)) = (q + 1) * fact s := by
      rw [← e2]; simp only [fact, Nat.mul_left_comm]
    rw [Nat.add_mul, a1, a2, ← Nat.add_mul]
    rw [show p + 1 + (q + 1) = s + 1 from h]

theorem choose_pos {p q : Nat} : 0 < choose (p + q) p :=
  Nat.pos_of_ne_zero fun h => by
    have e := choose_mul_fact (p + q) p q rfl
    rw [h, Nat.zero_mul] at e
    exact absurd (fact_pos (p + q)) (by rw [← e]; exact Nat.lt_irrefl 0)

/-! ## The weight of one set -/

/-- `(t+p)! (t+q)! ≤ t! (t+p+q)!`: among splittings with both parts at least `t`, the extreme one
has the largest product of factorials. -/
theorem fact_split (t p : Nat) : ∀ q, fact (t + p) * fact (t + q) ≤ fact t * fact (t + p + q)
  | 0 => by rw [Nat.add_zero, Nat.add_zero, Nat.mul_comm]; exact Nat.le_refl _
  | q + 1 => by
    have ih := fact_split t p q
    have e1 : fact (t + p) * fact (t + (q + 1)) = (t + q + 1) * (fact (t + p) * fact (t + q)) := by
      show fact (t + p) * ((t + q + 1) * fact (t + q)) = _
      rw [Nat.mul_left_comm]
    have e2 : fact t * fact (t + p + (q + 1)) = (t + p + q + 1) * (fact t * fact (t + p + q)) := by
      show fact t * ((t + p + q + 1) * fact (t + p + q)) = _
      rw [Nat.mul_left_comm]
    rw [e1, e2]
    refine Nat.mul_le_mul ?_ ih
    lin []

/-! ## Three estimates for a layer inside an interval

A layer lives strictly inside an interval `[D, U]` with `|D| = a`, `|U| = a + j + l` in a ground set
of size `n = a + j + l + c`; a member has size `a + j`. -/

theorem layer_step {W K D r x : Nat} (h : W + K * fact r ≤ D * fact (r + 1)) (hx : x ≤ r + 1) :
    x * W + K * fact (r + 1) ≤ D * fact (r + 2) := by
  have h1 := Nat.mul_le_mul_left (r + 1) h
  have e1 : (r + 1) * (W + K * fact r) = (r + 1) * W + K * fact (r + 1) := by
    show _ = _ + K * ((r + 1) * fact r)
    rw [Nat.mul_add, Nat.mul_left_comm]
  have e2 : D * fact (r + 2) = (r + 1) * (D * fact (r + 1)) + D * fact (r + 1) := by
    show D * ((r + 1 + 1) * fact (r + 1)) = _
    rw [Nat.mul_left_comm, Nat.succ_mul]
  rw [e1] at h1
  rw [e2]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right W hx) _)
    (Nat.le_trans h1 (Nat.le_add_right _ _))

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

/-- First estimate: a layer costs at most its width. -/
theorem layer_width (j l a c : Nat) (h : 1 ≤ l + c ∨ a = 0) :
    fact (a + (j + 1)) * fact (l + c) * fact (j + 1 + l) ≤
      (j + 1 + l) * fact (a + j + l + c) * (fact (j + 1) * fact l) := by
  induction a with
  | zero =>
   clear h
   induction c with
   | zero =>
    simp only [Nat.zero_add, Nat.add_zero]
    rw [show j + 1 + l = (j + l) + 1 from Nat.add_right_comm _ _ _, fact_succ (j + l), Nat.mul_comm]
    exact Nat.le_refl _
   | succ c ih =>
    have e1 : fact (0 + (j + 1)) * fact (l + (c + 1)) * fact (j + 1 + l) =
        (l + c + 1) * (fact (0 + (j + 1)) * fact (l + c) * fact (j + 1 + l)) := by
      rw [show l + (c + 1) = (l + c) + 1 from rfl, fact_succ (l + c)]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have e2 : (j + 1 + l) * fact (0 + j + l + (c + 1)) * (fact (j + 1) * fact l) =
        (0 + j + l + c + 1) * ((j + 1 + l) * fact (0 + j + l + c) * (fact (j + 1) * fact l)) := by
      rw [show 0 + j + l + (c + 1) = (0 + j + l + c) + 1 from rfl, fact_succ (0 + j + l + c)]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [e1, e2]
    exact Nat.mul_le_mul (by lin []) ih
  | succ a ih =>
    have h' : 1 ≤ l + c := h.elim id (fun h => absurd h (Nat.succ_ne_zero a))
    have ih := ih (Or.inl h')
    have e1 : fact (a + 1 + (j + 1)) * fact (l + c) * fact (j + 1 + l) =
        (a + (j + 1) + 1) * (fact (a + (j + 1)) * fact (l + c) * fact (j + 1 + l)) := by
      rw [show a + 1 + (j + 1) = (a + (j + 1)) + 1 from Nat.add_right_comm _ _ _,
        fact_succ (a + (j + 1))]
      simp only [Nat.mul_assoc]
    have e2 : (j + 1 + l) * fact (a + 1 + j + l + c) * (fact (j + 1) * fact l) =
        (a + j + l + c + 1) * ((j + 1 + l) * fact (a + j + l + c) * (fact (j + 1) * fact l)) := by
      rw [show a + 1 + j + l + c = (a + j + l + c) + 1 by lin [], fact_succ (a + j + l + c)]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [e1, e2]
    refine Nat.mul_le_mul ?_ ih
    lin [h']

theorem layer_raise (K j l c₀ r₀ : Nat) (hc : 1 ≤ c₀)
    (hr : r₀ + 1 = j + 1 + (l + 1) + c₀)
    (base : fact (1 + (j + 1)) * fact (l + 1 + c₀) * fact (j + 1 + (l + 1)) +
      K * (fact (j + 1) * fact (l + 1)) * fact r₀ ≤
      (j + 1 + (l + 1)) * (fact (j + 1) * fact (l + 1)) * fact (r₀ + 1)) :
    ∀ a c : Nat, fact (1 + a + (j + 1)) * fact (l + 1 + (c₀ + c)) * fact (j + 1 + (l + 1)) +
      K * (fact (j + 1) * fact (l + 1)) * fact (r₀ + a + c) ≤
      (j + 1 + (l + 1)) * (fact (j + 1) * fact (l + 1)) * fact (r₀ + a + c + 1) := by
  intro a c
  induction a with
  | zero =>
   induction c with
   | zero => exact base
   | succ c ih =>
    have e1 : fact (1 + 0 + (j + 1)) * fact (l + 1 + (c₀ + (c + 1))) * fact (j + 1 + (l + 1)) =
        (l + 1 + (c₀ + c) + 1) *
          (fact (1 + 0 + (j + 1)) * fact (l + 1 + (c₀ + c)) * fact (j + 1 + (l + 1))) := by
      rw [show l + 1 + (c₀ + (c + 1)) = (l + 1 + (c₀ + c)) + 1 from rfl, fact_succ (l + 1 + (c₀ + c))]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [e1]
    refine layer_step ih ?_
    lin [Nat.le_of_eq hr.symm]
  | succ a ih =>
    have e1 : fact (1 + (a + 1) + (j + 1)) * fact (l + 1 + (c₀ + c)) * fact (j + 1 + (l + 1)) =
        (1 + a + (j + 1) + 1) *
          (fact (1 + a + (j + 1)) * fact (l + 1 + (c₀ + c)) * fact (j + 1 + (l + 1))) := by
      rw [show 1 + (a + 1) + (j + 1) = (1 + a + (j + 1)) + 1 by lin [],
        fact_succ (1 + a + (j + 1))]
      simp only [Nat.mul_assoc]
    rw [e1, show r₀ + (a + 1) + c = (r₀ + a + c) + 1 by lin []]
    refine layer_step ih ?_
    lin [Nat.le_of_eq hr.symm, hc]

/-- Second estimate: a layer with something below it and a gap above it costs at most its width
minus one excess unit `2 (n-2)!`. -/
theorem layer_inner (j l a c : Nat) :
    fact (1 + a + (j + 1)) * fact (l + 1 + (1 + c)) * fact (j + 1 + (l + 1)) +
      2 * (fact (j + 1) * fact (l + 1)) * fact (j + l + 2 + a + c) ≤
      (j + 1 + (l + 1)) * (fact (j + 1) * fact (l + 1)) * fact (j + l + 2 + a + c + 1) := by
  refine layer_raise 2 j l 1 (j + l + 2) (Nat.le_refl 1) (by lin []) ?_ a c
  rw [show 1 + (j + 1) = (j + 1) + 1 from Nat.add_comm _ _, fact_succ (j + 1), fact_succ (l + 1),
    show j + 1 + (l + 1) = j + l + 2 by lin [], fact_succ (j + l + 2)]
  have key : (j + 1 + 1) * (l + 1 + 1) + 2 ≤ (j + l + 2) * (j + l + 2 + 1) := by
    have h1 : (j + 1 + 1) * (l + 1 + 1) ≤ (j + l + 2) * (j + l + 2) :=
      Nat.mul_le_mul (by lin []) (by lin [])
    rw [Nat.mul_succ]
    exact Nat.add_le_add h1 (Nat.le_add_left 2 (j + l))
  have := Nat.mul_le_mul_right (fact (j + 1) * fact (l + 1) * fact (j + l + 2)) key
  rw [Nat.add_mul] at this
  simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢
  exact this

/-- Third estimate: with a gap of at least two above the layer, two excess units are saved. -/
theorem layer_inner_two (j l a c : Nat) :
    fact (1 + a + (j + 1)) * fact (l + 1 + (2 + c)) * fact (j + 1 + (l + 1)) +
      4 * (fact (j + 1) * fact (l + 1)) * fact (j + l + 3 + a + c) ≤
      (j + 1 + (l + 1)) * (fact (j + 1) * fact (l + 1)) * fact (j + l + 3 + a + c + 1) := by
  refine layer_raise 4 j l 2 (j + l + 3) (Nat.le_succ 1) (by lin []) ?_ a c
  rw [show 1 + (j + 1) = (j + 1) + 1 from Nat.add_comm _ _, fact_succ (j + 1),
    show l + 1 + 2 = (l + 1 + 1) + 1 from rfl, fact_succ (l + 1 + 1), fact_succ (l + 1),
    show j + 1 + (l + 1) = j + l + 2 by lin [], fact_succ (j + l + 3), fact_succ (j + l + 2)]
  have key : (j + 1 + 1) * ((l + 1 + 1 + 1) * (l + 1 + 1)) + 4 * (j + l + 2 + 1) ≤
      (j + l + 2) * ((j + l + 3 + 1) * (j + l + 2 + 1)) := by
    have h1 : (j + 1 + 1) * ((l + 1 + 1 + 1) * (l + 1 + 1)) ≤
        (j + l + 2) * ((j + l + 2 + 1) * (j + l + 2)) :=
      Nat.mul_le_mul (by lin []) (Nat.mul_le_mul (by lin []) (by lin []))
    have h2 : 4 * (j + l + 2 + 1) ≤ (j + l + 2) * (2 * (j + l + 2 + 1)) := by
      rw [show 4 * (j + l + 2 + 1) = 2 * (2 * (j + l + 2 + 1)) by rw [← Nat.mul_assoc]]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left 2 (j + l))
    refine Nat.le_trans (Nat.add_le_add h1 h2) ?_
    rw [← Nat.mul_add]
    refine Nat.mul_le_mul_left _ ?_
    rw [Nat.mul_comm (j + l + 2 + 1) (j + l + 2), ← Nat.add_mul]
    exact Nat.le_refl _
  have := Nat.mul_le_mul_right (fact (j + 1) * fact (l + 1) * fact (j + l + 2)) key
  rw [Nat.add_mul] at this
  simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢
  exact this

/-- Fourth estimate: a bottom layer all of whose members have size at least two, with a gap of at
least two above it, saves one excess unit. -/
theorem layer_bottom (k l : Nat) : ∀ c,
    fact (k + 2) * fact (l + (2 + c)) * fact (k + 2 + l) +
      2 * (fact (k + 2) * fact l) * fact (k + 2 + l + c) ≤
      (k + 2 + l) * (fact (k + 2) * fact l) * fact (k + 2 + l + c + 1)
  | 0 => by
    rw [show l + (2 + 0) = l + 1 + 1 from rfl, fact_succ (l + 1), fact_succ l,
      Nat.add_zero, fact_succ (k + 2 + l)]
    have key : (l + 1 + 1) * (l + 1) + 2 ≤ (k + 2 + l) * (k + 2 + l + 1) := by
      rw [Nat.mul_succ (k + 2 + l)]
      exact Nat.add_le_add (Nat.mul_le_mul (by lin []) (by lin [])) (by lin [])
    have := Nat.mul_le_mul_right (fact (k + 2) * fact l * fact (k + 2 + l)) key
    rw [Nat.add_mul] at this
    simp only [Nat.mul_assoc, Nat.mul_left_comm] at this ⊢
    exact this
  | c + 1 => by
    have ih := layer_bottom k l c
    have e1 : fact (k + 2) * fact (l + (2 + (c + 1))) * fact (k + 2 + l) =
        (l + (2 + c) + 1) * (fact (k + 2) * fact (l + (2 + c)) * fact (k + 2 + l)) := by
      rw [show l + (2 + (c + 1)) = (l + (2 + c)) + 1 from rfl, fact_succ (l + (2 + c))]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [e1]
    exact layer_step ih (by lin [])

end LubellRigidity
