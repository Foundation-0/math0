/-!
# Finite sums over `Fin n`

A small self-contained sum, defined by recursion so that no library is needed.
-/

namespace PolarSubspace

/-- The sum of `f 0, ..., f (n-1)`. -/
def sum : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | _ + 1, f => f 0 + sum (fun i => f i.succ)

theorem sum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) : sum f = sum g := by
  have : f = g := funext h
  rw [this]

theorem sum_zero : ∀ {n : Nat}, sum (fun _ : Fin n => (0 : Rat)) = 0
  | 0 => rfl
  | n + 1 => by simp only [sum]; rw [sum_zero (n := n)]; grind

theorem sum_add : ∀ {n : Nat} (f g : Fin n → Rat), sum (fun i => f i + g i) = sum f + sum g
  | 0, _, _ => by simp only [sum]; grind
  | _ + 1, f, g => by simp only [sum]; rw [sum_add]; grind

theorem sum_mul_left : ∀ {n : Nat} (c : Rat) (f : Fin n → Rat), sum (fun i => c * f i) = c * sum f
  | 0, _, _ => by simp only [sum]; grind
  | _ + 1, c, f => by simp only [sum]; rw [sum_mul_left]; grind

theorem sum_mul_right {n : Nat} (f : Fin n → Rat) (c : Rat) :
    sum (fun i => f i * c) = sum f * c := by
  rw [sum_congr (g := fun i => c * f i) (fun i => by grind), sum_mul_left]; grind

theorem sum_neg {n : Nat} (f : Fin n → Rat) : sum (fun i => -f i) = -sum f := by
  rw [sum_congr (g := fun i => (-1) * f i) (fun i => by grind), sum_mul_left]; grind

theorem sum_sub {n : Nat} (f g : Fin n → Rat) : sum (fun i => f i - g i) = sum f - sum g := by
  rw [sum_congr (g := fun i => f i + (-1) * g i) (fun i => by grind), sum_add, sum_mul_left]
  grind

theorem sum_const : ∀ {n : Nat} (c : Rat), sum (fun _ : Fin n => c) = (n : Rat) * c
  | 0, _ => by simp only [sum]; grind
  | n + 1, c => by
      simp only [sum]; rw [sum_const (n := n)]
      have : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by simp
      rw [this]; grind

theorem sum_comm : ∀ {n m : Nat} (f : Fin n → Fin m → Rat),
    sum (fun i => sum (fun j => f i j)) = sum (fun j => sum (fun i => f i j))
  | 0, _, _ => by simp only [sum]; rw [sum_zero]
  | _ + 1, _, f => by simp only [sum]; rw [sum_comm, sum_add]

/-- Relabel a triple sum along the rotation of its three indices. -/
theorem sum_rotate {n : Nat} (f : Fin n → Fin n → Fin n → Rat) :
    sum (fun i => sum fun j => sum fun k => f j k i) =
      sum (fun i => sum fun j => sum fun k => f i j k) := by
  rw [sum_comm]
  exact sum_congr fun j => sum_comm fun i k => f j k i

/-- Summing against an indicator picks out one term. -/
theorem sum_pick : ∀ {n : Nat} (k : Fin n) (f : Fin n → Rat),
    sum (fun i => if i = k then f i else 0) = f k
  | 0, k, _ => k.elim0
  | n + 1, k, f => by
      simp only [sum]
      refine Fin.cases ?_ (fun k' => ?_) k
      · have : sum (fun i : Fin n => if i.succ = 0 then f i.succ else 0) = 0 :=
          (sum_congr (fun i => by simp [Fin.succ_ne_zero])).trans sum_zero
        rw [this]; simp only [ite_true]; grind
      · have h0 : (0 : Fin (n + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
        have : sum (fun i : Fin n => if i.succ = k'.succ then f i.succ else 0) = f k'.succ := by
          rw [← sum_pick k' (fun i => f i.succ)]
          exact sum_congr (fun i => by simp [Fin.succ_inj])
        rw [this]; simp only [h0, ite_false]; grind

theorem sum_nonneg : ∀ {n : Nat} (f : Fin n → Rat), (∀ i, 0 ≤ f i) → 0 ≤ sum f
  | 0, _, _ => by simp only [sum]; grind
  | _ + 1, f, h => by
      simp only [sum]
      have h1 := h 0
      have h2 := sum_nonneg (fun i => f i.succ) (fun i => h i.succ)
      grind

theorem le_sum {n : Nat} (f : Fin n → Rat) (h : ∀ i, 0 ≤ f i) (k : Fin n) : f k ≤ sum f := by
  have h1 : 0 ≤ sum (fun i => f i - (if i = k then f i else 0)) :=
    sum_nonneg _ (fun i => by have := h i; split <;> grind)
  rw [sum_sub, sum_pick] at h1
  grind

theorem eq_zero_of_sum_eq_zero {n : Nat} {f : Fin n → Rat} (h : ∀ i, 0 ≤ f i) (hs : sum f = 0)
    (i : Fin n) : f i = 0 := by
  have h1 := le_sum f h i
  have h2 := h i
  grind

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind

theorem eq_zero_of_sq {x : Rat} (h : x * x = 0) : x = 0 := by
  rcases Rat.mul_eq_zero.mp h with h | h <;> exact h

/-- Compare without square roots. -/
theorem le_of_sq_le {a b : Rat} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have h1 := Rat.mul_pos (a := a - b) (b := a + b) (by grind) (by grind)
  grind

theorem le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have e : b / c * c = b := by grind
  constructor
  · intro h
    have := Rat.mul_nonneg (show 0 ≤ b / c - a by grind) (Rat.le_of_lt hc); grind
  · intro h
    apply Classical.byContradiction; intro hn
    have := Rat.mul_pos (show 0 < a - b / c by grind) hc; grind

theorem div_le_iff {a b c : Rat} (hc : 0 < c) : b / c ≤ a ↔ b ≤ a * c := by
  have e : b / c * c = b := by grind
  constructor
  · intro h
    have := Rat.mul_nonneg (show 0 ≤ a - b / c by grind) (Rat.le_of_lt hc); grind
  · intro h
    apply Classical.byContradiction; intro hn
    have := Rat.mul_pos (show 0 < b / c - a by grind) hc; grind

theorem div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [le_div_iff hb]; grind

theorem div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have e : a / b * b = a := by grind
  apply Classical.byContradiction; intro hn
  have := Rat.mul_nonneg (show 0 ≤ -(a / b) by grind) (Rat.le_of_lt hb); grind

theorem natCast_ne_zero {n : Nat} (h : n ≠ 0) : (n : Rat) ≠ 0 := by
  intro e; apply h; exact_mod_cast e

theorem natCast_pos {n : Nat} (h : n ≠ 0) : (0 : Rat) < n := by
  have : 0 < n := Nat.pos_of_ne_zero h
  exact_mod_cast this

end PolarSubspace
