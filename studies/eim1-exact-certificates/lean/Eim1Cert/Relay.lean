import Eim1Cert.Basic
/-!
# Chains of waits

One wait turns an arrival time `x` into `max(a, x + b)`: the doors open at `a`, the work takes `b`.
-/
namespace Eim1.Relay
open Eim1

def big (a b : Int) : Int := if a ≤ b then b else a

theorem big_cases (a b : Int) : (a ≤ b ∧ big a b = b) ∨ (b < a ∧ big a b = a) := by
  unfold big; by_cases h : a ≤ b
  · simp only [h, ↓reduceIte]; exact Or.inl ⟨trivial, trivial⟩
  · simp only [h, ↓reduceIte]; exact Or.inr ⟨Int.not_le.mp h, trivial⟩

def wait (a b x : Int) : Int := big a (x + b)

theorem big_le {a b c : Int} (h1 : a ≤ c) (h2 : b ≤ c) : big a b ≤ c := by
  cases big_cases a b with
  | inl h => rw [h.2]; exact h2
  | inr h => rw [h.2]; exact h1
theorem left_big (a b : Int) : a ≤ big a b := by
  cases big_cases a b with
  | inl h => rw [h.2]; exact h.1
  | inr h => rw [h.2]; exact Int.le_refl a
theorem right_big (a b : Int) : b ≤ big a b := by
  cases big_cases a b with
  | inl h => rw [h.2]; exact Int.le_refl b
  | inr h => rw [h.2]; exact Int.le_of_lt h.1
theorem big_add (a b c : Int) : big a b + c = big (a + c) (b + c) := by
  apply Int.le_antisymm
  · cases big_cases a b with
    | inl h => rw [h.2]; exact right_big _ _
    | inr h => rw [h.2]; exact left_big _ _
  · exact big_le (Int.add_le_add_right (left_big a b) c) (Int.add_le_add_right (right_big a b) c)

/-- Two waits in a row are one wait. -/
theorem serial (a b c d x : Int) : wait c d (wait a b x) = wait (big c (a + d)) (b + d) x := by
  unfold wait
  rw [big_add, ← Int.add_assoc]
  apply Int.le_antisymm
  · exact big_le (Int.le_trans (left_big _ _) (left_big _ _))
      (big_le (Int.le_trans (right_big c _) (left_big _ _)) (right_big _ _))
  · exact big_le (big_le (left_big _ _) (Int.le_trans (left_big (a + d) _) (right_big _ _)))
      (Int.le_trans (right_big (a + d) _) (right_big _ _))

/-- The later of two waits for the same arrival is one wait. -/
theorem parallel (a b c d x : Int) : big (wait a b x) (wait c d x) = wait (big a c) (big b d) x := by
  unfold wait
  rw [Int.add_comm x (big b d), big_add, Int.add_comm b, Int.add_comm d]
  apply Int.le_antisymm
  · exact big_le (big_le (Int.le_trans (left_big a c) (left_big _ _)) (Int.le_trans (left_big (x + b) _) (right_big _ _)))
      (big_le (Int.le_trans (right_big a c) (left_big _ _)) (Int.le_trans (right_big _ (x + d)) (right_big _ _)))
  · exact big_le (big_le (Int.le_trans (left_big a _) (left_big _ _)) (Int.le_trans (left_big c _) (right_big _ _)))
      (big_le (Int.le_trans (right_big a _) (left_big _ _)) (Int.le_trans (right_big c _) (right_big _ _)))

/-- A network of waits with one arrival. -/
inductive Net
  | one (a b : Int)
  | seq (m n : Net)
  | par (m n : Net)
def Net.run : Net → Int → Int
  | .one a b, x => wait a b x
  | .seq m n, x => n.run (m.run x)
  | .par m n, x => big (m.run x) (n.run x)
/-- The door and the work of the single wait that replaces the network. -/
def Net.form : Net → Int × Int
  | .one a b => (a, b)
  | .seq m n => (big n.form.1 (m.form.1 + n.form.2), m.form.2 + n.form.2)
  | .par m n => (big m.form.1 n.form.1, big m.form.2 n.form.2)

/-- **Every network of chains and merges is a single wait.** -/
theorem normal_form : ∀ (n : Net) (x : Int), n.run x = wait n.form.1 n.form.2 x
  | .one _ _, _ => rfl
  | .seq m n, x => by show n.run (m.run x) = _; rw [normal_form n, normal_form m, serial]; rfl
  | .par m n, x => by show big (m.run x) (n.run x) = _; rw [normal_form n, normal_form m, parallel]; rfl

/-- **What a wait forgets.** Two arrivals look the same exactly when both are at or before `a - b`. -/
theorem kernel (a b x y : Int) : wait a b x = wait a b y ↔ x = y ∨ (x ≤ a - b ∧ y ≤ a - b) := by
  unfold wait
  constructor
  · intro h
    cases big_cases a (x + b) with
    | inl p =>
      cases big_cases a (y + b) with
      | inl q => rw [p.2, q.2] at h; exact Or.inl (by lin_int [x, y, b] [] [h])
      | inr q => rw [p.2, q.2] at h; right; exact ⟨by lin_int [x, a, b] [] [h], by lin_int [y, a, b] [] [q.1]⟩
    | inr p =>
      cases big_cases a (y + b) with
      | inl q => rw [p.2, q.2] at h; right; exact ⟨by lin_int [x, a, b] [] [p.1], by lin_int [y, a, b] [] [h]⟩
      | inr q => right; exact ⟨by lin_int [x, a, b] [] [p.1], by lin_int [y, a, b] [] [q.1]⟩
  · intro h
    cases h with
    | inl h => rw [h]
    | inr h =>
      have e (z : Int) (hz : z ≤ a - b) : big a (z + b) = a :=
        Int.le_antisymm (big_le (Int.le_refl a) (by lin_int [z, a, b] [] [hz])) (left_big _ _)
      rw [e x h.1, e y h.2]

/-- Two parties meet. The waits `M - x` and `M - y` add up to the beat `|x - y|`, and one of them is zero. -/
theorem meeting (x y : Int) : (big x y - x) + (big x y - y) = big (x - y) (y - x) ∧
    (big x y - x = 0 ∨ big x y - y = 0) := by
  cases big_cases x y with
  | inl h =>
    have : big (x - y) (y - x) = y - x := by
      have := h.1
      apply Int.le_antisymm
      · exact big_le (by lin_int [x, y] [] [this]) (Int.le_refl _)
      · exact right_big _ _
    rw [h.2, this]; exact ⟨by ring_int [x, y], Or.inr (Int.sub_self y)⟩
  | inr h =>
    have : big (x - y) (y - x) = x - y := by
      have := h.1
      apply Int.le_antisymm
      · exact big_le (Int.le_refl _) (by lin_int [x, y] [] [this])
      · exact left_big _ _
    rw [h.2, this]; exact ⟨by ring_int [x, y], Or.inl (Int.sub_self x)⟩

end Eim1.Relay
