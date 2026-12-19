prelude
import Init

namespace Reset

variable {State Letter : Type} (step : State → Letter → State)

def run (s : State) : List Letter → State
  | [] => s
  | a :: w => run (step s a) w

variable (cost : State → Nat) (goal safe : State → Prop)

theorem lower
    (zero : ∀ s, goal s → cost s = 0)
    (drop : ∀ s a, cost s ≤ cost (step s a) + 1)
    (s : State) (w : List Letter)
    (done : goal (run step s w)) : cost s ≤ w.length := by
  induction w generalizing s with
  | nil => exact Nat.le_of_eq (zero s done)
  | cons a w ih =>
    exact Nat.le_trans (drop s a) (Nat.succ_le_succ (ih (step s a) done))

theorem attain
    (stop : ∀ s, safe s → cost s = 0 → goal s)
    (move : ∀ s k, safe s → cost s = k + 1 →
      ∃ a, safe (step s a) ∧ cost (step s a) = k)
    (k : Nat) (s : State) (hs : safe s) (hc : cost s = k) :
    ∃ w : List Letter, goal (run step s w) ∧ w.length = k := by
  induction k generalizing s with
  | zero => exact ⟨[], stop s hs hc, rfl⟩
  | succ k ih =>
    obtain ⟨a, ha, he⟩ := move s k hs hc
    obtain ⟨w, hw, hl⟩ := ih (step s a) ha he
    exact ⟨a :: w, hw, congrArg Nat.succ hl⟩

theorem shortest
    (zero : ∀ s, goal s → cost s = 0)
    (drop : ∀ s a, cost s ≤ cost (step s a) + 1)
    (stop : ∀ s, safe s → cost s = 0 → goal s)
    (move : ∀ s k, safe s → cost s = k + 1 →
      ∃ a, safe (step s a) ∧ cost (step s a) = k)
    (s : State) (hs : safe s) :
    (∃ w : List Letter, goal (run step s w) ∧ w.length = cost s) ∧
    (∀ v : List Letter, goal (run step s v) → cost s ≤ v.length) :=
  ⟨attain step cost goal safe stop move (cost s) s hs rfl,
    lower step cost goal zero drop s⟩

#print axioms lower
#print axioms attain
#print axioms shortest
end Reset
